"""Replay a joint radial/angular Gram perturbation against the archived 4D SDP."""
from __future__ import annotations
from decimal import Decimal
from pathlib import Path
import argparse
import json
import sys
from math import factorial

REPLAY = Path(__file__).resolve().parents[2] / 'replay'
sys.path.insert(0, str(REPLAY))
import verify as v
from flint import arb, arb_mat, ctx


class Model:
    def __init__(self, archive, strong, bits):
        if not __debug__:
            raise RuntimeError('Certificate checking needs assertions enabled.')
        self.strong = strong
        ctx.prec = bits
        ctx.threads = 4
        v.fourier.cache_clear()
        v.FOURIER_FACTORS = [1 / ((4*arb.pi())**j * factorial(j)) for j in range(27)]
        idx, piv, sol = v.read_data(archive, strong)
        indices = v.read_indices(idx, strong)
        pivots = v.read_pivots(piv)
        blocks = v.read_blocks(sol, list(map(len, indices)))
        self.blocks, self.indices = blocks, indices
        self.pos = []
        self.pivot_set = set()
        self.reference = Decimal('4.00010124348335258054' if strong else '4.000102455')
        columns, polys = [], {k:{} for k in ('p','q','axis','diag','double')}
        for index,(block,i,j,kind,terms,value) in enumerate(v.variable_stream(indices,blocks,strong)):
            for mon,c in terms.items():
                v.add_at(polys[kind],mon,c*value)
            if index in pivots:
                assert pivots[index] == len(columns)
                self.pos.append((block,i,j))
                self.pivot_set.add((block,i,j))
                columns.append(v.coeffs_for(kind,terms,strong))
        lhs = {}
        for kind,poly in polys.items():
            for row,value in v.coeffs_for(kind,poly,strong).items():
                v.add_at(lhs,row,value)
        self.rows = {r:i for i,r in enumerate(lhs)}
        assert len(self.rows) == len(columns) == len(pivots)
        matrix = arb_mat(len(lhs),len(columns))
        for j, column in enumerate(columns):
            for row,value in column.items():
                matrix[self.rows[row],j] = value
        rhs = {'norm':arb(1),'obj':arb(str(self.reference))}
        self.residual = {row:rhs.get(row,0)-value for row,value in lhs.items()}
        self.matrix = matrix

    def terms(self, locations):
        need = set(locations)
        assert not need.intersection(self.pivot_set)
        result = {}
        for b,i,j,kind,terms,_ in v.variable_stream(self.indices,self.blocks,self.strong):
            if (b,i,j) in need:
                result[b,i,j] = (kind,terms)
        assert set(result) == need
        return result

    def solve(self, rhs):
        target = arb_mat(len(self.rows),len(rhs))
        for j,col in enumerate(rhs):
            for key,value in col.items():
                target[self.rows[key],j] = value
        return self.matrix.solve(target,algorithm='lu')

    def apply(self, updates):
        for (b,i,j),change in updates.items():
            value = self.blocks[b][i][j] + change
            self.blocks[b][i][j] = self.blocks[b][j][i] = value

    def polynomials(self):
        p, q = {}, {}
        for _,_,_,kind,terms,value in v.variable_stream(self.indices,self.blocks,self.strong):
            if kind in ('p','q'):
                for mon,c in terms.items():
                    v.add_at(p if kind=='p' else q, mon, c*value)
        return p,q

    def check_coefficients(self, target):
        # Re-expand the final matrices so an indexing error during application
        # cannot be hidden behind a successful solve of the pivot equations.
        total = {k:{} for k in ('p','q','axis','diag','double')}
        for _,_,_,kind,terms,value in v.variable_stream(self.indices,self.blocks,self.strong):
            for mon,c in terms.items():
                v.add_at(total[kind],mon,c*value)
        lhs = {}
        for kind,terms in total.items():
            for row,a in v.coeffs_for(kind,terms,self.strong).items():
                v.add_at(lhs,row,a)
        assert set(lhs) == set(self.rows)
        expected = {'norm':arb(1),'obj':arb(str(target))}
        for row,value in lhs.items():
            residual = value-expected.get(row,0)
            assert residual.contains(0) and abs(residual) < arb('1e-45'), row

    def certify(self, record):
        target = Decimal(record['objective'])
        assert record['strengthened'] == self.strong
        delta = arb(str(target - self.reference))
        proposed = {(b,i,j):arb(change) for b,i,j,change in record['free_gram_changes']}
        assert len(proposed)==len(record['free_gram_changes'])
        terms = self.terms(proposed)
        rhs = dict(self.residual)
        v.add_at(rhs,'obj',delta)
        for loc,(kind,poly) in terms.items():
            for row,value in v.coeffs_for(kind,poly,self.strong).items():
                v.add_at(rhs,row,-value*proposed[loc])
        # The first RHS checks the original center at its own objective for
        # coefficient comparison. The second restores all identities after moving.
        solved = self.solve([self.residual, rhs, {'obj':delta}])
        updates = dict(proposed)
        p_delta = {}
        p_extra = {}
        for loc,(kind,poly) in terms.items():
            if kind=='p':
                for mon,c in poly.items():
                    v.add_at(p_delta,mon,c*proposed[loc])
                    v.add_at(p_extra,mon,c*proposed[loc])
        per_pivot = {}
        old_ray = {}
        for k,loc in enumerate(self.pos):
            updates[loc] = solved[k,1]
            per_pivot[loc] = solved[k,1]-solved[k,0]
            old_ray[loc] = solved[k,2]
        for b,i,j,kind,poly,_ in v.variable_stream(self.indices,self.blocks,self.strong):
            if kind=='p' and (b,i,j) in per_pivot:
                for mon,c in poly.items():
                    v.add_at(p_delta,mon,c*per_pivot[b,i,j])
                    v.add_at(p_extra,mon,c*(per_pivot[b,i,j]-old_ray[b,i,j]))
        self.apply(updates)
        self.check_coefficients(target)
        lows = [v.cholesky(block) for block in self.blocks]
        radial = [(m,a) for m,a in p_delta.items() if m[2]==0 and m!=(0,0,0)]
        angular = [(m,a) for m,a in p_delta.items() if m[2]>0]
        assert any(a!=0 and not a.contains(0) for m,a in radial)
        assert any(a!=0 and not a.contains(0) for m,a in angular)
        for name,items in [('radial',radial),('angular',angular)]:
            mon, change = max(items,key=lambda it: float(abs(it[1]).mid()))
            print(name,mon,change.str(24))
        extra = [(mon,change) for mon,change in p_extra.items() if mon[2]>0]
        mon,change=max(extra,key=lambda item:float(abs(item[1]).mid()))
        assert not change.contains(0)
        print('angular difference from single pivot ray at same objective',mon,change.str(24))
        density = arb.pi()**2/32*arb(str(target)).sqrt()
        print('constraints',len(self.rows),'positive blocks',len(lows),'least Cholesky factor',min(lows))
        print('objective',target,'density',density.str(62),flush=True)
        return density


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    parser.add_argument('--archive',type=Path,default=REPLAY/'mit-4d-inputs.tar.gz')
    parser.add_argument('--bits',type=int,default=768)
    args=parser.parse_args()
    record=json.loads(args.certificate.read_text())
    model=Model(args.archive,record['strengthened'],args.bits)
    model.certify(record)


if __name__=='__main__':
    main()
