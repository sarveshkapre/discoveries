"""Upper-bound marked residuals by spending each pair of selected points at most once."""
from functools import lru_cache
from itertools import combinations, product


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@lru_cache(maxsize=512)
def host(wiring):
    def gate(raw):
        live = read = 0
        for i in range(3):
            arms = []
            for side in range(2):
                arm = raw >> (2*i + side) & 1
                for previous in range(i):
                    arm |= (wiring >> read) & (live >> previous) & 1
                    read += 1
                arms.append(arm)
            live |= (arms[0] & arms[1]) << i
        return bool(live & (wiring >> 6))
    values = [gate(x) for x in range(64)]
    types = {}
    for x in range(64):
        if not values[x]:
            signature = tuple(y for y in range(64) if not values[y] and values[x | y])
            if signature:
                types.setdefault(signature, x)
    words = list(types.values())
    return [sum(1 << j for j,y in enumerate(words) if values[x | y]) for x in words]


def combine(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            if a & b:
                continue
            key = a | b
            result[key] = max(result.get(key, -1000), x+y)
    return result


@lru_cache(maxsize=16384)
def options(neighbors, center, marks, repeat):
    count = neighbors.bit_count()
    line = {}
    for hits in range(min(6, count)+1):
        for through in combinations(bits(neighbors), hits):
            used = sum(1 << (b*(b-1)//2+a) for a,b in combinations(through,2))
            score = hits-count if center else 2*hits-count-max(0, hits+marks-6)
            line[used] = max(line.get(used, -1000), score)
    if center:
        return line
    choices = {0:0, **line}
    choices[0] = max(0, choices[0])
    if repeat:
        copies = line
        for size in (2,3):
            if size == 3 and count > 3:
                break
            copies = combine(copies,line)
            for k,v in copies.items():
                choices[k] = max(choices.get(k,-1000), min(size,v))
    # Erasing an optional column type gives zero at no pair cost.
    return {k:v for k,v in choices.items() if v>choices[0] or k==0}


def bound(h, cols, point_centers, line_centers, physical):
    columns = []
    for line in bits(cols | line_centers):
        neighbors = sum(1 << i for i,p in enumerate(physical) if h[p] >> line & 1)
        if neighbors:
            center = bool(line_centers >> line & 1)
            marks = 0 if center else (h[line] & point_centers).bit_count()
            columns.append((neighbors,center,marks))
    return packed_bound(tuple(sorted(columns)))


@lru_cache(maxsize=32768)
def packed_bound(columns):
    tables = [options(neighbors,center,marks,not marks) for neighbors,center,marks in columns]
    states = {0:0}
    for opts in sorted(tables,key=len):
        states = combine(states,opts)
    return max(states.values())


def proves(wiring, budget, rows, cols, points, lines, limit=6):
    h = host(wiring)
    def sizes(r,l):
        return [(i,1 if h[i]&l else 3) for i in bits(r)]
    for r,c,p,l in sorted([(rows,cols,points,lines),(cols,rows,lines,points)],
                          key=lambda x:sum(n for _,n in sizes(x[0],x[3]))):
        choices = sizes(r,l)
        if sum(n for _,n in choices)>limit:
            continue
        capacities = []
        for i,_ in choices:
            width = sum(1 if h[j]&p else 3 for j in bits(h[i]&c))
            capacities.append((0, min(width,6-(h[i]&l).bit_count()),
                               min(2,2*width), min(3,width)))
        for counts in product(*(range(n+1) for _,n in choices)):
            physical = tuple(i for (i,_),count in zip(choices,counts) for _ in range(count))
            row_cap = sum(cap[n] for cap,n in zip(capacities,counts))
            if row_cap<=budget:
                continue
            if bound(h,c,p,l,physical)>budget:
                break
        else:
            return True
    return False


if __name__ == '__main__':
    import argparse
    from collections import Counter
    parser = argparse.ArgumentParser()
    parser.add_argument('file')
    parser.add_argument('--limit',type=int,default=6)
    args=parser.parse_args()
    passed,unresolved = Counter(),Counter()
    with open(args.file) as src:
        for line in src:
            w,t,b,r,c,p,l=map(int,line.split())
            if proves(w,b,r,c,p,l,args.limit):
                passed[t]+=1
            else:
                unresolved[t]+=1
    print('Certified',dict(sorted(passed.items())),'unresolved',dict(sorted(unresolved.items())))
    raise SystemExit(bool(unresolved))
