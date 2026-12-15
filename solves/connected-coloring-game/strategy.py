"""Exercise both strategies on actual graphs. Samples supplement the proof.
Python 3.10 or newer. The game engine sees only adjacency lists and turn rules.
"""
from collections import Counter
from random import Random

coverage=Counter()

def first(bits):
    assert bits
    return (bits & -bits).bit_length()-1

class Instance:
    def __init__(self,h,n,edges):
        a=1 if h%2 else 2
        d=h+a
        self.h,self.n,self.d=h,n,d
        self.attacks=h+d+1
        self.D=3+4*self.attacks*(h+2)
        self.K=self.D+3*d+3
        assert n>=self.K and h>=1
        self.adj=[]
        def vertex():
            self.adj.append(set())
            return len(self.adj)-1
        def add(u,v):
            assert u!=v
            self.adj[u].add(v)
            self.adj[v].add(u)
        self.hubs=vertex(),vertex()
        add(*self.hubs)
        self.crowns=[]
        self.pair={}
        self.side={}
        base_leaves={}
        for j,b in enumerate(self.hubs):
            X=[vertex() for _ in range(n)]
            Y=[vertex() for _ in range(n)]
            self.crowns.append((X,Y))
            for i,(x,y) in enumerate(zip(X,Y)):
                self.pair[x]=y
                self.pair[y]=x
                self.side[x]=(j,0)
                self.side[y]=(j,1)
                add(x,b)
                add(y,b)
                base_leaves[x]=[vertex() for _ in range(a)]
                for u in base_leaves[x]:add(x,u)
                for l,t in enumerate(Y):
                    if l!=i:add(x,t)
        self.base=len(self.adj)
        # Perform the corona operation on all base vertices, including the new leaves.
        self.copies=[]
        for v in range(self.base):
            w=[vertex() for _ in range(h)]
            self.copies.append(w)
            for u in w:add(v,u)
            for u,t in edges:add(w[u],w[t])
        self.units={}
        self.extra={}
        for j,(X,Y) in enumerate(self.crowns):
            for i,(x,y) in enumerate(zip(X,Y)):
                self.extra[x]=self.copies[x]+base_leaves[x]
                self.extra[y]=self.copies[y]
                tails=self.extra[x]+self.extra[y]+[v for u in base_leaves[x] for v in self.copies[u]]
                self.units[j,i]=[x,y]+tails
                assert len(tails)==2*h+a*(h+1) and len(tails)%2==0
        self.size=len(self.adj)
        assert self.size==(2+2*(2+a)*n)*(h+1)

class Game:
    def __init__(self,g,k,connected):
        self.g=g
        self.k=k
        self.connected=connected
        self.full=(1<<k)-1
        self.taken=0
        self.legal=[self.full]*g.size
        self.label=[None]*g.size
        self.left=set(range(g.size))
        self.frontier=set()
        self.turn=0
        self.blocked=False
        self.first=None
    def choices(self):
        return self.frontier if self.connected and self.turn else self.left
    def move(self,v,c,player):
        assert not self.blocked and player==self.turn%2 and v in self.choices()
        assert self.legal[v]>>c & 1
        if not self.turn:self.first=v
        self.left.remove(v)
        self.frontier.discard(v)
        self.label[v]=c
        self.turn+=1
        self.taken|=1<<c
        for u in self.g.adj[v]:
            if u in self.left:
                self.legal[u]&=~(1<<c)
                if not self.legal[u]:self.blocked=True
                self.frontier.add(u)
            else:assert self.label[u]!=c
    def random(self,rng,player):
        v=rng.choice(sorted(self.choices()))
        valid=self.legal[v]
        start=rng.randrange(self.k)
        self.move(v,first((valid>>start<<start) or valid),player)

def ordinary(g,mode,seed):
    game=Game(g,g.K,False)
    rng=Random(seed)
    def named(v,c):
        game.move(v,c,0)
        assert not game.blocked
    def fresh(v):named(v,first(game.full & ~game.taken))
    def other():
        if mode==0:
            # Keep one X vertex pending until the first endgame turn.
            if game.turn==1:game.move(g.crowns[0][0][-1],1,1)
            else:
                z=next(v for v in sorted(game.left) if v>=g.base)
                game.move(z,first(game.legal[z]),1)
        else:game.random(rng,1)
        assert not game.blocked
    def filler():fresh(min(game.left))
    def reply(x,y,color,attempt):
        # Six ways to interfere with a probe, plus legal random play.
        r=(mode if mode<7 else rng.randrange(7))
        if r==0 or (r==1 and attempt==0):
            block=[t for t in g.extra[y] if t in game.left]
            if block:
                game.move(block[0],color,1)
                return
        if r in (2,3):
            z=x if r==2 else y
            game.move(z,first(game.legal[z]),1)
            return
        if r==4:
            j=g.side[x][0]
            u=next(v for v in g.crowns[j][0] if v!=x and v in game.left)
            game.move(u,color,1)
            return
        if r==5 and g.copies[y][0] in game.left:
            t=g.copies[y][0]
            game.move(t,first(game.legal[t]&~(1<<color)),1)
            return
        other()
    fresh(g.hubs[0])
    if mode%2:game.move(g.hubs[1],first(game.legal[g.hubs[1]]),1)
    else:other()
    if g.hubs[1] in game.left:fresh(g.hubs[1])
    else:filler()
    private=[[set(),set()] for _ in range(2)]
    for j in range(2):
        for _ in range(g.attacks):
            other()
            verts=next(g.units[j,i] for i in range(g.n) if all(t in game.left for t in g.units[j,i]))
            x,y=verts[:2]
            before=game.taken
            for z in range(g.h+1):
                c=first(game.full & ~game.taken)
                named(g.extra[x][z],c)
                reply(x,y,c,z)
                assert not game.blocked
                if x not in game.left or y not in game.left:
                    t=x if x in game.left else y
                    fresh(t)
                    gain=game.label[t]
                    side=g.side[t][1]
                    coverage['endpoint']+=1
                    break
                hit=next((t for t in g.crowns[j][0] if game.label[t]==c),None)
                if hit is not None:
                    t=g.pair[hit]
                    if t in game.left:
                        fresh(t)
                        coverage['cross']+=1
                    else:
                        filler()
                        coverage['cross closed']+=1
                    side,gain=0,c
                    break
                if game.legal[y]>>c&1:
                    named(y,c)
                    side,gain=1,c
                    coverage['plant']+=1
                    break
                coverage['retry']+=1
            else:raise AssertionError('too many retries')
            assert not (before>>gain&1)
            assert any(game.label[v]==gain and
                       (g.pair[v] not in game.left or not (game.legal[g.pair[v]]>>gain&1))
                       for v in g.crowns[j][side])
            private[j][side].add(gain)
    assert game.turn<=g.D
    strong=[0 if len(z[0])>g.d else 1 for z in private]
    reserves=[set(),set()]
    def side_info(j):
        S=g.crowns[j][strong[j]]
        W=g.crowns[j][1-strong[j]]
        colors=set(game.label[i] for i in S)-{None}
        return S,W,colors
    def active(j):
        S,W,colors=side_info(j)
        d=g.h if strong[j]==0 else g.d
        return len(reserves[j])<=d and any(x in game.left for x in S)
    def defend(j,v):
        ok=sum(1<<c for c in private[j][strong[j]])
        named(v,first(ok & game.legal[v]))
    while game.left:
        relevant=[active(j) for j in (0,1)]
        for j,on in enumerate(relevant):
            if not on:continue
            S,W,C=side_info(j)
            pending=sum(v in game.left and g.pair[v] not in game.left for v in S)
            assert len(C)+pending<=g.D+len(reserves[j])
            assert not (C & reserves[j]) and private[j][strong[j]]<=C
            assert len(private[j][strong[j]])>len(g.extra[S[0]])
        if not any(relevant):
            while game.left:
                game.random(rng,game.turn%2)
                assert not game.blocked
            break
        old=[side_info(j)[2] for j in (0,1)]
        # A mixture of new colors, hanging pieces and unstructured legal moves.
        attack=mode%4
        if mode==0 and g.crowns[0][1][-1] in game.left:
            v=g.crowns[0][1][-1]
            game.move(v,first(game.legal[v] & ~game.taken),1)
        elif attack<2:
            j=rng.choice([j for j in (0,1) if relevant[j]])
            S,W,C=side_info(j)
            cand=[v for v in (W if attack else S) if v in game.left]
            if cand:
                v=rng.choice(cand)
                valid=game.legal[v]
                game.move(v,first((valid & ~sum(1<<z for z in C)) or valid),1)
            else:v=None
        else:v=None
        if v is None:
            v=rng.choice(sorted(game.left))
            game.move(v,first(game.legal[v]),1)
        assert not game.blocked
        if not game.left:break
        if v in g.side:
            j,s=g.side[v]
            t=g.pair[v]
            if relevant[j] and t in game.left:
                if s!=strong[j]:
                    defend(j,t)
                    coverage['match weak']+=1
                    continue
                if game.label[v] not in old[j]:
                    exclude=side_info(j)[2] | reserves[j]
                    c=first(game.legal[t] & ~sum(1<<z for z in exclude))
                    named(t,c)
                    reserves[j].add(c)
                    coverage['earn']+=1
                    continue
            if relevant[j] and s==strong[j] and t not in game.left and game.label[v] not in old[j]:
                coverage['close']+=1
        for j in (0,1):
            if active(j):
                defend(j,next(t for t in side_info(j)[0] if t in game.left))
                coverage['free']+=1
                break
        else:
            game.random(rng,0)
            assert not game.blocked
    assert not game.blocked and game.turn==g.size

def connected_lower(g,k,seed):
    game=Game(g,k,True)
    rng=Random(seed)
    first_vertex=seed%g.size
    game.move(first_vertex,0,0)
    j=1 if any(first_vertex in g.units[0,i] for i in range(g.n)) else 0
    zone={}
    for i in range(g.n):
        x,y,*tail=g.units[j,i]
        zone[x]=zone[y]=1
        for v in tail:zone[v]=2+i
    assert first_vertex not in zone
    last=first_vertex
    while not game.blocked:
        assert game.left
        typ=zone.get(last,0)
        if typ==1:
            t=g.pair[last]
            game.move(t,game.label[last],1)
            coverage['mirror']+=1
        else:
            opts=[v for v in sorted(game.choices()) if zone.get(v,0)==typ]
            assert opts
            v=rng.choice(opts)
            game.move(v,first(game.legal[v]),1)
            coverage['outer' if typ==0 else 'tail']+=1
        if game.blocked:return
        assert game.left
        last=rng.choice(sorted(game.choices()))
        game.move(last,first(game.legal[last]),0)
    assert game.blocked

def connected_upper(g,seed):
    game=Game(g,g.n+1,True)
    rng=Random(seed)
    game.move(g.hubs[0],0,0)
    game.random(rng,1)
    if g.hubs[1] in game.left:
        game.move(g.hubs[1],first(game.legal[g.hubs[1]]),0)
    while game.left:
        game.random(rng,game.turn%2)
        assert not game.blocked

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    for h,n,edges in [(1,61,[]),(2,131,[(0,1)]),(3,179,[(0,1),(1,2)]),
                      (3,183,[(0,1),(1,2),(0,2)]),(2,142,[])]:
        graph=Instance(h,n,edges)
        for m in range(12):ordinary(graph,m,385*m+n)
        for k in range(1,n+1):connected_lower(graph,k,1321*k+n)
        for q in range(4):connected_upper(graph,7171*q+n)
        print('h',h,'edges',len(edges),'n',n,'vertices',graph.size,'ordinary K',graph.K,
              'connected palettes 1..',n,'and',n+1,flush=True)
    assert all(coverage[s] for s in ['plant','retry','endpoint','cross','earn','match weak','free','close','cross closed',
                                     'mirror','outer','tail'])
    print('sample event counts',sorted(coverage.items()))
