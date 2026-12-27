"""Compare the new families in each layer with every earlier family."""
from layers import terms,consume

def disjoint(e):
    old=terms(e-1)
    new=terms(e)-old
    assert len(new)=={7:6,8:2,9:16}[e]
    todo=[(old,new)]
    seen=set(todo)
    for left,right in todo:
        assert not any(a==b==0 for a,b,_ in left) or not any(a==b==0 for a,b,_ in right)
        for bit in (0,1):
            pair=consume(left,bit),consume(right,bit)
            if pair not in seen:
                seen.add(pair)
                todo.append(pair)
    print('maximum',e-1,'new families',len(new),'disjointness states',len(seen))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    for e in range(7,10):
        disjoint(e)
