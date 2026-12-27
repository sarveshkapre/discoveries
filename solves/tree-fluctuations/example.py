"""Two small examples from the paper. No package installation needed."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "checks"))
from hubs import hub_parts
from stems import edges, solver


def compare(arms_at_root,arms_at_neighbour):
    """A is a star on 22 vertices, B has two sets of arms and a path."""
    assert 0<=arms_at_root<=10 and 0<=arms_at_neighbour<=10
    _,_,_,_,_,b = hub_parts(((),)*22,arms_at_root,arms_at_neighbour)
    adjacency = edges(b)
    assert len(adjacency)==22
    fixed = 1+len(adjacency[0])
    free = 1+max(map(len,adjacency))
    # The degree formula is exact against a star. Check it against the
    # two neighbourhood sizes, taking care when there is no leftover path.
    enters_path = int(arms_at_root+arms_at_neighbour<20)
    root = arms_at_root+1+enters_path
    neighbour = arms_at_neighbour+1
    assert fixed==root+1
    assert free==1+max(root,neighbour)
    return fixed,free


def main():
    path = (((),),)
    star = ((),())
    solve = solver(path,star)
    assert (solve(False),solve(True))==(2,3)
    print("On three vertices, roots at an end and at the centre give 2 versus 3.")
    print("On 22 vertices, pair a star with the following trees.")
    print("Leaves at root   Leaves at neighbour   Rooted   Free")
    for j,h in [(10,0),(5,5),(0,10),(10,10)]:
        r,x = compare(j,h)
        print(f"{j:14} {h:21} {r:8} {x:6}")
    assert compare(10,0)==(13,13)
    assert compare(0,10)==(3,12)
    for j in range(11):
        for h in range(11):
            compare(j,h)


if __name__=="__main__":
    main()
