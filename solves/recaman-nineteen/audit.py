from pathlib import Path
from hashlib import sha256
import re,sys
mods="Reverse Clock Joint PlayTree Guide Chord Unique Credit Trace Sound Rank Ordering SoundJoint PlayProof GuideProof BoundedRecord CheckNine Nineteen Sequence Windows Effective Asymptotic Subtractions Triple".split()
report=Path(sys.argv[1]).read_text()
replays=Path(sys.argv[2]).read_text().splitlines()
assert sorted(replays)==sorted('replaying '+m for m in mods)
assert sha256(Path("guide.txt").read_bytes()).hexdigest()=="8e50f3376dbe8a2225a67f171f79200d500f49be80d331a6628850b445385225"
expected=set()
for m in mods:
    s=Path(m+".lean").read_text()
    ns=re.search(r'^namespace (.*)$',s,re.M)[1]
    expected.update(ns+'.'+name for name in re.findall(r"^(?:theorem|lemma) (\S+)",s,re.M))
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|implemented_by)\b",s)
    assert s.count("native_decide")==int(m=='CheckNine')
seen=set()
native=set()
base={"propext","Classical.choice","Quot.sound"}
cert="WitnessDescent.Reverse.Joint.nine_cert._native.native_decide.ax_1_1"
for line in report.replace("\n "," ").splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
    assert m and m[1] not in seen,line
    seen.add(m[1])
    deps=set(m[2].split(', ')) if m[2] else set()
    assert deps<=base|{cert},line
    if cert in deps:native.add(m[1].split('.')[-1])
assert seen==expected and len(seen)==58
assert native=={'nine_cert','reach_nineteen','finite_growth','eventual','growth','smoothed','lower_density'}
print(len(mods),'modules replayed.',len(seen),'named theorems audited.')
print(len(seen)-len(native),'depend on at most the three standard axioms.')
print('One native computation used by:',', '.join(sorted(native)))
