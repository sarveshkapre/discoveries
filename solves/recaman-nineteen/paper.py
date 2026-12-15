"""Generate the six-page author preprint. Requires ReportLab and Georgia and Arial TTF fonts.
Pass the directory containing the fonts as the first argument on other platforms."""
from pathlib import Path
import sys,os
os.environ.setdefault("SOURCE_DATE_EPOCH","1797350400")
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph

fonts=Path(sys.argv[1] if len(sys.argv)>1 else "/System/Library/Fonts/Supplemental")
for tag,face in [('Body','Georgia'),('Strong','Georgia Bold'),('Em','Georgia Italic'),
                 ('UI','Arial'),('Bold','Arial Bold')]:
    fm.registerFont(TTFont(tag,str(fonts/(face+'.ttf'))))
fm.registerFontFamily('Body',normal='Body',bold='Strong',italic='Em',boldItalic='Strong')
fm.registerFontFamily('UI',normal='UI',bold='Bold')
W,H=595,842
L=61
R=W-L
C=canvas.Canvas("paper.pdf",pagesize=(W,H),invariant=1)
title="A 1/38 growth bound for Recamán’s sequence"
C.setTitle(title)
C.setCreator("ReportLab")
C.setSubject("A certified descent count for Chardine's high-altitude game")
C.setAuthor("Sarvesh Kapre · AI-assisted author preprint")
INK="#182735"
TEAL="#076961"
MID="#4C6270"
HAIR="#C3D1D2"
WASH="#EFF6F4"
GOLD="#995022"
def line(x,y,z,color=HAIR,w=.65):
    C.setLineWidth(w); C.setStrokeColor(HexColor(color)); C.line(x,H-y,z,H-y)
def box(x,y,w,h,c):
    C.setFillColor(HexColor(c)); C.rect(x,H-y-h,w,h,stroke=0,fill=1)
def put(x,y,v,base='UI',pt=10,col=INK,align='left'):
    C.setFillColor(HexColor(col)); C.setFont(base,pt)
    s=str(v)
    assert all(ord(t) in fm.getFont(base).face.charToGlyph for t in s),(base,s)
    width=fm.stringWidth(s,base,pt)
    if align=='right':x-=width
    if align=='center':x-=width/2
    assert x>=L-1 and x+width<=R+1,(v,width,x)
    C.drawString(x,H-y,s)
def start(i,label):
    global y,num
    num=i
    put(L,41,"RECAMÁN'S SEQUENCE     /     AUTHOR PREPRINT V1",'Bold',8.4,TEAL)
    put(R,41,label.upper(),'UI',8.5,MID,'right')
    line(L,53,R)
    put(L,806,'Sarvesh Kapre     /     15 December 2026','UI',8.5,MID)
    put(R,806,f'{i}    /    6','Bold',9,MID,'right')
    line(L,786,R)
    y=76
def stop():
    print("page",num,"bottom",round(y,1))
    if y>776: print('OVERFLOW')
    C.showPage()
def gap(v=6):
    global y
    y+=v
def head(s):
    global y
    put(L,y+15,s,'Strong',18.2)
    y+=33
def sub(s):
    global y
    y+=5;put(L,y+11,s,'Bold',12.1,TEAL);y+=21
def p(s,pt=11.3,ld=18.5,sp=9,col=INK,base='Body',pad=0):
    global y
    if num==6 and base=='Body' and pt==11.3:pt,ld=10.9,17.4
    assert all(ord(t) in fm.getFont(base).face.charToGlyph for t in s),(base,s)
    a=Paragraph(s,ParagraphStyle('text',fontName=base,fontSize=pt,leading=ld,textColor=HexColor(col),
          splitLongWords=False,allowWidows=0))
    _,h=a.wrap(R-L-2*pad,1000)
    a.drawOn(C,L+pad,H-y-h)
    y+=h+sp
def eq(s):
    global y
    p(s,11.6,16.6,10,TEAL,'Body',16)
def table(labels,colx,rows,hi=-1):
    global y
    gap(4);line(L,y,R,TEAL,1)
    for x,s in zip(colx,labels):put(x,y+15,s,'Bold',9,MID,'right')
    gap(22);line(L,y,R)
    for i,row in enumerate(rows):
        if i==hi:box(L,y,R-L,23,WASH)
        for x,s in zip(colx,row):
            put(x,y+15.5,s,'Bold' if x==colx[-1] else 'UI',10.6,TEAL if x==colx[-1] else INK,'right')
        gap(23);line(L,y,R)
    gap(10)
def cap(s):
    p(s,9.5,13.2,9,MID,'UI')
def ref(s,url):
    global y
    p(s,9.5,13.0,2,INK,'Body')
    put(L,y+8,url,'UI',9.5,TEAL)
    C.linkURL(url,(L,H-y-11,L+fm.stringWidth(url,'UI',9.5),H-y+1),relative=0)
    gap(19)


def link(label,url):
    global y
    put(L,y+9,label,'Bold',9.9,TEAL)
    C.linkURL(url,(L,H-y-12,L+fm.stringWidth(label,'Bold',9.9),H-y+1),relative=0)
    gap(16)


start(1,"Sequence growth")
put(L,y+23,"A 1/38 growth bound for",'Strong',25.5)
put(L,y+55,"Recamán’s sequence",'Strong',25.5)
gap(78)
put(L,y,"Sarvesh Kapre    /    AI-assisted author preprint    /    15 December 2026","UI",10.3,MID)
gap(23)
p("<b>Abstract.</b> A long climb forces many earlier visits to specified heights. Each such visit must also have a prescribed area. We bound the number of descents needed to fit these visits in a common past. A finite certificate gives a speed bound of 1/19 for Chardine’s game. Applying his window argument with variable lengths gives an explicit upper estimate at every index of Recamán’s sequence.")
sub("1    Results")
p("Set a(0) = 0. At step n ≥ 1, subtract n from the preceding term if the result is nonnegative and has never appeared. Otherwise add n. Write S(N) for the number of subtractions in the first N steps.")
p("<b>Theorem 1.</b> For every integer N ≥ 0, with k the integer part of √N,")
box(L,y,R-L,68,WASH)
gap(10)
eq("38 a(N) ≤ N² + 464 N (k + 3).")
eq("lim sup a(N)/N² ≤ 1/38, &nbsp;&nbsp; 9/19 ≤ lim inf S(N)/N, &nbsp;&nbsp; 2 S(N) ≤ N.")
gap(6)
p("The two limiting statements concern N tending to infinity. In particular, the result leaves open whether the subtractions have density one half.")
sub("Relation to the conjecture")
p("Chardine [1, Theorem 1.1] proves the bounds 1/14 and 3/7. Remark 5.3 reports a separate calculation giving 3/64 for growth. The AFTD report [3] obtains 7W ≤ 9D on arbitrary words, which yields 1/16 by [1, Theorem 7.1]. Here W counts witnessed rises and D counts descents.")
p("Our argument uses a stronger condition on a smaller class of walks. At high levels a descent is forbidden if it has a witness. This allows us to reject whole branches in the proof. The argument does not establish W ≤ D on arbitrary words, Chardine’s Conjecture 7.3.")
cap("Status. Partial result, awaiting independent review. The certificate uses Lean’s native evaluator. Section 6 states the exact trust assumptions. No claim of priority is made.")
stop()

start(2,"An obstruction at a first crossing")
head("2    The first crossing")
p("We use Chardine’s Definition 3.1 [1]. A walk u starts at an integer u(0) ≤ 0 and changes by one in either direction at each step. At times t with u(t) ≤ 1 either step is allowed. At every other time, step t goes up exactly when there is a witness s &lt; t satisfying")
eq("u(t) = u(s) + 1, &nbsp;&nbsp;&nbsp; Σ<sub>s ≤ i &lt; t</sub> (u(i) − u(s)) = −1.")
p("Equivalently, the mean from s through t is u(s). For example, the heights 0, −1, 0, 1 have mean zero. Translating them up by one gives a witness forcing a rise at the last height, 2.")
p("<b>Theorem 2.</b> At every time t in every such play, &nbsp;19 u(t) ≤ t + 194.")
sub("Reducing a long climb to a short suffix")
p("Write D(i,j) for the number of down-steps in [i,j). Suppose n is the first time at which 9(u(n) − 1) &gt; D(0,n) + 88. For each cut s ≤ n define")
eq("g(s) = 9(u(n) − u(s)) − D(s,n).")
p("Subtracting the inequality at any earlier s shows that g(s) is strictly positive for s &lt; n. Moreover, if u(s) ≤ 1, then g(s) &gt; 88 + D(0,s). Thus every cut encountered with g(s) ≤ 88 is at height at least two. This even excludes s = 0.")
p("Read the suffix backwards from g(n) = 0. Prepending a rise adds 9. Prepending a descent subtracts 10. The checker must reject both branches, and it fails if a cut ever exceeds 88. At a nonempty suffix, a nonpositive g contradicts the first crossing. For a descent the checker tests whether a witness has already appeared in the suffix. For a rise it records the conditions an earlier witness would have to meet.")
sub("Why finitely many checks suffice")
p("A real first crossing must follow one of the two branches at each cut. It cannot run out of steps while g ≤ 88. Sections 3 and 4 show that none of the remaining tests can reject this path. The checked tree closes every branch before leaving this range, a contradiction.")
p("Consequently 9(u(t) − 1) ≤ D(0,t) + 88. Substituting 2D(0,t) = t − u(t) + u(0) and using u(0) ≤ 0 gives Theorem 2. The greatest attainable height by time L is therefore at most (L + 194)/19.")
stop()

start(3,"Ordering witness origins")
head("3    Which pasts are possible?")
p("At a cut s, a rise at t ≥ s with no witness in the suffix still needs an origin a &lt; s. Write h = u(t) − 1. Record the pair y = (z<sub>y</sub>, r<sub>y</sub>) defined by")
eq("z<sub>y</sub> = h − u(s), &nbsp;&nbsp;&nbsp; r<sub>y</sub> = Σ<sub>s ≤ j ≤ t</sub> (h − u(j)).")
p("A genuine origin has u(a) = h and Σ<sub>a ≤ j &lt; s</sub> (u(j) − h) = r<sub>y</sub>. For every j ≤ s &lt; n, positivity of g(j) also gives")
eq("9(u(j) − u(s)) + D(j,s) ≤ g(s) − 1. &nbsp;&nbsp;&nbsp; (1)")
p("Set V(y) = r<sub>y</sub> − z<sub>y</sub>(z<sub>y</sub> + 1)/2. Telescoping the potential p(p − 1), with p = u(j) − u(a), shows that V(y) is the sum of 2p − 1 over descents from a to s. This is the down-step identity of [2] with an endpoint correction.")
sub("A test for two successive origins")
p("Suppose x is realized at i and y at a ≤ i. We retain only a lower bound d on D(i,s), with even error e = D(i,s) − d. Initially x = (0,0), i = s and d = 0. Put")
eq("z = z<sub>y</sub> − z<sub>x</sub>, &nbsp; b = g(s) − 1 − 9z<sub>y</sub> − d, &nbsp; T = V(y) − V(x) + 2zd.")
p("For k = D(a,s) − d, we must have max(0,z) ≤ k ≤ b. Also T is the sum of 2(u(j) − u(a)) − 1 over descents in [a,i), minus 2ze. Hence T and k have the same parity. The jth descent in forward order leaves height at least u(a) − j + 1. This gives T ≥ −(k − e)² − 2ze ≥ −k², since z ≤ k − e.")
p("Number the descents backwards from i, starting at rank e + 1. At rank j, departure height relative to u(a) is at most j − z by the number of descents left, and at most floor((b − j)/9) by (1). The first bound follows because at most j descents separate that level from u(i). The initial e unused ranks contribute −2z each. Thus")
eq("T ≤ Σ<sub>j = 1,…,k</sub> min(2(j − z) − 1, max(−2z, 2 floor((b − j)/9) − 1)).")
p("Use the least passing k and update d to d + k. The resulting lower bound differs from the true count by an even number, preserving the hypothesis for the next origin.")
stop()

start(4,"The finite certificate")
head("4    Why pairs can miss the obstruction")
p("At each stage the test first requires that every remaining query could occur earlier than or at the present origin. It then tries each as the next origin, keeping the least rank from Section 3. If a real past exists, take its latest remaining origin, allowing ties. Induction keeps this order alive. Thus failure on any selected subset rules out the whole branch.")
sub("One leaf, calculated explicitly")
p("Consider this suffix of 65 steps, written in forward order. Index its steps from zero. A plus sign denotes a rise.")
put(L+6,y+11,"++--+++++-+-----+++++-+-+----+-++++-+-+-+-+-+-+--+++--+++-+-+-+++","UI",11.6,TEAL)
gap(24)
p("It has g = 53. The rises at steps 20, 42 and 54 have no witness within the suffix. All three request the same relative height 3, so (1) allows at most 52 − 27 = 25 descents from each origin to the cut.")
table(["Step","Missing area","V","First possible rank"],[L+55,L+190,L+285,R-11],
      [["20","15","9","15"],["42","0","−6","6"],["54","−18","−24","6"]])
p("An origin with V = −6 or −24 cannot come first in the backwards scan. Either would leave at most 19 ranks. For equal heights and b ≤ 19, the upper sum in Section 3 is at most 12, too little for the required increase of 15 or 33.")
p("After starting at 9, at least 15 ranks have been used. With at most ten left the upper sum is at most one, so the next value must be −6. The decreases 15 and 18 cost at least five and six more ranks respectively, by the square bound and parity. This requires 26 ranks. Each pair alone passes the test, as verified by direct kernel reduction in Triple.lean.")
sub("Accounting for every branch")
p("The guide has 59,921 splits and 59,922 leaves. Of these, 9,995 contradict positivity, 11,564 have a witnessed descent, 3,683 fail a single request and 34,680 fail a joint test. The maximum depth is 78. The largest subset used has 14 requests.")
cap("The generator may stop looking for a contradiction and split again. A search timeout cannot certify a leaf. Lean verifies both children, all rejected cases and exact consumption of the guide.")
stop()

start(5,"From a game to a sequence")
head("5    A finite estimate at every index")
p("We adapt Chardine’s window argument [1, §§2 to 4]. Fix L² &lt; n and an integer c ≥ 0 with a(j) ≤ a(n) + nc for j ≤ n. Let u(0) = −c and let the next L signs of the sequence be the steps of u. For 0 ≤ s ≤ t ≤ L, summation by parts gives")
eq("a(n+t) − a(n+s) = (n+t)(u(t) − u(s)) − Σ<sub>s ≤ i &lt; t</sub> (u(i) − u(s)).")
p("The absolute values of the sum and of a(n+t) − a(n) − n(u(t)+c) are at most t², by unit steps. If u(t) ≥ 2 and t &lt; L, the candidate a(n+t) − (n+t+1) exceeds a(n)+nc, since n &gt; (t+1)². It can only collide within the window.")
p("A collision at n+s, s &lt; t, forces the sum plus one to be a multiple of n+t. Its absolute value is smaller than n+t. Thus the sum is −1 and u(t) = u(s)+1. The converse follows by substitution. This proves the game rule, so Theorem 2 applies.")
sub("Closing the induction")
p("Write B(N) = N² + 464N(floor(√N) + 3). Suppose 38a(j) ≤ B(n) for j ≤ n. Choose c as the integer part of (B(n) − 38a(n))/(38n), plus one. This choice covers the past and costs at most 38n above the bound. Hence")
eq("38a(n+L) ≤ B(n) + 2nL + 426n + 38L².")
p("For N ≥ 16 set k = floor(√N), L = k − 1 and n = N − L. Then L² &lt; n ≤ L(k+3), using k ≥ 4 and N &lt; (k+1)². The increase in the square term is 2nL + L². The remaining increase is at least 464L(k+3) ≥ 464n, covering the rest. As B is increasing, strong induction applies. For N &lt; 16 use 2a(N) ≤ N(N+1). Division by N² gives the limsup.")
sub("Subtractions")
p("Let β(n) = n − 2S(n). The step identity Δa = (n+1)Δβ gives a(n) ≤ nβ(n) by induction, hence β(n) ≥ 0. Fix c &gt; 1/38 and choose K ≥ 1 with a(n) ≤ cn² for n ≥ K. Then n(β(n) − cn − K) ≤ a(n), initially at K since β(K) ≤ K. The induction hypothesis gives β(n) ≤ 2cn + K. When n increases by one, the left side changes by Δa + β(n) − c(2n+1) − K ≤ Δa. This proves the next case. Since S(n) = (n − β(n))/2, we get S(n)/n ≥ 1/2 − c − K/(2n). Taking the lower limit and then letting c decrease to 1/38 gives 9/19.")
stop()

start(6,"Proof and sources")
head("6    Verification and scope")
p("The accompanying archive contains all 24 local modules, the search guide, two independent implementations of the finite tests, and the replay and axiom reports. The numerical theorems are checked from the recurrence, without importing a theorem about Recamán’s sequence from an external project.")
sub("Reading the formal proof")
p("<b>Game.</b> The lemma <i>arrives</i> in Rank.lean proves the descent test preserves an even underestimate. Ordering.lean proves that a genuine set of origins survives in some order. GuideProof.lean proves that the checker cannot close a path belonging to a first violation.")
p("<b>Uniform bound.</b> BoundedRecord.lean quantifies over arbitrary certificates. CheckNine.lean feeds the verifier the 458,597-byte guide. Nineteen.lean combines its verdict with the displacement identity.")
p("<b>Sequence.</b> Sequence.lean defines the recurrence and proves the local collision identity. Windows.lean gives the block estimate. Effective.lean and Asymptotic.lean establish the finite bound and limsup. Subtractions.lean counts decreases directly and proves the lower density.")
sub("What is trusted")
p("Lean 4.33.1 replayed all 24 modules. Of 58 named results, 51 use at most propositional extensionality, classical choice and quotient soundness. Seven depend on one additional axiom generated by <i>native_decide</i> for the guide. This step trusts Lean’s compiler and runtime. Kernel replay preserves that assumption.")
p("The C++ generator reproduced the guide byte for byte. A separate Python program recovered heights and prefix sums at each leaf and checked every rejection. These checks complement the formal argument. They do not constitute independent peer review.")
cap("AI assistance. Codex developed the argument, search code, Lean proofs and draft text in this research project. Sarvesh Kapre reviewed the argument. This author preprint has not been peer reviewed.")
sub("References")
ref("[1] C. Chardine. <i>Recamán’s sequence at high altitude.</i> arXiv:2612.03291 (2026).","https://arxiv.org/abs/2612.03291")
ref("[2] C. Chardine. <i>OPEN.md.</i> Author’s notes on Conjecture 7.3 and the down-step identity.","https://github.com/eyusd/recaman-growth/blob/main/OPEN.md")
ref("[3] AFTD. <i>In Every Finite Integer Walk the Number of Witnessed Rises Is at Most Nine Sevenths of the Descents.</i> Research report, 13 December 2026.","https://rainwangphy.github.io/aftd-platform/blog/2026-12-13-op-2872/")
stop()
C.save()
