"""Generate the five-page preprint. Requires ReportLab and Georgia and Arial TTF fonts.
Pass the directory containing the fonts as the first argument on other platforms."""
from pathlib import Path
import sys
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
title="The exact exponential rate of witness density in a strip"
C.setTitle(title)
C.setAuthor("Sarvesh Kapre · AI-assisted preprint")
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
    put(L,41,"WITNESS DENSITY     /     PREPRINT V1",'Bold',8.4,TEAL)
    put(R,41,label.upper(),'UI',8.5,MID,'right')
    line(L,53,R)
    put(L,806,'Sarvesh Kapre     /     13 December 2026','UI',8.5,MID)
    put(R,806,f'{i}    /    5','Bold',9,MID,'right')
    line(L,786,R)
    y=76
def stop():
    print("page",num,"bottom",round(y,1))
    if y>785: print("OVERFLOW")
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
def p(s,pt=10.9,ld=16.5,sp=9,col=INK,base='Body',pad=0):
    global y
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


start(1,"Main result")
put(L,98,"The exact exponential rate of",'Strong',23)
put(L,129,"witness density in a strip",'Strong',23)
put(L,155,"Sarvesh Kapre     ·     13 December 2026     ·     Preprint v1     ·     AI-assisted",'UI',10.6,TEAL)
y=177
p("<b>Abstract.</b> How close can a walk confined to a strip come to having every rise witnessed? We answer the exact-rate question in §5 of AFTD [2]. Each extra unit of width allows the optimal unwitnessed fraction to decay at exponential rate 3/5. The upper bound on density comes from counting two consecutive rises in each witness window. For the matching construction we retain the limiting efficiency of AFTD’s neutral words. The finite inequalities and the optimal exponential base are formalized in Lean.")
sub("1    The question")
p("Let u(0), …, u(N) be integers, with successive differences +1 or −1. We call t a rise when u(t+1) = u(t)+1. In Chardine’s terminology [1], an earlier index s witnesses this rise if")
eq("u(t) = u(s)+1    and    ∑<sub>s ≤ i &lt; t</sub> (u(i) − u(s)) = −1.")
p("Write U for the number of rises, W for the number having at least one witness and E = U − W. A walk lies in a strip of width H if all vertices lie in some interval [b, b+H]. It is closed if the two endpoints agree.")
gap(2)
box(L,y,R-L,121,WASH)
gap(10)
p("<b>Theorem.</b> Fix an integer h ≥ 0. Among closed walks with U positive and width at most h+3, let e(h) be the infimum of E/U. Then",11,16.5,6,INK,'Body',12)
p("<b>     (1/5) (3/5)<super>h</super>  ≤  e(h)  ≤  (3/5)<super>h</super>.</b>",12.3,18.5,6,TEAL,'Body',12)
p("The bounds persist under any prescribed minimum length. They also hold if the walk is allowed to have different endpoints.",10.9,16,0,INK,'Body',12)
gap(26)
p("Taking h-th roots gives the limit 3/5. Equivalently the least width that permits E/U ≤ ε is log(1/ε)/log(5/3) + O(1) as ε tends to zero.")
sub("Relation to earlier work")
p("AFTD [2, 3] gave a lower estimate on the unwitnessed fraction with base about 0.382 and constructed examples with base 2/3. The authors explicitly identified the factor 3/5 in their construction. Our main contribution is a universal inequality proving that this rate is optimal.")
p("Chardine asks whether W is always at most the number of descents. Closed walks satisfy this automatically. The present theorem gives a finite cutoff at each width and leaves his unrestricted conjecture open.",10.6,15.5)
stop()

start(2,"Local inequality")
head("2    Counting a pair inside a witness")
p("Fix an integer y. On a rise from x define the signed quantity f<sub>y</sub> = 2(y − x) − 3. Give every descent value zero. If s witnesses a rise at t from y, then")
eq("∑<sub>s ≤ i &lt; t</sub> f<sub>y</sub>(i) = 0.                                                               (1)")
p("Indeed put r = y − 1 and F(x) = (x − r)(x − r + 1). For a step from x to x′ the quantity 2(x − r) + F(x′) − F(x) equals −2f<sub>y</sub>. Over the window the area contributes −2 and the potential contributes 2.")
p("The negative area forces a visit below y−1 in [s,t). Let j be the last such visit. Since the walk reaches y at t, its steps at j and j+1 must both be rises. Their departure heights are y−2 and y−1. In particular both occur inside the window.")
gap(4)
box(L,y,R-L,102,WASH)
for j,ht in enumerate([2,1,0,1,2,3]):
    x=L+23+j*35
    if j:
        C.setStrokeColor(HexColor(TEAL if j in [3,4] else GOLD if j==5 else MID))
        C.setLineWidth(2.1)
        C.line(x-35,H-y-78+19*[2,1,0,1,2,3][j-1],x,H-y-78+19*ht)
    C.setFillColor(HexColor(TEAL if j in [2,3] else GOLD if j==4 else MID))
    C.circle(x,H-y-78+19*ht,3.2,fill=1,stroke=0)
for j,s in [(1,"s"),(2,"j"),(4,"t")]:
    put(L+23+j*35,y+[0,49,92,0,30][j],s,'Bold',10.3,MID,'center')
put(L+227,y+23,"The shortest witness window",'Bold',10.5,INK)
put(L+227,y+44,"From s the relative heights are 0, −1, 0.",'UI',10,MID)
put(L+227,y+61,"The two teal rises contribute +1 and −1.",'UI',10,MID)
put(L+227,y+78,"The orange rise at t is witnessed.",'UI',10,MID)
gap(117)
sub("A nonnegative running sum")
p("Write I for the indicator of a witnessed rise at the current time, J for the indicator that the immediately preceding step was a witnessed rise. Initially J = 0. Define δ<sub>y</sub> on descents to be zero. On a rise from x put d = y−x and start with max(0, 2d−3). Apply these adjustments.")
table(["d","2","1","0","−1","Other"],[L+42,L+129,L+215,L+296,L+379,R-18],
    [["Add","5(1−I)","5J − I","−3I","−2J","0"]])
p("<b>Claim.</b> Every prefix sum of δ<sub>y</sub> is nonnegative. In all cases δ<sub>y</sub> ≥ f<sub>y</sub>. In (1) the pair contributes at least five extra units. If its first rise has no witness it receives the bonus at d = 2. Otherwise its successor receives the bonus at d = 1.")
p("Induct on the prefix length. Before a witnessed rise from y there are at least five units, by the claim at s and (1). Its cost is three. Immediately after it at least two remain, enough for the possible cost at y+1. Before a witnessed rise from y−1, apply (1) at y−1. The same window has positive sum at y since each rise adds two more. This covers the cost of one. All other changes are nonnegative.")
stop()
start(3,"The exponential bound")
head("3    Combining the height estimates")
p("Here is the step that determines the base. Write R = 5/3. For each step define P<sub>y</sub> to be zero on descents. On rises use the same d, I, J as on the previous page and the following table.")
table(["d","P at level y"],[L+114,R-18],[
    ["Below −1","0"],["−1","−2J"],["0","−3I − (10/3)J"],["1","−6I"],
    ["At least 2","−3(d+1) + (27/5)(1−I) R^d"]],4)
p("At every step,")
eq("δ<sub>y</sub> + R P<sub>y−1</sub>  ≤  P<sub>y</sub>.                                                                (2)")
p("At d = −1 and 0 the relation is equality. At 1 the left side equals −6I − (5/9)J. At 2 the two sides are 1 + 5(1−I) − 10I and −9 + 15(1−I), equal. Above 2 the exponential terms cancel. The remaining identity is")
eq("(2d−3) − 3R d = −3(d+1).")
p("Thus 3R = 5 is the cancellation needed for the linear terms. The reward for the two consecutive rises makes the same R work in the three central cases.")
sub("The strip inequality")
p("Sum (2) over the walk. By §2, the total of δ<sub>y</sub> is nonnegative. The total of P<sub>y</sub> starts at zero below all relevant heights, so by induction it is nonnegative for every integer y.")
p("For a walk in [b,b+k+1], take y = b+k. Every rise has 0 ≤ d ≤ k. A witnessed rise contributes at most −3. Each remaining rise contributes at most −3 + (27/5)R<super>k</super>. Consequently")
eq("U  ≤  (9/5) R<super>k</super> E.                                                                  (3)")
p("Putting k = h+2 gives U ≤ 5R<super>h</super>E. This proves the lower bound for e(h), and excludes E = 0 for every finite walk with a rise.")
sub("A cutoff for the unrestricted conjecture at fixed width")
p("Let D count the descents. If W &gt; D, then E = U−W &lt; U−D = u(N)−u(0) ≤ k+1. As E is integral, E ≤ k. Also N = U+D &lt; 2U. Equation (3) implies")
eq("N  &lt;  (18/5) k (5/3)<super>k</super>     for a counterexample of width k+1.")

stop()

start(4,"Matching construction")
head("4    Retaining the efficiency of neutral words")
p("We use AFTD’s construction [2, §4]. A sign word w starts at zero. Write |w| for its length, Δ(w) for its final height and A(w) for the sum of its departure heights. A word with both Δ and A zero is neutral. Concatenation gives")
eq("A(xz) = A(x) + A(z) + |z| Δ(x).")
p("A rise is witnessed if the word before it ends in a segment of displacement 1 and area −1. In particular prepending a word preserves all witnesses. Put S(w) equal to the number of rises with such a suffix. Only the inequality S(w) ≤ W is needed.")
sub("One more level")
p("Take a neutral word v of length n in [−h−1,2]. Write + and − for the two signs. With integer j ≥ 1 form the word G by concatenating an initial block B and j copies of a period P, where")
eq("B = (+−)<super>3n</super>(−+)<super>3n</super>,            P = [+ (+−)<super>n</super> −] [− v<super>3</super> +].")
p("The parts of P have areas 3n+1 and −3n−1. The first part stays in [0,2], and the second shifts v down one level. Thus G is neutral in [−h−2,2]. Before the i-th loop rise in the first part, numbered from zero, the total displacement is 1 and the area is 3i. The prefix (+−)<super>3i+1</super> in B has displacement zero and area 3i+1. Removing it leaves the required suffix. The copies of v keep their own witnesses. Therefore")
eq("|G| = 12n + j(5n+4),           S(G) ≥ j(n+3S(v)).                         (4)")
sub("Passing to the sharp exponent")
p("We prove that for every h ≥ 0 and every integer m ≥ 1 there are arbitrarily long neutral words in [−h−1,2] satisfying")
eq("m 5<super>h</super> (|v| − 2S(v))  ≤  (m+1) 3<super>h</super> |v|.                                        (5)")
p("For h = 0 take B with arbitrarily large n. For the next level use (5) with 2m in place of m. Choose both n and j at least 16m 5<super>h</super>, with n also exceeding the requested length. Equation (4) gives")
eq("|G| − 2S(G) ≤ 3j(n − 2S(v)) + 12n + 4j.")
p("After multiplication by m 5<super>h+1</super>, the first term is at most 15(m+1/2) 3<super>h</super> jn. The two remaining terms total at most 5jn. Their sum fits below 15(m+1) 3<super>h</super> jn, proving (5) at h+1. Since a closed walk has U = |v|/2, letting m grow proves e(h) ≤ (3/5)<super>h</super>.")
stop()
start(5,"Formal statements and sources")
head("5    What was verified")
p("Lean 4.33.1 checks the inequalities for every finite length. The upper bound uses a sum over individual steps. The lower bound constructs sign words and maps them to integer walks. Neither proof uses a search over example walks.")
sub("Theorems in the accompanying source")
p("<b>Strip.upper</b> proves (3) for every integer walk with steps of size one in either direction. The prefix-sum argument is <i>Strip.nonneg</i>. Summation across levels is <i>Strip.positive</i>. The bound on counterexample length is <i>Strip.cutoff</i>.")
p("<b>Strip.Build.realize</b> proves the following quantified form of (5). For each h, m and length threshold t there is a walk longer than t, starting and ending at zero, in [−h−1,2] with m 5<super>h</super> E ≤ (m+1) 3<super>h</super> U. The theorem allows m = 0, with the useful conclusions coming from positive m.")
p("<b>Strip.sharp</b> identifies 5/3 as the least nonnegative real number r for which some C &gt; 0 makes U ≤ C r<super>h</super> E hold at all widths h+3. One may restrict to closed walks and require the length to exceed any fixed function of h. The theorem uses the m = 1 construction to exclude every smaller r. The infimum and logarithmic formulations on page 1 follow on paper from the finite inequalities.")
sub("Independent checks")
p("A Python test compared the area formula with the literal witness definition on all 32,767 sign words of lengths zero through fourteen. It also checked the prefix sums in §2 and the bound in §3. Three applications of the construction starting from +−−+ gave lengths 240, 12,512 and 650,656. These finite tests are separate from the proofs.")
sub("References")
ref("[1] Clément Chardine. <i>Recamán’s sequence at high altitude.</i> arXiv:2612.03291v1, 2026. See §7, especially Conjecture 7.3.","https://arxiv.org/abs/2612.03291")
ref("[2] AFTD. <i>Balanced sign walks in strips of width h+3 achieve witness density at least 1 − (2/3)<super>h</super>.</i> 9 December 2026. Construction in §4 and exact-rate question in §5.","https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-arxiv-2612-03291-5/")
ref("[3] AFTD. <i>Fibonacci bound for unwitnessed rises in a strip.</i> Formal theorem, 9 December 2026.","https://rainwangphy.github.io/aftd-platform/d/recaman_strip_unwitnessed_rise_fibonacci_bound/")
gap(5)
cap("Sarvesh Kapre set the research objective. OpenAI Codex developed the counting argument, sharpened the estimate for AFTD’s construction, implemented the formalization and tests, and drafted this paper. The work awaits human and external review. No claim of publication priority is made.")
stop()
C.save()
