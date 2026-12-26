"""Rebuild the four-page research note with ReportLab and DejaVu fonts."""
import os
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont

base = Path(os.environ.get("DEJAVU_DIR", "/usr/share/fonts/truetype/dejavu"))
for k, n in {"T":"Serif", "B":"Serif-Bold", "S":"Sans", "H":"Sans-Bold"}.items():
    fm.registerFont(TTFont(k, str(base / ("DejaVu" + n + ".ttf"))))
fm.registerFontFamily("T", normal="T", bold="B")
author = "David Díaz Merino"
repo = "https://github.com/DavidDiazMerino/candy-nim-lean"
title = "Two conjectures on three-pile Candy Nim"
c = Canvas("Candy-Nim.pdf", pagesize=A4, invariant=True)
c.setTitle(title)
c.setDateFormatter(lambda *_: "D:2026")  # Record only the year in reproducible builds.
c.setAuthor(author)
c.setSubject("Combinatorial game theory · Lean 4")
W, H = A4
x = 52
w = W - 2*x
dark, accent, gray, tint = map(HexColor, ["#152e36","#006757","#44636b","#eaf5f1"])
def label(a, b, text, font="S", sz=9, col=gray, right=False):
    c.setFillColor(col)
    c.setFont(font, sz)
    assert fm.stringWidth(text,font,sz) <= w+1, text
    (c.drawRightString if right else c.drawString)(a, b, text)
def page(n, short):
    global y
    label(x, H-39, "CANDY NIM    /    RESEARCH NOTE", "H", 8.3, accent)
    label(W-x, H-39, short.upper(), "S", 8.3, gray, True)
    for yy in (H-49,49):
        c.setStrokeColor(HexColor("#acc7c5"))
        c.line(x,yy,W-x,yy)
    label(x,30,author+"    /    v1.0    /    Preprint","S",8)
    label(W-x,30,f"{n}   /   4","H",8.5,accent,True)
    y=H-66
def end():
    print("Page", c.getPageNumber(), "bottom",round(y))
    assert y>=47
    c.showPage()
def head(t, sz=17):
    global y
    y-=sz+3
    label(x,y,t,"B",sz,dark)
    y-=11
def sub(t):
    global y
    y-=16
    label(x,y,t,"H",11,accent)
    y-=7
def p(text, size=11, gap=8, col=dark):
    global y
    box=Paragraph(text,ParagraphStyle('p',fontName="T",fontSize=size,leading=size*1.41,textColor=col))
    yy=box.wrap(w,800)[1]
    y-=yy
    box.drawOn(c,x,y)
    y-=gap
def eq(t):
    global y
    y-=28
    c.setFillColor(tint)
    c.roundRect(x,y,w,27,3,stroke=0,fill=1)
    label(x+12,y+8,t,"S",10.6,accent)
    y-=9

page(1,"Results")
head(title,20)
label(x,y-9,author+"    ·    Preprint v1.0    ·    Combinatorial game theory","S",10,accent)
y-=25
p("<b>Abstract.</b> We prove the conjecture in Remark 5.3 of Mani, Nelakanti, Rubinstein-Salzedo and Tholen [1] and disprove their conjecture following Definition 4.4. A finite table of lower bounds extends to unbounded piles by tracking blocks of 32 candies. For the second conjecture an alternative opening gives the losing player at least two additional candies on an infinite family of positions. We supply Lean 4 certificates and an independent computation.")
sub("1    Rules and notation")
p("A move removes a positive number of candies from one pile. The player making the last move wins. Each player first prioritizes winning, then maximizes the number of candies collected. We keep empty piles, write ⊕ for bitwise xor and use brackets for unordered triples.")
p("By Bouton’s theorem [2], a triple is losing for the player to move precisely when its xor is zero. Call such a triple balanced. From a balanced position Luca plays first and Windsor can force a win. After each of Luca’s moves, Windsor must restore balance to preserve a forced win.")
p("Write W for Windsor’s total under optimal play and N for the initial total. The margin in [1] is Luca’s total minus Windsor’s, so V = N − 2W. For D a power of two and m a positive integer, put")
eq("G(D, m) = [D − 1, Dm, Dm + D − 1].")
p("These triples are balanced because Dm has zeroes in all bit positions occupied by D − 1.")
sub("2    Main results")
p("<b>Theorem 1.</b> For every integer m ≥ 1 we have W(G(32, m)) = m + 13. Equivalently,")
eq("V([31, 32m, 32m + 31]) = 62(m − 1) + 98.")
p("The authors of [1, Proposition 5.2] give an attaining strategy and report numerical checks for m &lt; 12 in Remark 5.3. We prove the matching bound for arbitrary play.")
p("<b>Theorem 2.</b> For every integer m ≥ 2, Luca can limit Windsor to m + 17 candies in G(64, m). The opening sequence required by [1, Definition 4.4(1)] gives Windsor at least m + 19, even allowing arbitrary continuation after that sequence.")
p("Thus no choice of the contractive function makes that family universally optimal. The comparison among strategies within the family in [1, Theorem 4.5] is a separate question.")
end()

page(2,"Finite certificate")
head("3    A lower bound for every play")
sub("Balanced rounds")
p("Permuting piles as necessary, a complete round has the form")
eq("(u, v, w)   →   (u, v, y)   →   (u, x, y),       w = u ⊕ v,       y = u ⊕ x.")
p("Here Luca removes w − y &gt; 0 and Windsor removes v − x &gt; 0. Windsor cannot restore balance on the pile Luca just reduced, since that would require returning it to w. On the middle pile the only balancing move is to x. The other pile would have to decrease from u to v ⊕ y. Hence the indicated reply is forced whenever u ≤ v ⊕ y.")
p("A lower bound that holds for every complete sequence of balanced rounds applies to Windsor’s optimal total. For an upper bound we give a particular sequence in which every reply is forced. These two types of certificate avoid any assumption about tie-breaking.")
sub("The table")
p("For 0 ≤ u, v &lt; 128 let p(u, v) be byte v of row u of the accompanying Table.lean, counting from byte zero at the least significant end. The entries were generated by minimizing Windsor’s accumulated take over all legal balanced rounds, working recursively toward smaller totals. Their use in the proof requires only the following checks.")
p("<b>(i)</b>  p(0, 0) = 0,     p(31, 32) = 14,     p(63, 64) = 20.")
p("<b>(ii)</b>  p(u, v) = p(v, u) = p(u, u ⊕ v).")
p("<b>(iii)</b>  For 0 ≤ x &lt; v with u ⊕ x &lt; u ⊕ v,")
eq("p(u, v) + x ≤ p(u, x) + v.")
p("<b>(iv)</b>  For all integers 0 ≤ u, i, j &lt; 32,")
eq("p(u, 32 + i) + j ≤ p(u, 32 + j) + 31 + i.                                      (1)")
p("Lean checks these finite statements by kernel reduction. The symmetry in (ii) generates all permutations of a balanced triple. By (iii), each round decreases the table entry by at most Windsor’s take. The sum of those decreases telescopes to the initial entry, by (i). Thus W ≥ p(u, v) whenever all three initial piles are below 128.")
sub("Why the extra inequality matters")
p("A decrease of a large pile can leave a larger residue modulo 32. In that case (iii) need not apply to the residues. Inequality (1) allows this increase and leaves one candy of slack for each block removed. The next page makes this accounting precise.")
end()

page(3,"Unbounded piles")
head("4    Extending the bound to all m")
p("Assume at least one pile is below 32. This persists as candies are removed. Let I denote an indicator. Write c(t) for a reduced pile size and e(t) for its extra block count.")
eq("c(t) = (t mod 32) + 32 · I[t ≥ 32],        e(t) = max(0, ⌊t / 32⌋ − 1).")
p("Thus t = c(t) + 32e(t). For a balanced triple (u, v, w), define the potential")
eq("F(u, v) = p(c(u), c(v)) + max(e(u), e(v)).")
p("The two piles other than the small pile have equal quotients upon division by 32, since the xor of these quotients is zero. Clipping preserves the low five bits and maps equal nonzero quotients to 1. Thus the clipped triple is balanced. The maximum extra count is independent of the selected pair, so (ii) makes F invariant under permutations.")
sub("One round")
p("We prove F(u, v) − F(u, x) ≤ v − x using the round notation from Section 3.")
p("<b>Equal counts.</b> Suppose e(v) = e(x). Then e(w) = e(y) as well. If u &lt; 32, the other two quotients agree at each endpoint. If u ≥ 32, one of v and w starts below 32 and stays there. The quotient of its partner then stays equal to that of u. Both decreases survive clipping, with c(v) − c(x) = v − x. Apply (iii) to the clipped round.")
p("<b>Block crossing.</b> Suppose d = e(v) − e(x) ≥ 1. The preceding argument for large u implies u &lt; 32. In particular e(u) = 0. If x &lt; 32, both clipped piles decrease from at least 32 to below 32. Inequality (iii) bounds the drop in p by c(v) − c(x), and the extra d is at most 32d. Otherwise write c(v) = 32 + i and c(x) = 32 + j. By (1),")
eq("F(u, v) − F(u, x) ≤ 31 + i − j + d ≤ 32d + i − j = v − x.")
p("This proves the claim in every case. Summing to the terminal position gives W ≥ F(31, 32m) = 14 + (m − 1) for G(32, m).")
sub("Attaining the bound")
p("For m &gt; 1 in G(D, m), Luca reduces the largest pile to D(m − 1). Windsor must take one from Dm. Indeed, the xor of the two consecutive multiples of D is at least D, so the pile D − 1 cannot give a balancing reply. Reordering gives G(D, m − 1). Call this a flip-flop round.")
p("Use m − 1 such rounds for D = 32. From [31, 32, 63], reduce 63 to 3, forcing 32 to 28. This gives G(4, 7). Six flip-flops lead to [3, 4, 7]. Reduce 7 to 1, forcing 4 to 2. From [1, 2, 3] remove 3, forcing 2 to 1. The last two singletons split evenly. Windsor takes 4 + 6 + 2 + 1 + 1 = 14 in this tail. Since N = 64m + 62, Theorem 1 follows.")
end()

page(4,"Counterexamples")
head("5    A different opening")
p("In G(64, m), clause (1) of Definition 4.4 in [1] requires m − 1 flip-flops, leaving [63, 64, 127]. The table bound gives Windsor at least 20 further candies. Thus Windsor takes at least m + 19, regardless of subsequent choices.")
p("Instead use m − 2 flip-flops. At [63, 128, 191], compare the prescribed opening A followed by a possible continuation with the alternative B. Each line is a full round. Reorder the piles after each round. The reply condition in Section 3 holds in every row.")
rows=[
("Route","Luca","Windsor","Remaining piles","Windsor total"),
("A1","191 → 64","128 → 127","63, 64, 127","1"),
("A2","127 → 7","64 → 56","7, 56, 63","9"),
("B1","191 → 65","128 → 126","63, 65, 126","2"),
("B2","63 → 60","126 → 125","60, 65, 125","3"),
("B3","125 → 122","60 → 59","59, 65, 122","4"),
("B4","59 → 56","122 → 121","56, 65, 121","5"),
("B5","121 → 7","65 → 63","7, 56, 63","7")]
for i,row in enumerate(rows):
    y-=19
    c.setFillColor(dark if not i else tint if i in (2,7) else HexColor("#f5f7f7"))
    c.rect(x,y,w,18.5,stroke=0,fill=1)
    for offset,t in zip([9,72,168,265,388],row):
        label(x+offset,y+5.6,t,"H" if i in (0,2,7) else "S",9,HexColor("#ffffff") if not i else dark)
y-=9
p("Both routes reach G(8, 7). Six flip-flops lead to [7, 8, 15]. Reduce 15 to 1, forcing 8 to 6. This gives G(2, 3), where two flip-flops and the six-candy ending from Section 4 cost Windsor four in total. The common tail costs 6 + 2 + 4 = 12. Thus B gives Windsor (m − 2) + 7 + 12 = m + 17. Route A attains m + 19, and the bound at [63, 64, 127] excludes any better continuation for Luca after A1. This proves Theorem 2.")
sub("Verification and disclosure")
p("In Results.lean, Candy.remark53 proves the exact margin. Candy.fractalCounterexamples proves the alternative beats every continuation after the required prefix by at least two candies for Luca. Lean checks the balanced-round model, including the forced-reply criterion. The use of Bouton’s theorem and the identification of the prescribed prefix with [1] are mathematical reductions outside Lean. No claim of global priority is made.",10.2)
p("OpenAI Codex assisted with the literature search, mathematical arguments, code, formalization, verification and writing. The repository includes reproducible Lean 4.37.0 checks, a separate Python audit and the source of this note.",10.2)
p('<link href="'+repo+'/tree/v1.0" color="#006757">github.com/DavidDiazMerino/candy-nim-lean/tree/v1.0</link>',10)
sub("References")
p('[1] N. Mani, R. Nelakanti, S. Rubinstein-Salzedo and A. Tholen. P play in Candy Nim. Games of No Chance 6, MSRI Publications 71 (2025), 405–432. <link href="https://doi.org/10.1017/9781009565486.018" color="#006757">doi.org/10.1017/9781009565486.018</link>. See pp. 412 and 417.',9.5,5)
p('[2] C. L. Bouton. Nim, a game with a complete mathematical theory. Annals of Mathematics, second series, 3 (1901–1902), 35–39.',9.5)
end()
c.save()
