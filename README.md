# Two conjectures on three-pile Candy Nim

**David Díaz Merino** · Preprint v1.0 · Combinatorial game theory

[Read the paper](Candy-Nim.pdf) · [Lean statements](Results.lean) · [Verification log](verification.log) · [Ejemplo en español](Partida.html)

This repository addresses two conjectures by Mani, Nelakanti, Rubinstein-Salzedo and Tholen in [*P play in Candy Nim*, Games of No Chance 6, pp. 405–432](https://doi.org/10.1017/9781009565486.018). In Candy Nim the last move wins. Both players maximize the number of candies they collect subject to that priority. On a losing starting position, write $V$ for the loser's share minus the winner's.

| Published question | Result in this preprint | Lean theorem |
|---|---|---|
| [Remark 5.3, p. 417](https://library.slmath.org/books/Book71/files/GONC6-17.pdf#page=13) | For all positive integers $m$, $V([31,32m,32m+31])=62(m-1)+98$. | `Candy.remark53` |
| [Conjecture after Definition 4.4, p. 412](https://library.slmath.org/books/Book71/files/GONC6-17.pdf#page=8) | On $[63,64m,64m+63]$ for every $m$ at least 2, the prescribed sequence of opening moves costs the losing player at least two candies compared with an alternative. | `Candy.fractalCounterexamples` |

The first result proves the matching bound for a strategy already in the chapter. The second refutes universal optimality among all strategies. The internal comparison within the fractal family in Theorem 4.5 is a separate issue.

## One position that explains the counterexample

Start at **[63, 128, 191]**. The first player can take 127 from the largest pile, forcing the second player to take one. Taking 126 instead gives the second player two immediately. The two routes can then reach the same position, [7, 56, 63], with the same player to move.

| First move | Second player's running total at the common position | Second player's eventual total with optimal continuation from the opening |
|---|---:|---:|
| Take 127 | 9 | 21 |
| Take 126 | 7 | 19 |

The table shows two explicit routes and the computed optimal totals. The proof also rules out **every** better continuation after the prescribed opening that could erase the gap. It uses a lower bound for all balanced plays after that opening and a forced-reply witness for the alternative. Theorem 2 requires only these one-sided bounds. See the [move-by-move comparison on page 4](Candy-Nim.pdf#page=4) and [independent computation](audit.log).

## Formal scope

[Game.lean](Game.lean) models complete rounds starting from triples whose bitwise xor is zero. Bouton's theorem, which explains why a winning reply must restore this balance, is used outside Lean. Pile permutations are free. `Run false` permits any balancing reply and `Run true` requires each recorded reply to be forced. The connection to the text of Definition 4.4 is given in the paper.

- [Table.lean](Table.lean) checks a finite certificate by kernel reduction. Its 16,384 entries do not need to be trusted.
- [Bounds.lean](Bounds.lean) proves the lower bounds, including an extension to arbitrarily large piles when one pile is below 32.
- [Routes.lean](Routes.lean) verifies attaining plays. [Results.lean](Results.lean) combines the bounds and witnesses.
- [audit.py](audit.py) enumerates legal first moves and all balancing replies independently of the certificate generator. Its output supplements the formal proof.

## Reproduce

Use the pinned Lean 4.37.0 toolchain with `leanchecker`, Bash and Python 3.10 or later. Lean imports only Std and the local modules. The numerical checks use Python's standard library.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
python3 audit.py | diff -u audit.log -
```

The script compiles into a fresh temporary directory, invokes leanchecker for each module and checks the reported axioms. To regenerate the data in a clean checkout, run

```bash
python3 make.py
python3 witness.py > routes.txt
git diff --exit-code -- Table.lean Routes.lean routes.txt
```

The optional manuscript build uses `python3 paper.py` with ReportLab 4.1.0 and DejaVu Sans and Serif. Set `DEJAVU_DIR` to the TrueType font directory if necessary. The PDF metadata records the year only. Use GitHub's release record for the version timestamp.

## Provenance

The [2018 preprint](https://arxiv.org/abs/1805.07019) uses different numbering. This note uses the published chapter. A search of the chapter's citations, OpenAlex, DataCite and public web results found no prior answer to these specific questions. This is a preprint without a claim of priority or independent peer review.

OpenAI Codex assisted with the literature search, mathematical arguments, implementation, Lean formalization, verification and writing. The paper and accompanying original materials are available under [CC BY 4.0](LICENSE.md).
