# Counting dyadic tilings without a separating cut

**Preprint v1 · 22 December 2026 · Nicholas Beauchamp**  
[Read the three-page note](Counting-dyadic-tilings.pdf) · [Manuscript source](paper/main.tex) · [Lean source](Projection.lean) · [Exported statements](readback.txt)

For fixed dimension $d\ge 2$, let $A_{n,d}$ count tilings by order-$n$ dyadic boxes and put $N=2^n$. The argument gives

$$
A_{n,d}^{1/N}\le B_d<\binom{2d-1}{d-1},\qquad p_c(d)\ge 1/B_d>0.
$$

The count concerns **all** exact tilings. In a dimension where a tiling need not have a separating cut, choose the least remaining cell under a random ranking. Its free digits determine most of the shape information needed to identify the covering box. Assign weights to the remaining possibilities, sum over partitions, then average over rankings.

For independent reference words in the different coordinates let $C_d(t)=\binom{t+d-1}{d-1}$ and define $\log B_d=\sum_{t\ge 0}C_d(t)2^{-t-d}\log C_d(t)$. This yields $B_3<7.384$ and $B_4<24.504$. These bound the growth constant. In dimension three this gives $p_c(3) > 0.1354$. The method gives $B_2 < 2.443$ in the plane, where the growth constant is about $1.845$.

## Scope of the claim

* The finite limit of the roots answers the divergence part of [Janson, Randall and Spencer, Problem 1.3](https://randall.math.gatech.edu/r-rsady.pdf#page=3). The exact growth constants and full asymptotics are left open.
* Positivity addresses [Angel, Holroyd, Kozma, Wästlund and Winkler, question (ii)](https://arxiv.org/pdf/1107.2636#page=21). This result leaves question (iii), the convergence of the three-dimensional transition location, open.
* This is a proposed resolution, pending mathematical review. No priority claim is made.

## Files and reproduction

The [v1 release](https://github.com/OneMoreCupOfCoffee/dyadic-tilings/releases/tag/v1) includes the PDF, a one-file pdfLaTeX archive, a Lean supplement and SHA-256 checksums. Compile main.tex three times with pdfLaTeX. The TeX source is self-contained apart from standard packages. The supplement contains the proof and verification files, including its own manifest. Run the checks before editing any files.

## How to check it

The formalization uses a finite binary grid. Theorems `Projection.fixedVolume`, `Projection.scarce` and `Projection.disappears` give the integer-code bound $4^{(d-1)N}$, a finite mass bound under a per-witness hypothesis, and its vanishing under the corresponding strict inequality. Apply the mass bound to a product board where each fixed tiling has probability $p^N$. The half-open grid correspondence, volume, existence of the growth limit by stacking, and the sharper independent-word bound are written arguments. The proof export includes dependencies. Its declaration count is not the number of new theorems.

1. Python 3.11 or later, standard library. Run `python -B verify.py --portable` in this directory. It checks the file manifest, the hash of the Lean source against the build record, exhaustive small instances, the new numerical certificates and the names and axioms in the export. This mode does not type-check proofs.
2. To check the proof terms separately, set `TILING_NANODA` to an absolute path to a compatible `nanoda_bin` executable or put it on PATH. Run `python -B verify.py`. The final negative test deliberately breaks a proof in a temporary copy. Rejection of the altered proof is expected. This test replays the submitted dependency closure. It does not establish that the exported library exactly matches upstream Mathlib.
3. To rebuild the source with Lean 4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`, run `lake update`, `lake exe cache get`, then `lake env lean -DwarningAsError=true Projection.lean`. This route needs those dependencies locally or network access. The recorded local build used the pinned prebuilt library and Lean kernel replay. [Build record](kernel-Projection.txt).

The exact small-grid enumerator uses disjoint covers and includes three-dimensional tilings with no initial midpoint cut. The separate independent-word script checks the finite label counts, truncated geometric law, and upper bounds on all three infinite series with rational arithmetic. The mathematical details are in the note.

Nicholas Beauchamp directed the investigation. OpenAI Codex developed the arguments, wrote the draft and produced the code and proof. Anthropic Claude reviewed the counting arguments and reported numerical checks, including the independent-word refinement. No human mathematical verification or priority determination is claimed.
