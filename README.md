# Hardy–Littlewood Bounds for $\{0, 1, 3\}$ Affine Translates (Green's Open Problem 24) in Lean 4

Standalone Lean 4 (`v4.35.0-rc2`) formalization of the Hardy–Littlewood asymptotic upper and lower bounds ($1/12 \le \gamma \le 3/4$) on the maximum number of $\{0, 1, 3\}$ affine translates in an $n$-element set of integers, matching both `Green24.variants.upper_HL` and `Green24.variants.lower_HL` from `google-deepmind/formal-conjectures`.

## Proof Overview

- **Upper bound (`Green24.variants.upper_HL`):** Writing $x + 3(y - x) = (-2x) + 3y$, sort $X = (-2) \cdot A$ and $Y = 3 \cdot A$ in increasing order and partition $S = \{(i, k) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n \mid x_i + y_k \in A\}$ by the L-hook index $h(i, k) = \min(k, n - 1 - i) < t$ vs $\ge t$ with $t = \lfloor n/2 \rfloor$. On $h < t$, $(x_i + y_k, h(i, k))$ injects into $A \times \{0, \dots, t - 1\}$; on $h \ge t$, $(i, k - t)$ injects into $\{0, \dots, n - t - 1\}^2$. Hence $4 \cdot \mathrm{max013AffineTranslates}(n) \le 3 n^2 + 1$, giving $\gamma \le 3/4$.
- **Lower bound (`Green24.variants.lower_HL`):** Taking $A = \{0, 1, \dots, n - 1\}$ and injecting $(u, v) \mapsto (3u, 2u + v)$ from $\{0, \dots, \lfloor n/3 \rfloor - 1\}^{\mathrm{offDiag}}$ into $\{0, 1, 3\}$-translates yields $\mathrm{max013AffineTranslates}(n) \ge \lfloor n/3 \rfloor^2 - \lfloor n/3 \rfloor \ge n^2 / 12$ for all $n \ge 27$, giving $\gamma \ge 1/12$.

## References

- James Aaronson (2019), *Maximising the number of solutions to a linear equation in a set of integers*, Bull. London Math. Soc. 51(4), 577–594.
- G. H. Hardy and J. E. Littlewood (1928), *Notes on the theory of series (VIII): an inequality*, J. London Math. Soc.
- Ben Green (2024), *100 open problems*, Problem 24.
- Statement source: `google-deepmind/formal-conjectures`, `FormalConjectures/GreensOpenProblems/24.lean`.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
