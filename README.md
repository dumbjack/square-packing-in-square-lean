# Square Packing Upper Bounds in a Square ($n = 11$ and $n = 17$)

## 1. Overview

This repository provides a complete, self-contained Lean 4 formalization of two classical constructive upper bounds for packing unit squares into a larger square:

- **11 unit squares** fit inside an open square of side length $3.877084$ (originally due to Walter Trump, 1979).
- **17 unit squares** fit inside an open square of side length $4.6756$ (originally due to John Bidwell, 1998).

Both theorems are adapted verbatim from `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/SquarePacking.lean` at commit `4679f3b8fc7b14b9fd3bc0a775e8847774225aca`) and proved constructively in `Solution.lean` using exact rational Pythagorean rigid motions and separating-axis theorem (SAT) certificates, with zero `sorry`, zero `native_decide`, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 2. Target Statements & Upstream Alignment

Both target statements live in `namespace SquarePacking` and share the exact definitions `Square`, `UnitSquare`, and `Packing` from upstream `FormalConjectures/Wikipedia/SquarePacking.lean`. Because `FormalConjecturesForMathlib.Geometry.2d` defines `scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)`, both `Challenge.lean` and `Solution.lean` declare the identical `local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)` so the files compile standalone against Mathlib.

| Theorem | Formal Statement | Upstream File & Commit | Alignment Status |
|---|---|---|---|
| `SquarePacking.eleven_square_packing_in_square_bound` | `Nonempty (Packing 11 UnitSquare (Square 3.877084))` | `FormalConjectures/Wikipedia/SquarePacking.lean` @ `4679f3b8fc7b14b9fd3bc0a775e8847774225aca` | **EXACT** |
| `SquarePacking.seventeen_square_packing_in_square_bound` | `Nonempty (Packing 17 UnitSquare (Square 4.6756))` | `FormalConjectures/Wikipedia/SquarePacking.lean` @ `4679f3b8fc7b14b9fd3bc0a775e8847774225aca` | **EXACT** |

## 3. Multi-Theorem Cohesion Rationale

These two theorems are grouped into a single repository because they:
1. Originate from the exact same upstream file (`FormalConjectures/Wikipedia/SquarePacking.lean`) and namespace (`SquarePacking`).
2. Share the exact same problem definitions (`Square`, `UnitSquare`, `Packing`).
3. Use a single unified proof infrastructure (`RatSq`, `RatSq.emb`, `RatSq.inside_square`, `RatSq.disjoint_of_sep`) with exact rational Pythagorean rotations and separating-axis certificates.

## 4. Mathematical Background & Witness Sources

- **$n = 11$ (Walter Trump, 1979):** The optimal known packing achieves side length $s(11) = \frac{6u + 4}{1 + 2u - u^2} \approx 3.877083590023 < 3.877084$, where $u = \tan(\alpha/2)$ is a root of $5u^8 - 10u^7 - 2u^6 + 14u^5 + 12u^4 - 6u^3 + 2u^2 + 2u - 1$ in $(0.36, 0.37)$. Using a rational approximation $u = 2731751/7468508$, every rotation matrix entry $(c, s) = \left(\frac{1 - t^2}{1 + t^2}, \frac{2t}{1 + t^2}\right)$ is an exact rational Pythagorean pair satisfying $c^2 + s^2 = 1$, and all 11 squares fit within $[0, 3.877084]^2$ with exact non-negative separation margins on all $\binom{11}{2} = 55$ pairs.
- **$n = 17$ (John Bidwell, 1998):** The best known packing achieves side length $s(17) \approx 4.675530093605 < 4.6756$, using axis-aligned squares together with two tilted groups. The exact rational Pythagorean witness used here is adapted from [`jlevy/squares`](https://github.com/jlevy/squares) (`exp-235-n17-rational-upper/portable-witness.yaml`), verifying exact containment and separation on all $\binom{17}{2} = 136$ pairs.

Note: In both packings, `UnitSquare` and `Square S` are **open** sets. A nonzero linear functional $(a_x, a_y) \neq (0, 0)$ never attains its minimum or maximum on an open unit square, so weak rational inequalities $0 \le \mathrm{sepMin} \le \mathrm{sepMax} \le S$ and $q_1.\mathrm{sepMax}(a) \le q_2.\mathrm{sepMin}(a)$ strictly establish open-square containment and pairwise disjointness.

## 5. Proof Architecture

- `RatSq`: stores exact rational translation `(ox, oy : ℚ)` and exact rational Pythagorean rotation `(c, s : ℚ)` with `c^2 + s^2 = 1`.
- `RatSq.emb`: constructs the isometric equivalence `ℝ² ≃ᵢ ℝ²` and proves `left_inv`, `right_inv`, and `isometry_toFun` by algebraic identities using `c^2 + s^2 = 1`.
- `RatSq.dot_lt_sepMax` & `RatSq.sepMin_lt_dot`: strict linear functional bounds over the open unit square `(0, 1)²`.
- `RatSq.inside_square`: derives `q.emb '' UnitSquare ⊆ Square (S : ℝ)` from 4 rational boundary inequalities (`norm_num`).
- `RatSq.disjoint_of_sep`: derives `Disjoint (q₁.emb '' UnitSquare) (q₂.emb '' UnitSquare)` from a single nonzero rational separating axis (`norm_num`).
- `section Eleven`: 11 rational square witnesses, 11 containment proofs, 55 pairwise SAT lemmas, and `theorem eleven_square_packing_in_square_bound`.
- `section Seventeen`: 17 rational square witnesses, 17 containment proofs, 136 pairwise SAT lemmas, and `theorem seventeen_square_packing_in_square_bound`.

## 6. Verification & Axiom Profile

- **Lean toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **`lake build Challenge Solution`:** PASS (`Solution.lean` compiles cleanly in ~10s with 0 errors and 0 warnings).
- **`sorry` / `admit` / `native_decide` / custom axioms in `Solution.lean`:** 0.
- **`#print axioms`:**
  - `SquarePacking.eleven_square_packing_in_square_bound`: `[propext, Classical.choice, Quot.sound]`
  - `SquarePacking.seventeen_square_packing_in_square_bound`: `[propext, Classical.choice, Quot.sound]`
- **`Challenge.lean`:** retains the intentional `sorry` placeholders for Palomar comparator statement verification.

## 7. Repository Structure

- `Challenge.lean` — Target definitions and theorem statements with `sorry` placeholders.
- `Solution.lean` — Complete constructive Lean 4 proofs (zero `sorry`).
- `comparator.json` — Palomar comparator configuration (`challenge_module`, `solution_module`, `theorem_names`, `definition_names`, `permitted_axioms`, `enable_nanoda`).
- `formalization.yaml` — Structured metadata, classification, source citations, and alignment statuses.
- `lakefile.toml` / `lean-toolchain` / `lake-manifest.json` — Reproducible Lake build configuration.
- `.github/workflows/palomar-preflight.yml` — Automated Palomar Preflight verification workflow.

## 8. Building & Reproducing Locally

```bash
lake build Challenge Solution
```

To inspect axioms directly:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms SquarePacking.eleven_square_packing_in_square_bound
#print axioms SquarePacking.seventeen_square_packing_in_square_bound
EOF
```

## 9. Related Formalizations & References

- Upstream statement source: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/4679f3b8fc7b14b9fd3bc0a775e8847774225aca/FormalConjectures/Wikipedia/SquarePacking.lean)
- Erich Friedman (2009), *Packing unit squares in squares: a survey and new results*, Electronic Journal of Combinatorics, Dynamic Survey DS7.
- Wikipedia: [Square packing in a square](https://en.wikipedia.org/wiki/Square_packing#In_a_square)
- Witness data sources: [`jlevy/squares`](https://github.com/jlevy/squares) (`packing/cases/trump11/packing.py` and `exp-235-n17-rational-upper/portable-witness.yaml`).

## 10. License

Licensed under the Apache License, Version 2.0 (see `LICENSE`).

## 11. Author & AI Disclosure

- **Author / Maintainer:** 洪浩淼 (Hong Haomiao), GitHub: [`dumbjack`](https://github.com/dumbjack), Email: `281856524+dumbjack@users.noreply.github.com`
- **AI Disclosure:** Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction. All proofs are mechanically verified by the Lean 4 kernel (`propext`, `Classical.choice`, `Quot.sound` only). No independent human peer review of the mathematical proof is claimed.
