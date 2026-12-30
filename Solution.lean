/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Packing: Verified Upper Bounds for n = 11 and n = 17

Constructive Lean 4 proofs of:
- `SquarePacking.eleven_square_packing_in_square_bound` (Trump, 1979)
- `SquarePacking.seventeen_square_packing_in_square_bound` (Bidwell, 1998)

using exact rational rigid motions and separating-axis certificates (zero `sorry`,
zero `native_decide`, standard three axioms only).

Upstream: https://github.com/google-deepmind/formal-conjectures/blob/4679f3b8fc7b14b9fd3bc0a775e8847774225aca/FormalConjectures/Wikipedia/SquarePacking.lean
-/

@[expose] public section

open EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped NNReal

universe u

namespace SquarePacking

/--
A square of a particular side length as a subset of the Euclidean plane.
Not including border, so that squares that touch at the border are disjoint,
but a square internal to another shape is a subset of that shape.
-/
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

/--
The unit square as a subset of the Euclidean plane.
-/
def UnitSquare : Set ℝ² := Square 1

/--
A structure representing a packing of `n` isometric embeddings
of a set `s` inside a (presumably larger) set `S`.
-/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  /-- The isometric equivalences
  that represent the transformations of the base shape to their locations in the packing. -/
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  /-- The images of the embeddings are pairwise disjoint -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  /-- The images of the embeddings are all inside the larger set `S` -/
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

section RatPacking

/-- A unit square placed by an exact rational rigid motion:
origin `(ox, oy)` and orthonormal frame `(c, s), (-s, c)`. -/
structure RatSq where
  ox : ℚ
  oy : ℚ
  c : ℚ
  s : ℚ
  unit : c ^ 2 + s ^ 2 = 1

/-- Action of a rational rigid motion on `ℝ²`. -/
private noncomputable def RatSq.toFun (q : RatSq) (p : ℝ²) : ℝ² :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm fun i =>
    if i = 0 then (q.ox : ℝ) + (q.c : ℝ) * p 0 - (q.s : ℝ) * p 1
    else (q.oy : ℝ) + (q.s : ℝ) * p 0 + (q.c : ℝ) * p 1

/-- Inverse of a rational rigid motion on `ℝ²`. -/
private noncomputable def RatSq.invFun (q : RatSq) (p : ℝ²) : ℝ² :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm fun i =>
    if i = 0 then (q.c : ℝ) * (p 0 - (q.ox : ℝ)) + (q.s : ℝ) * (p 1 - (q.oy : ℝ))
    else -(q.s : ℝ) * (p 0 - (q.ox : ℝ)) + (q.c : ℝ) * (p 1 - (q.oy : ℝ))

private lemma RatSq.toFun_zero (q : RatSq) (p : ℝ²) :
    q.toFun p 0 = (q.ox : ℝ) + (q.c : ℝ) * p 0 - (q.s : ℝ) * p 1 := rfl

private lemma RatSq.toFun_one (q : RatSq) (p : ℝ²) :
    q.toFun p 1 = (q.oy : ℝ) + (q.s : ℝ) * p 0 + (q.c : ℝ) * p 1 := rfl

/-- Isometric equivalence `ℝ² ≃ᵢ ℝ²` induced by `q : RatSq`. -/
private noncomputable def RatSq.emb (q : RatSq) : ℝ² ≃ᵢ ℝ² where
  toFun := q.toFun
  invFun := q.invFun
  left_inv p := by
    have hu : (q.c : ℝ) ^ 2 + (q.s : ℝ) ^ 2 = 1 := by exact_mod_cast q.unit
    ext i
    fin_cases i
    · change (q.c : ℝ) * (((q.ox : ℝ) + (q.c : ℝ) * p 0 - (q.s : ℝ) * p 1) - (q.ox : ℝ)) +
             (q.s : ℝ) * (((q.oy : ℝ) + (q.s : ℝ) * p 0 + (q.c : ℝ) * p 1) - (q.oy : ℝ)) = p 0
      linear_combination p 0 * hu
    · change -(q.s : ℝ) * (((q.ox : ℝ) + (q.c : ℝ) * p 0 - (q.s : ℝ) * p 1) - (q.ox : ℝ)) +
             (q.c : ℝ) * (((q.oy : ℝ) + (q.s : ℝ) * p 0 + (q.c : ℝ) * p 1) - (q.oy : ℝ)) = p 1
      linear_combination p 1 * hu
  right_inv p := by
    have hu : (q.c : ℝ) ^ 2 + (q.s : ℝ) ^ 2 = 1 := by exact_mod_cast q.unit
    ext i
    fin_cases i
    · change (q.ox : ℝ) + (q.c : ℝ) * ((q.c : ℝ) * (p 0 - (q.ox : ℝ)) + (q.s : ℝ) * (p 1 - (q.oy : ℝ))) -
             (q.s : ℝ) * (-(q.s : ℝ) * (p 0 - (q.ox : ℝ)) + (q.c : ℝ) * (p 1 - (q.oy : ℝ))) = p 0
      linear_combination (p 0 - q.ox) * hu
    · change (q.oy : ℝ) + (q.s : ℝ) * ((q.c : ℝ) * (p 0 - (q.ox : ℝ)) + (q.s : ℝ) * (p 1 - (q.oy : ℝ))) +
             (q.c : ℝ) * (-(q.s : ℝ) * (p 0 - (q.ox : ℝ)) + (q.c : ℝ) * (p 1 - (q.oy : ℝ))) = p 1
      linear_combination (p 1 - q.oy) * hu
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p r => ?_
    have hu : (q.c : ℝ) ^ 2 + (q.s : ℝ) ^ 2 = 1 := by exact_mod_cast q.unit
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have h0 : q.toFun p 0 - q.toFun r 0 = (q.c : ℝ) * (p 0 - r 0) - (q.s : ℝ) * (p 1 - r 1) := by
      simp only [RatSq.toFun_zero]; ring
    have h1 : q.toFun p 1 - q.toFun r 1 = (q.s : ℝ) * (p 0 - r 0) + (q.c : ℝ) * (p 1 - r 1) := by
      simp only [RatSq.toFun_one]; ring
    rw [h0, h1]
    nlinarith [hu]

/-- Exact minimum of the linear functional `(ax, ay) · ·` on the closed square `q`. -/
private def RatSq.sepMin (q : RatSq) (ax ay : ℚ) : ℚ :=
  let α := ax * q.c + ay * q.s
  let β := -ax * q.s + ay * q.c
  (ax * q.ox + ay * q.oy) + min 0 α + min 0 β

/-- Exact maximum of the linear functional `(ax, ay) · ·` on the closed square `q`. -/
private def RatSq.sepMax (q : RatSq) (ax ay : ℚ) : ℚ :=
  let α := ax * q.c + ay * q.s
  let β := -ax * q.s + ay * q.c
  (ax * q.ox + ay * q.oy) + max 0 α + max 0 β

private lemma linear_lt_max_open (α β x y : ℝ) (h0 : α ≠ 0 ∨ β ≠ 0)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    α * x + β * y < max 0 α + max 0 β := by
  have h1 : α * x ≤ max 0 α := by
    by_cases ha : 0 ≤ α
    · rw [max_eq_right ha]; nlinarith
    · rw [max_eq_left (le_of_not_ge ha)]; nlinarith
  have h2 : β * y ≤ max 0 β := by
    by_cases hb : 0 ≤ β
    · rw [max_eq_right hb]; nlinarith
    · rw [max_eq_left (le_of_not_ge hb)]; nlinarith
  rcases h0 with ha | hb
  · have h1s : α * x < max 0 α := by
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · rw [max_eq_left hlt.le]; nlinarith
      · rw [max_eq_right hgt.le]; nlinarith
    linarith
  · have h2s : β * y < max 0 β := by
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · rw [max_eq_left hlt.le]; nlinarith
      · rw [max_eq_right hgt.le]; nlinarith
    linarith

private lemma min_lt_linear_open (α β x y : ℝ) (h0 : α ≠ 0 ∨ β ≠ 0)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    min 0 α + min 0 β < α * x + β * y := by
  have h := linear_lt_max_open (-α) (-β) x y
    (by rcases h0 with ha | hb
        · exact Or.inl (neg_ne_zero.mpr ha)
        · exact Or.inr (neg_ne_zero.mpr hb))
    hx0 hx1 hy0 hy1
  have h1 : max 0 (-α) = -min 0 α := by
    by_cases ha : 0 ≤ α
    · rw [max_eq_left (by linarith), min_eq_left ha]; ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  have h2 : max 0 (-β) = -min 0 β := by
    by_cases hb : 0 ≤ β
    · rw [max_eq_left (by linarith), min_eq_left hb]; ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  linarith

private lemma RatSq.dot_lt_sepMax (q : RatSq) (ax ay : ℚ) (hax : ax ≠ 0 ∨ ay ≠ 0)
    {p : ℝ²} (hp : p ∈ UnitSquare) :
    (ax : ℝ) * q.emb p 0 + (ay : ℝ) * q.emb p 1 < (q.sepMax ax ay : ℝ) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hp
  have hu : (q.c : ℝ) ^ 2 + (q.s : ℝ) ^ 2 = 1 := by exact_mod_cast q.unit
  have hαβ : ((ax : ℝ) * q.c + (ay : ℝ) * q.s ≠ 0) ∨ (-(ax : ℝ) * q.s + (ay : ℝ) * q.c ≠ 0) := by
    by_contra h
    push Not at h
    rcases hax with ha | hb
    · have ha' : (ax : ℝ) ≠ 0 := by exact_mod_cast ha
      have : (ax : ℝ) = 0 := by linear_combination (q.c : ℝ) * h.1 - (q.s : ℝ) * h.2 - (ax : ℝ) * hu
      exact ha' this
    · have hb' : (ay : ℝ) ≠ 0 := by exact_mod_cast hb
      have : (ay : ℝ) = 0 := by linear_combination (q.s : ℝ) * h.1 + (q.c : ℝ) * h.2 - (ay : ℝ) * hu
      exact hb' this
  have h := linear_lt_max_open ((ax : ℝ) * q.c + (ay : ℝ) * q.s)
    (-(ax : ℝ) * q.s + (ay : ℝ) * q.c) (p 0) (p 1) hαβ hx0 hx1 hy0 hy1
  change (ax : ℝ) * q.toFun p 0 + (ay : ℝ) * q.toFun p 1 < (q.sepMax ax ay : ℝ)
  simp only [RatSq.toFun_zero, RatSq.toFun_one, RatSq.sepMax]
  push_cast
  linarith

private lemma RatSq.sepMin_lt_dot (q : RatSq) (ax ay : ℚ) (hax : ax ≠ 0 ∨ ay ≠ 0)
    {p : ℝ²} (hp : p ∈ UnitSquare) :
    (q.sepMin ax ay : ℝ) < (ax : ℝ) * q.emb p 0 + (ay : ℝ) * q.emb p 1 := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hp
  have hu : (q.c : ℝ) ^ 2 + (q.s : ℝ) ^ 2 = 1 := by exact_mod_cast q.unit
  have hαβ : ((ax : ℝ) * q.c + (ay : ℝ) * q.s ≠ 0) ∨ (-(ax : ℝ) * q.s + (ay : ℝ) * q.c ≠ 0) := by
    by_contra h
    push Not at h
    rcases hax with ha | hb
    · have ha' : (ax : ℝ) ≠ 0 := by exact_mod_cast ha
      have : (ax : ℝ) = 0 := by linear_combination (q.c : ℝ) * h.1 - (q.s : ℝ) * h.2 - (ax : ℝ) * hu
      exact ha' this
    · have hb' : (ay : ℝ) ≠ 0 := by exact_mod_cast hb
      have : (ay : ℝ) = 0 := by linear_combination (q.s : ℝ) * h.1 + (q.c : ℝ) * h.2 - (ay : ℝ) * hu
      exact hb' this
  have h := min_lt_linear_open ((ax : ℝ) * q.c + (ay : ℝ) * q.s)
    (-(ax : ℝ) * q.s + (ay : ℝ) * q.c) (p 0) (p 1) hαβ hx0 hx1 hy0 hy1
  change (q.sepMin ax ay : ℝ) < (ax : ℝ) * q.toFun p 0 + (ay : ℝ) * q.toFun p 1
  simp only [RatSq.toFun_zero, RatSq.toFun_one, RatSq.sepMin]
  push_cast
  linarith

/-- If `q` lies in the closed square `[0, S]²`, its open image lies in `Square S`. -/
private lemma RatSq.inside_square (q : RatSq) (S : ℚ)
    (hx0 : 0 ≤ q.sepMin 1 0) (hx1 : q.sepMax 1 0 ≤ S)
    (hy0 : 0 ≤ q.sepMin 0 1) (hy1 : q.sepMax 0 1 ≤ S) :
    q.emb '' UnitSquare ⊆ Square (S : ℝ) := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h' := q.sepMin_lt_dot 1 0 (Or.inl one_ne_zero) hp
    have h0 : (0 : ℝ) ≤ (q.sepMin 1 0 : ℝ) := by exact_mod_cast hx0
    simp only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, add_zero] at h'
    linarith
  · have h' := q.dot_lt_sepMax 1 0 (Or.inl one_ne_zero) hp
    have h1 : (q.sepMax 1 0 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hx1
    simp only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, add_zero] at h'
    linarith
  · have h' := q.sepMin_lt_dot 0 1 (Or.inr one_ne_zero) hp
    have h0 : (0 : ℝ) ≤ (q.sepMin 0 1 : ℝ) := by exact_mod_cast hy0
    simp only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, zero_add] at h'
    linarith
  · have h' := q.dot_lt_sepMax 0 1 (Or.inr one_ne_zero) hp
    have h1 : (q.sepMax 0 1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hy1
    simp only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, zero_add] at h'
    linarith

/-- A separating axis certificate proves disjointness of two open unit squares. -/
private lemma RatSq.disjoint_of_sep (q₁ q₂ : RatSq) (ax ay : ℚ)
    (hax : ax ≠ 0 ∨ ay ≠ 0) (hsep : q₁.sepMax ax ay ≤ q₂.sepMin ax ay) :
    Disjoint (q₁.emb '' UnitSquare) (q₂.emb '' UnitSquare) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
  have h1 := q₁.dot_lt_sepMax ax ay hax hp₁
  have h2 := q₂.sepMin_lt_dot ax ay hax hp₂
  have hs : (q₁.sepMax ax ay : ℝ) ≤ (q₂.sepMin ax ay : ℝ) := by exact_mod_cast hsep
  rw [← heq] at h1
  linarith

private lemma RatSq.disjoint_of_sep_symm (q₁ q₂ : RatSq) (ax ay : ℚ)
    (hax : ax ≠ 0 ∨ ay ≠ 0) (hsep : q₁.sepMax ax ay ≤ q₂.sepMin ax ay) :
    Disjoint (q₂.emb '' UnitSquare) (q₁.emb '' UnitSquare) :=
  (RatSq.disjoint_of_sep q₁ q₂ ax ay hax hsep).symm

/-- Decidable check for containment of `q` in `[0, S]²`. -/
private def RatSq.checkInside (q : RatSq) (S : ℚ) : Bool :=
  decide (0 ≤ q.sepMin 1 0 ∧ q.sepMax 1 0 ≤ S ∧ 0 ≤ q.sepMin 0 1 ∧ q.sepMax 0 1 ≤ S)

/-- Decidable check for a separating axis between `q₁` and `q₂`. -/
private def RatSq.checkSep (q₁ q₂ : RatSq) (ax ay : ℚ) : Bool :=
  decide ((ax ≠ 0 ∨ ay ≠ 0) ∧ q₁.sepMax ax ay ≤ q₂.sepMin ax ay)

end RatPacking

section Eleven

private def sqEleven_0 : RatSq where
  ox := (0 : ℚ)
  oy := (0 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqEleven_1 : RatSq where
  ox := (256406715554225 / 89120356615079 : ℚ)
  oy := (0 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqEleven_2 : RatSq where
  ox := (8752099269777641929215369911 / 4305952359639029033476129977 : ℚ)
  oy := (256406715554225 / 89120356615079 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqEleven_3 : RatSq where
  ox := (0 : ℚ)
  oy := (256406715554225 / 89120356615079 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqEleven_4 : RatSq where
  ox := (1 : ℚ)
  oy := (256406715554225 / 89120356615079 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqEleven_5 : RatSq where
  ox := (0 : ℚ)
  oy := (167286358939146 / 89120356615079 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqEleven_6 : RatSq where
  ox := (432301764562926427120103176400147985169399 / 356430948829980035038221230399710878148775 : ℚ)
  oy := (266592529639427122369062972229864878418193 / 356430948829980035038221230399710878148775 : ℚ)
  c := (48316148220063 / 63241075272065 : ℚ)
  s := (40804208395016 / 63241075272065 : ℚ)
  unit := by norm_num

private def sqEleven_7 : RatSq where
  ox := (167286358939146 / 89120356615079 : ℚ)
  oy := (0 : ℚ)
  c := (48316148220063 / 63241075272065 : ℚ)
  s := (40804208395016 / 63241075272065 : ℚ)
  unit := by norm_num

private def sqEleven_8 : RatSq where
  ox := (677297760828193028544615327443771078387496 / 356430948829980035038221230399710878148775 : ℚ)
  oy := (528913844435062340983367393673886387367272 / 356430948829980035038221230399710878148775 : ℚ)
  c := (48316148220063 / 63241075272065 : ℚ)
  s := (40804208395016 / 63241075272065 : ℚ)
  unit := by norm_num

private def sqEleven_9 : RatSq where
  ox := (914046681290283723771222074666008977669947 / 356430948829980035038221230399710878148775 : ℚ)
  oy := (2943450012533398411865346001 / 3999433601566991213769364225 : ℚ)
  c := (48316148220063 / 63241075272065 : ℚ)
  s := (40804208395016 / 63241075272065 : ℚ)
  unit := by norm_num

private def sqEleven_10 : RatSq where
  ox := (17545551219956160818065562783 / 5636067180967486992406468135 : ℚ)
  oy := (4222187049074572324181572229 / 2580502014526233439190028040 : ℚ)
  c := (48316148220063 / 63241075272065 : ℚ)
  s := (40804208395016 / 63241075272065 : ℚ)
  unit := by norm_num

private def sqsEleven : Fin 11 → RatSq
  | ⟨0, _⟩ => sqEleven_0
  | ⟨1, _⟩ => sqEleven_1
  | ⟨2, _⟩ => sqEleven_2
  | ⟨3, _⟩ => sqEleven_3
  | ⟨4, _⟩ => sqEleven_4
  | ⟨5, _⟩ => sqEleven_5
  | ⟨6, _⟩ => sqEleven_6
  | ⟨7, _⟩ => sqEleven_7
  | ⟨8, _⟩ => sqEleven_8
  | ⟨9, _⟩ => sqEleven_9
  | ⟨10, _⟩ => sqEleven_10

private lemma insideEleven (i : Fin 11) :
    (sqsEleven i).emb '' UnitSquare ⊆ Square ((969271 / 250000 : ℚ) : ℝ) := by
  fin_cases i <;> refine RatSq.inside_square _ (969271 / 250000 : ℚ) ?_ ?_ ?_ ?_ <;> norm_num [sqsEleven, sqEleven_0, sqEleven_1, sqEleven_2, sqEleven_3, sqEleven_4, sqEleven_5, sqEleven_6, sqEleven_7, sqEleven_8, sqEleven_9, sqEleven_10, RatSq.sepMin, RatSq.sepMax]

private def sepAxisEleven (i j : Fin 11) : ℚ × ℚ :=
  match i.val, j.val with
  | 0, 1 => (1, 0)
  | 0, 2 => (0, 1)
  | 0, 3 => (0, 1)
  | 0, 4 => (0, 1)
  | 0, 5 => (0, 1)
  | 0, 6 => (48316148220063, 40804208395016)
  | 0, 7 => (1, 0)
  | 0, 8 => (764, 645)
  | 0, 9 => (764, 645)
  | 0, 10 => (764, 645)
  | 1, 2 => (0, 1)
  | 1, 3 => (-1, 0)
  | 1, 4 => (0, 1)
  | 1, 5 => (-1, 0)
  | 1, 6 => (-1, 0)
  | 1, 7 => (-1, 0)
  | 1, 8 => (-645, 764)
  | 1, 9 => (-40804208395016, 48316148220063)
  | 1, 10 => (0, 1)
  | 2, 3 => (-1, 0)
  | 2, 4 => (-1, 0)
  | 2, 5 => (-1, 0)
  | 2, 6 => (-764, -645)
  | 2, 7 => (0, -1)
  | 2, 8 => (-48316148220063, -40804208395016)
  | 2, 9 => (0, -1)
  | 2, 10 => (40804208395016, -48316148220063)
  | 3, 4 => (1, 0)
  | 3, 5 => (0, -1)
  | 3, 6 => (645, -764)
  | 3, 7 => (645, -764)
  | 3, 8 => (645, -764)
  | 3, 9 => (645, -764)
  | 3, 10 => (1, 0)
  | 4, 5 => (-1, 0)
  | 4, 6 => (0, -1)
  | 4, 7 => (0, -1)
  | 4, 8 => (40804208395016, -48316148220063)
  | 4, 9 => (645, -764)
  | 4, 10 => (645, -764)
  | 5, 6 => (40804208395016, -48316148220063)
  | 5, 7 => (645, -764)
  | 5, 8 => (1, 0)
  | 5, 9 => (1, 0)
  | 5, 10 => (1, 0)
  | 6, 7 => (40804208395016, -48316148220063)
  | 6, 8 => (48316148220063, 40804208395016)
  | 6, 9 => (764, 645)
  | 6, 10 => (764, 645)
  | 7, 8 => (-645, 764)
  | 7, 9 => (48316148220063, 40804208395016)
  | 7, 10 => (764, 645)
  | 8, 9 => (40804208395016, -48316148220063)
  | 8, 10 => (764, 645)
  | 9, 10 => (48316148220063, 40804208395016)
  | _, _ => (1, 0)

private lemma sepEleven_0_1 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_1, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_0_2 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_2, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_0_3 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_3, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_0_4 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_4, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_0_5 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_0_6 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 48316148220063 40804208395016 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_0_7 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_0_8 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 764 645 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_0_9 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 764 645 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_0_10 : Disjoint ((sqsEleven ⟨0, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 764 645 (by norm_num) (by norm_num [sqsEleven, sqEleven_0, sqEleven_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_1_2 : Disjoint ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsEleven, sqEleven_1, sqEleven_2, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_1_3 : Disjoint ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_1, sqEleven_3, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_1_4 : Disjoint ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsEleven, sqEleven_1, sqEleven_4, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_1_5 : Disjoint ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_1, sqEleven_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_1_6 : Disjoint ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_1, sqEleven_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_1_7 : Disjoint ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_1, sqEleven_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_1_8 : Disjoint ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-645) 764 (by norm_num) (by norm_num [sqsEleven, sqEleven_1, sqEleven_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_1_9 : Disjoint ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-40804208395016) 48316148220063 (by norm_num) (by norm_num [sqsEleven, sqEleven_1, sqEleven_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_1_10 : Disjoint ((sqsEleven ⟨1, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsEleven, sqEleven_1, sqEleven_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_2_3 : Disjoint ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_2, sqEleven_3, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_2_4 : Disjoint ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_2, sqEleven_4, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_2_5 : Disjoint ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_2, sqEleven_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_2_6 : Disjoint ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-764) (-645) (by norm_num) (by norm_num [sqsEleven, sqEleven_2, sqEleven_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_2_7 : Disjoint ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 (-1) (by norm_num) (by norm_num [sqsEleven, sqEleven_2, sqEleven_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_2_8 : Disjoint ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-48316148220063) (-40804208395016) (by norm_num) (by norm_num [sqsEleven, sqEleven_2, sqEleven_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_2_9 : Disjoint ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 (-1) (by norm_num) (by norm_num [sqsEleven, sqEleven_2, sqEleven_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_2_10 : Disjoint ((sqsEleven ⟨2, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 40804208395016 (-48316148220063) (by norm_num) (by norm_num [sqsEleven, sqEleven_2, sqEleven_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_3_4 : Disjoint ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_3, sqEleven_4, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_3_5 : Disjoint ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 (-1) (by norm_num) (by norm_num [sqsEleven, sqEleven_3, sqEleven_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_3_6 : Disjoint ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 645 (-764) (by norm_num) (by norm_num [sqsEleven, sqEleven_3, sqEleven_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_3_7 : Disjoint ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 645 (-764) (by norm_num) (by norm_num [sqsEleven, sqEleven_3, sqEleven_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_3_8 : Disjoint ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 645 (-764) (by norm_num) (by norm_num [sqsEleven, sqEleven_3, sqEleven_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_3_9 : Disjoint ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 645 (-764) (by norm_num) (by norm_num [sqsEleven, sqEleven_3, sqEleven_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_3_10 : Disjoint ((sqsEleven ⟨3, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_3, sqEleven_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_4_5 : Disjoint ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_4, sqEleven_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_4_6 : Disjoint ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 (-1) (by norm_num) (by norm_num [sqsEleven, sqEleven_4, sqEleven_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_4_7 : Disjoint ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 (-1) (by norm_num) (by norm_num [sqsEleven, sqEleven_4, sqEleven_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_4_8 : Disjoint ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 40804208395016 (-48316148220063) (by norm_num) (by norm_num [sqsEleven, sqEleven_4, sqEleven_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_4_9 : Disjoint ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 645 (-764) (by norm_num) (by norm_num [sqsEleven, sqEleven_4, sqEleven_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_4_10 : Disjoint ((sqsEleven ⟨4, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 645 (-764) (by norm_num) (by norm_num [sqsEleven, sqEleven_4, sqEleven_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_5_6 : Disjoint ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 40804208395016 (-48316148220063) (by norm_num) (by norm_num [sqsEleven, sqEleven_5, sqEleven_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_5_7 : Disjoint ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 645 (-764) (by norm_num) (by norm_num [sqsEleven, sqEleven_5, sqEleven_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_5_8 : Disjoint ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_5, sqEleven_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_5_9 : Disjoint ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_5, sqEleven_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_5_10 : Disjoint ((sqsEleven ⟨5, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsEleven, sqEleven_5, sqEleven_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_6_7 : Disjoint ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 40804208395016 (-48316148220063) (by norm_num) (by norm_num [sqsEleven, sqEleven_6, sqEleven_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_6_8 : Disjoint ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 48316148220063 40804208395016 (by norm_num) (by norm_num [sqsEleven, sqEleven_6, sqEleven_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_6_9 : Disjoint ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 764 645 (by norm_num) (by norm_num [sqsEleven, sqEleven_6, sqEleven_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_6_10 : Disjoint ((sqsEleven ⟨6, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 764 645 (by norm_num) (by norm_num [sqsEleven, sqEleven_6, sqEleven_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_7_8 : Disjoint ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-645) 764 (by norm_num) (by norm_num [sqsEleven, sqEleven_7, sqEleven_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_7_9 : Disjoint ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 48316148220063 40804208395016 (by norm_num) (by norm_num [sqsEleven, sqEleven_7, sqEleven_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_7_10 : Disjoint ((sqsEleven ⟨7, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 764 645 (by norm_num) (by norm_num [sqsEleven, sqEleven_7, sqEleven_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_8_9 : Disjoint ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 40804208395016 (-48316148220063) (by norm_num) (by norm_num [sqsEleven, sqEleven_8, sqEleven_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_8_10 : Disjoint ((sqsEleven ⟨8, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 764 645 (by norm_num) (by norm_num [sqsEleven, sqEleven_8, sqEleven_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepEleven_9_10 : Disjoint ((sqsEleven ⟨9, by omega⟩).emb '' UnitSquare) ((sqsEleven ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 48316148220063 40804208395016 (by norm_num) (by norm_num [sqsEleven, sqEleven_9, sqEleven_10, RatSq.sepMin, RatSq.sepMax])

private lemma disjointEleven :
    Pairwise fun i j : Fin 11 => Disjoint ((sqsEleven i).emb '' UnitSquare) ((sqsEleven j).emb '' UnitSquare) := by
  have aux : ∀ i j : Fin 11, i.val < j.val → Disjoint ((sqsEleven i).emb '' UnitSquare) ((sqsEleven j).emb '' UnitSquare) := by
    intro i j hij
    have hiLt := i.isLt
    have hjLt := j.isLt
    match hi : i.val with
    | 0 =>
      match hj : j.val with
      | 0 => omega
      | 1 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨1, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_1
      | 2 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨2, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_2
      | 3 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨3, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_3
      | 4 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨4, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_4
      | 5 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_5
      | 6 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_6
      | 7 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_7
      | 8 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_8
      | 9 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_9
      | 10 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_0_10
      | _ + 11 => omega
    | 1 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨2, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_1_2
      | 3 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨3, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_1_3
      | 4 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨4, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_1_4
      | 5 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_1_5
      | 6 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_1_6
      | 7 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_1_7
      | 8 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_1_8
      | 9 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_1_9
      | 10 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_1_10
      | _ + 11 => omega
    | 2 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨3, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_2_3
      | 4 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨4, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_2_4
      | 5 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_2_5
      | 6 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_2_6
      | 7 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_2_7
      | 8 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_2_8
      | 9 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_2_9
      | 10 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_2_10
      | _ + 11 => omega
    | 3 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨4, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_3_4
      | 5 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_3_5
      | 6 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_3_6
      | 7 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_3_7
      | 8 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_3_8
      | 9 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_3_9
      | 10 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_3_10
      | _ + 11 => omega
    | 4 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_4_5
      | 6 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_4_6
      | 7 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_4_7
      | 8 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_4_8
      | 9 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_4_9
      | 10 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_4_10
      | _ + 11 => omega
    | 5 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_5_6
      | 7 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_5_7
      | 8 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_5_8
      | 9 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_5_9
      | 10 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_5_10
      | _ + 11 => omega
    | 6 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_6_7
      | 8 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_6_8
      | 9 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_6_9
      | 10 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_6_10
      | _ + 11 => omega
    | 7 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_7_8
      | 9 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_7_9
      | 10 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_7_10
      | _ + 11 => omega
    | 8 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_8_9
      | 10 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_8_10
      | _ + 11 => omega
    | 9 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 =>
        have hi' : i = ⟨9, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepEleven_9_10
      | _ + 11 => omega
    | 10 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 => omega
      | _ + 11 => omega
    | _ + 11 => omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm


/--
Eleven unit squares can be packed into a square of side length < 3.877084.
-/
theorem eleven_square_packing_in_square_bound :
    Nonempty (Packing 11 UnitSquare (Square 3.877084)) := by
  refine ⟨⟨fun i => (sqsEleven i).emb, disjointEleven, fun i => ?_⟩⟩
  have h := insideEleven i
  convert h using 2; norm_num

end Eleven

section Seventeen

private def sqSeventeen_0 : RatSq where
  ox := (323264740583067756265381186720884493986257 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (323264740583067756265381186720884493986257 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqSeventeen_1 : RatSq where
  ox := (229720630850284437176735259416932243734618813279115506013743 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (323264740583067756265381186720884493986257 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqSeventeen_2 : RatSq where
  ox := (1000000000000000015516707547987252300738296962602455711340337 / 1000000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (323264740583067756265381186720884493986257 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqSeventeen_3 : RatSq where
  ox := (2675530093604550984483292452012747699261703037397544288659663 / 1000000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (323264740583067756265381186720884493986257 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqSeventeen_4 : RatSq where
  ox := (323264740583067756265381186720884493986257 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (1000000000000000015516707547987252300738296962602455711340337 / 1000000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqSeventeen_5 : RatSq where
  ox := (229720630850284437176735259416932243734618813279115506013743 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (1000000000000000015516707547987252300738296962602455711340337 / 1000000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqSeventeen_6 : RatSq where
  ox := (323264740583067756265381186720884493986257 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (229720630850284437176735259416932243734618813279115506013743 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqSeventeen_7 : RatSq where
  ox := (229720630850284437176735259416932243734618813279115506013743 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (229720630850284437176735259416932243734618813279115506013743 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqSeventeen_8 : RatSq where
  ox := (181021946657161693786669440756770691536988549040158019724746082140415002704753573709766339119715510985803532503157694362281660129490869370519458960587913093825749993789356879180773 / 282768945171548292977940340413119479689900982125394851230013027101891140716181400222132522831867075921253607499921936910250000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (1131075780686193187731859666772093535011891476201153972272008610194846645260533077585643354894874215674843134082804204044671775565658155997599847285182147259713617984289351467540771 / 565537890343096585955880680826238959379801964250789702460026054203782281432362800444265045663734151842507214999843873820500000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  s := (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  unit := by norm_num

private def sqSeventeen_9 : RatSq where
  ox := (387963949932697668942756100152877758079018571822428493537089991485827274719961884185847012715279276527940649181015385744078178066151446995422112935898682840718210593211603790689881 / 282768945171548292977940340413119479689900982125394851230013027101891140716181400222132522831867075921253607499921936910250000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (3035627868305861673323836202946082603351277859806239520273956703430857061535183925497520901011315207815288661635174058852781158572639320562586609740738893912143551821171894058250939 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641000000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  s := (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  unit := by norm_num

private def sqSeventeen_10 : RatSq where
  ox := (1688369485814131834264086484160004130614816172900493324591728063354662098767303518829116598851004210767262401651752054757224910186823434105165810687206474246062771052268733274713383 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641000000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (1593384587810461439717858536445892898972479292272035051718506395867130565468979512707008836799181203592950501117609444888601939010144177173006375492743081931959645255247379288280327 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641000000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  s := (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  unit := by norm_num

private def sqSeventeen_11 : RatSq where
  ox := (1258068749458137867444216560872216198391468132014787609920551284830265250317482424486038820377670256665941183391888950116151287184451439939587769029179112882664464217763860616501087 / 565537890343096585955880680826238959379801964250789702460026054203782281432362800444265045663734151842507214999843873820500000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (2366860894743936737577975405847788432299974199675966627448444747832513650289925371271881375542829220454624393007770175599931138886904321014792402133026353856372276093410570723702083 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641000000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  s := (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  unit := by norm_num

private def sqSeventeen_12 : RatSq where
  ox := (1261862346335312218438978244360354372321784143458885550680115405305056567901728963895450539733664838559030571949863314251058412269282975267982076275373269147190994150402425433254297 / 565537890343096585955880680826238959379801964250789702460026054203782281432362800444265045663734151842507214999843873820500000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (817181204498078075275948614916805816150472206260941672578545683976876484272935818445695902865716665200087429968514475961091898596633273624976246886249906119648285234413580574408761 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641000000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  s := (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  unit := by norm_num

private def sqSeventeen_13 : RatSq where
  ox := (1675746352886384168751151563152568505405844189023426498304803223995881111932145584847611886924792369643304805305578697014651448142604130517787384225994808640975915349246919256272513 / 565537890343096585955880680826238959379801964250789702460026054203782281432362800444265045663734151842507214999843873820500000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (795328755715776686568032742159350674738983556832436624154242583509020127643526794385965047043641720832844911719040063362264753018978141096181581028312252756182300543503385848789079 / 565537890343096585955880680826238959379801964250789702460026054203782281432362800444265045663734151842507214999843873820500000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  s := (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 / 1131075780686193171911761361652477918759603928501579404920052108407564562864725600888530091327468303685014429999687747641 : ℚ)
  unit := by norm_num

private def sqSeventeen_14 : RatSq where
  ox := (1847324826510285121463063700863827417181060360950861913041299 / 1000000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (229720630850284437176735259416932243734618813279115506013743 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqSeventeen_15 : RatSq where
  ox := (2824311821213534167165172244532923029273681877214829379283867479858194173524140937558429454643670423182923902006389612751638313068202170222666053268214343813787583876131392883745353 / 1109527025300737906529600786455819253476941843462039082940438544947531536319670466239411011589399996753727645320817500481000000000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (725517053872276601261449180983222805258797195970799500486243467592059255355058771121646727654123249550826928551415533056035125115913010354269706097992291842570934466370807453055403 / 221905405060147581305920157291163850695388368692407816588087708989506307263934093247882202317879999350745529064163500096200000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (890472974699262093470399213544180746523058156537960917059561455052468463680329533760588988410600003246272354679182499519 / 1109527025300737906529600786455819253476941843462039082940438544947531536319670466239411011589399996753727645320817500481 : ℚ)
  s := (-661897349445479820859617066565831268349344007999370771266882000000000000000000000000000000000000000000000000000000000000 / 1109527025300737906529600786455819253476941843462039082940438544947531536319670466239411011589399996753727645320817500481 : ℚ)
  unit := by norm_num

private def sqSeventeen_16 : RatSq where
  ox := (229720630850284437176735259416932243734618813279115506013743 / 62500000000000000000000000000000000000000000000000000000000 : ℚ)
  oy := (2113460132512564072555965433385982604872262705993387300127019 / 1000000000000000000000000000000000000000000000000000000000000 : ℚ)
  c := (1 : ℚ)
  s := (0 : ℚ)
  unit := by norm_num

private def sqsSeventeen : Fin 17 → RatSq
  | ⟨0, _⟩ => sqSeventeen_0
  | ⟨1, _⟩ => sqSeventeen_1
  | ⟨2, _⟩ => sqSeventeen_2
  | ⟨3, _⟩ => sqSeventeen_3
  | ⟨4, _⟩ => sqSeventeen_4
  | ⟨5, _⟩ => sqSeventeen_5
  | ⟨6, _⟩ => sqSeventeen_6
  | ⟨7, _⟩ => sqSeventeen_7
  | ⟨8, _⟩ => sqSeventeen_8
  | ⟨9, _⟩ => sqSeventeen_9
  | ⟨10, _⟩ => sqSeventeen_10
  | ⟨11, _⟩ => sqSeventeen_11
  | ⟨12, _⟩ => sqSeventeen_12
  | ⟨13, _⟩ => sqSeventeen_13
  | ⟨14, _⟩ => sqSeventeen_14
  | ⟨15, _⟩ => sqSeventeen_15
  | ⟨16, _⟩ => sqSeventeen_16
  | ⟨n + 17, h⟩ => absurd h (by omega)

private lemma insideSeventeen (i : Fin 17) :
    (sqsSeventeen i).emb '' UnitSquare ⊆ Square ((11689 / 2500 : ℚ) : ℝ) := by
  fin_cases i <;> refine RatSq.inside_square _ (11689 / 2500 : ℚ) ?_ ?_ ?_ ?_ <;> norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_1, sqSeventeen_2, sqSeventeen_3, sqSeventeen_4, sqSeventeen_5, sqSeventeen_6, sqSeventeen_7, sqSeventeen_8, sqSeventeen_9, sqSeventeen_10, sqSeventeen_11, sqSeventeen_12, sqSeventeen_13, sqSeventeen_14, sqSeventeen_15, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax]

private def sepAxisSeventeen (i j : Fin 17) : ℚ × ℚ :=
  match i.val, j.val with
  | 0, 1 => (1, 0)
  | 0, 2 => (1, 0)
  | 0, 3 => (1, 0)
  | 0, 4 => (0, 1)
  | 0, 5 => (1, 0)
  | 0, 6 => (0, 1)
  | 0, 7 => (1, 0)
  | 0, 8 => (0, 1)
  | 0, 9 => (0, 1)
  | 0, 10 => (6, 5)
  | 0, 11 => (6, 5)
  | 0, 12 => (6, 5)
  | 0, 13 => (6, 5)
  | 0, 14 => (0, 1)
  | 0, 15 => (597, 803)
  | 0, 16 => (1, 0)
  | 1, 2 => (-1, 0)
  | 1, 3 => (-1, 0)
  | 1, 4 => (-1, 0)
  | 1, 5 => (0, 1)
  | 1, 6 => (-1, 0)
  | 1, 7 => (0, 1)
  | 1, 8 => (-5, 6)
  | 1, 9 => (-5, 6)
  | 1, 10 => (-5, 6)
  | 1, 11 => (-5, 6)
  | 1, 12 => (-5, 6)
  | 1, 13 => (-5, 6)
  | 1, 14 => (0, 1)
  | 1, 15 => (0, 1)
  | 1, 16 => (0, 1)
  | 2, 3 => (1, 0)
  | 2, 4 => (-1, 0)
  | 2, 5 => (1, 0)
  | 2, 6 => (0, 1)
  | 2, 7 => (0, 1)
  | 2, 8 => (0, 1)
  | 2, 9 => (0, 1)
  | 2, 10 => (0, 1)
  | 2, 11 => (0, 1)
  | 2, 12 => (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359, 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000)
  | 2, 13 => (6, 5)
  | 2, 14 => (0, 1)
  | 2, 15 => (597, 803)
  | 2, 16 => (1, 0)
  | 3, 4 => (-1, 0)
  | 3, 5 => (1, 0)
  | 3, 6 => (0, 1)
  | 3, 7 => (0, 1)
  | 3, 8 => (-5, 6)
  | 3, 9 => (-5, 6)
  | 3, 10 => (-5, 6)
  | 3, 11 => (-5, 6)
  | 3, 12 => (-5, 6)
  | 3, 13 => (0, 1)
  | 3, 14 => (0, 1)
  | 3, 15 => (0, 1)
  | 3, 16 => (0, 1)
  | 4, 5 => (1, 0)
  | 4, 6 => (0, 1)
  | 4, 7 => (1, 0)
  | 4, 8 => (0, 1)
  | 4, 9 => (6, 5)
  | 4, 10 => (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359, 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000)
  | 4, 11 => (6, 5)
  | 4, 12 => (1, 0)
  | 4, 13 => (1, 0)
  | 4, 14 => (0, 1)
  | 4, 15 => (597, 803)
  | 4, 16 => (1, 0)
  | 5, 6 => (-1, 0)
  | 5, 7 => (0, 1)
  | 5, 8 => (-1, 0)
  | 5, 9 => (-5, 6)
  | 5, 10 => (-1, 0)
  | 5, 11 => (-5, 6)
  | 5, 12 => (-1, 0)
  | 5, 13 => (-724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000, 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359)
  | 5, 14 => (0, 1)
  | 5, 15 => (0, 1)
  | 5, 16 => (0, 1)
  | 6, 7 => (1, 0)
  | 6, 8 => (0, -1)
  | 6, 9 => (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000, -868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359)
  | 6, 10 => (5, -6)
  | 6, 11 => (5, -6)
  | 6, 12 => (5, -6)
  | 6, 13 => (5, -6)
  | 6, 14 => (1, 0)
  | 6, 15 => (1, 0)
  | 6, 16 => (1, 0)
  | 7, 8 => (-6, -5)
  | 7, 9 => (-1, 0)
  | 7, 10 => (-6, -5)
  | 7, 11 => (-6, -5)
  | 7, 12 => (-6, -5)
  | 7, 13 => (-6, -5)
  | 7, 14 => (-1, 0)
  | 7, 15 => (-661897349445479820859617066565831268349344007999370771266882000000000000000000000000000000000000000000000000000000000000, -890472974699262093470399213544180746523058156537960917059561455052468463680329533760588988410600003246272354679182499519)
  | 7, 16 => (0, -1)
  | 8, 9 => (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359, 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000)
  | 8, 10 => (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000, -868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359)
  | 8, 11 => (6, 5)
  | 8, 12 => (5, -6)
  | 8, 13 => (5, -6)
  | 8, 14 => (6, 5)
  | 8, 15 => (6, 5)
  | 8, 16 => (1, 0)
  | 9, 10 => (5, -6)
  | 9, 11 => (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000, -868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359)
  | 9, 12 => (5, -6)
  | 9, 13 => (5, -6)
  | 9, 14 => (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359, 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000)
  | 9, 15 => (803, -597)
  | 9, 16 => (1, 0)
  | 10, 11 => (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359, 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000)
  | 10, 12 => (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000, -868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359)
  | 10, 13 => (6, 5)
  | 10, 14 => (0, 1)
  | 10, 15 => (6, 5)
  | 10, 16 => (1, 0)
  | 11, 12 => (5, -6)
  | 11, 13 => (724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000, -868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359)
  | 11, 14 => (0, 1)
  | 11, 15 => (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359, 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000)
  | 11, 16 => (1, 0)
  | 12, 13 => (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359, 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000)
  | 12, 14 => (0, 1)
  | 12, 15 => (597, 803)
  | 12, 16 => (6, 5)
  | 13, 14 => (0, 1)
  | 13, 15 => (597, 803)
  | 13, 16 => (868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359, 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000)
  | 14, 15 => (890472974699262093470399213544180746523058156537960917059561455052468463680329533760588988410600003246272354679182499519, -661897349445479820859617066565831268349344007999370771266882000000000000000000000000000000000000000000000000000000000000)
  | 14, 16 => (1, 0)
  | 15, 16 => (890472974699262093470399213544180746523058156537960917059561455052468463680329533760588988410600003246272354679182499519, -661897349445479820859617066565831268349344007999370771266882000000000000000000000000000000000000000000000000000000000000)
  | _, _ => (1, 0)

private lemma sepSeventeen_0_1 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_1, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_2 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_2, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_3 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_3, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_4 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_4, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_5 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_6 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_7 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_8 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_9 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_10 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_11 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_12 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_13 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_14 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_15 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 597 803 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_0_16 : Disjoint ((sqsSeventeen ⟨0, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_0, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_2 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_2, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_3 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_3, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_4 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_4, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_5 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_6 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_7 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_8 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_9 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_10 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_11 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_12 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_13 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_14 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_15 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_1_16 : Disjoint ((sqsSeventeen ⟨1, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_1, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_3 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_3, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_4 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_4, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_5 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_6 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_7 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_8 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_9 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_10 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_11 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_12 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_13 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_14 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_15 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 597 803 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_2_16 : Disjoint ((sqsSeventeen ⟨2, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_2, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_4 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_4, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_5 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_6 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_7 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_8 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_9 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_10 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_11 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_12 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_13 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_14 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_15 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_3_16 : Disjoint ((sqsSeventeen ⟨3, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_3, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_5 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_5, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_6 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_7 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_8 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_9 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_10 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_11 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_12 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_13 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_14 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_15 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 597 803 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_4_16 : Disjoint ((sqsSeventeen ⟨4, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_4, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_6 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_6, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_7 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_8 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_9 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_10 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_11 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-5) 6 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_12 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_13 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000) 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_14 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_15 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_5_16 : Disjoint ((sqsSeventeen ⟨5, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_5, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_7 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_7, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_8 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 (-1) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_9 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (-868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_10 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_11 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_12 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_13 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_14 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_15 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_6_16 : Disjoint ((sqsSeventeen ⟨6, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_6, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_7_8 : Disjoint ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-6) (-5) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_7, sqSeventeen_8, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_7_9 : Disjoint ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_7, sqSeventeen_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_7_10 : Disjoint ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-6) (-5) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_7, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_7_11 : Disjoint ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-6) (-5) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_7, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_7_12 : Disjoint ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-6) (-5) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_7, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_7_13 : Disjoint ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-6) (-5) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_7, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_7_14 : Disjoint ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-1) 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_7, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_7_15 : Disjoint ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ (-661897349445479820859617066565831268349344007999370771266882000000000000000000000000000000000000000000000000000000000000) (-890472974699262093470399213544180746523058156537960917059561455052468463680329533760588988410600003246272354679182499519) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_7, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_7_16 : Disjoint ((sqsSeventeen ⟨7, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 (-1) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_7, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_8_9 : Disjoint ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_8, sqSeventeen_9, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_8_10 : Disjoint ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (-868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_8, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_8_11 : Disjoint ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_8, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_8_12 : Disjoint ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_8, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_8_13 : Disjoint ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_8, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_8_14 : Disjoint ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_8, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_8_15 : Disjoint ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_8, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_8_16 : Disjoint ((sqsSeventeen ⟨8, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_8, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_9_10 : Disjoint ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_9, sqSeventeen_10, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_9_11 : Disjoint ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (-868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_9, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_9_12 : Disjoint ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_9, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_9_13 : Disjoint ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_9, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_9_14 : Disjoint ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_9, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_9_15 : Disjoint ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 803 (-597) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_9, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_9_16 : Disjoint ((sqsSeventeen ⟨9, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_9, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_10_11 : Disjoint ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_10, sqSeventeen_11, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_10_12 : Disjoint ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (-868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_10, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_10_13 : Disjoint ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_10, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_10_14 : Disjoint ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_10, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_10_15 : Disjoint ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_10, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_10_16 : Disjoint ((sqsSeventeen ⟨10, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_10, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_11_12 : Disjoint ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 5 (-6) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_11, sqSeventeen_12, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_11_13 : Disjoint ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (-868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_11, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_11_14 : Disjoint ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_11, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_11_15 : Disjoint ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_11, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_11_16 : Disjoint ((sqsSeventeen ⟨11, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_11, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_12_13 : Disjoint ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_12, sqSeventeen_13, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_12_14 : Disjoint ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_12, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_12_15 : Disjoint ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 597 803 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_12, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_12_16 : Disjoint ((sqsSeventeen ⟨12, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 6 5 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_12, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_13_14 : Disjoint ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 0 1 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_13, sqSeventeen_14, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_13_15 : Disjoint ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 597 803 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_13, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_13_16 : Disjoint ((sqsSeventeen ⟨13, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 868924219313806828088238638347522081240396071498420595079947891592435437135274399111469908672531696314985570000312252359 724087786628646766907243957479888328436586486073483041276758000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_13, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_14_15 : Disjoint ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 890472974699262093470399213544180746523058156537960917059561455052468463680329533760588988410600003246272354679182499519 (-661897349445479820859617066565831268349344007999370771266882000000000000000000000000000000000000000000000000000000000000) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_14, sqSeventeen_15, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_14_16 : Disjoint ((sqsSeventeen ⟨14, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 1 0 (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_14, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])
private lemma sepSeventeen_15_16 : Disjoint ((sqsSeventeen ⟨15, by omega⟩).emb '' UnitSquare) ((sqsSeventeen ⟨16, by omega⟩).emb '' UnitSquare) :=
  RatSq.disjoint_of_sep _ _ 890472974699262093470399213544180746523058156537960917059561455052468463680329533760588988410600003246272354679182499519 (-661897349445479820859617066565831268349344007999370771266882000000000000000000000000000000000000000000000000000000000000) (by norm_num) (by norm_num [sqsSeventeen, sqSeventeen_15, sqSeventeen_16, RatSq.sepMin, RatSq.sepMax])

private lemma disjointSeventeen :
    Pairwise fun i j : Fin 17 => Disjoint ((sqsSeventeen i).emb '' UnitSquare) ((sqsSeventeen j).emb '' UnitSquare) := by
  have aux : ∀ i j : Fin 17, i.val < j.val → Disjoint ((sqsSeventeen i).emb '' UnitSquare) ((sqsSeventeen j).emb '' UnitSquare) := by
    intro i j hij
    have hiLt := i.isLt
    have hjLt := j.isLt
    match hi : i.val with
    | 0 =>
      match hj : j.val with
      | 0 => omega
      | 1 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨1, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_1
      | 2 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨2, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_2
      | 3 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨3, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_3
      | 4 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨4, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_4
      | 5 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_5
      | 6 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_6
      | 7 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_7
      | 8 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_8
      | 9 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_9
      | 10 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_10
      | 11 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_11
      | 12 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_12
      | 13 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_13
      | 14 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_14
      | 15 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_15
      | 16 =>
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_0_16
      | _ + 17 => omega
    | 1 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨2, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_2
      | 3 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨3, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_3
      | 4 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨4, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_4
      | 5 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_5
      | 6 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_6
      | 7 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_7
      | 8 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_8
      | 9 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_9
      | 10 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_10
      | 11 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_11
      | 12 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_12
      | 13 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_13
      | 14 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_14
      | 15 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_15
      | 16 =>
        have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_1_16
      | _ + 17 => omega
    | 2 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨3, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_3
      | 4 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨4, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_4
      | 5 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_5
      | 6 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_6
      | 7 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_7
      | 8 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_8
      | 9 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_9
      | 10 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_10
      | 11 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_11
      | 12 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_12
      | 13 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_13
      | 14 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_14
      | 15 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_15
      | 16 =>
        have hi' : i = ⟨2, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_2_16
      | _ + 17 => omega
    | 3 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨4, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_4
      | 5 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_5
      | 6 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_6
      | 7 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_7
      | 8 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_8
      | 9 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_9
      | 10 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_10
      | 11 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_11
      | 12 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_12
      | 13 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_13
      | 14 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_14
      | 15 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_15
      | 16 =>
        have hi' : i = ⟨3, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_3_16
      | _ + 17 => omega
    | 4 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨5, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_5
      | 6 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_6
      | 7 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_7
      | 8 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_8
      | 9 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_9
      | 10 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_10
      | 11 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_11
      | 12 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_12
      | 13 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_13
      | 14 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_14
      | 15 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_15
      | 16 =>
        have hi' : i = ⟨4, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_4_16
      | _ + 17 => omega
    | 5 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨6, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_6
      | 7 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_7
      | 8 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_8
      | 9 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_9
      | 10 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_10
      | 11 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_11
      | 12 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_12
      | 13 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_13
      | 14 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_14
      | 15 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_15
      | 16 =>
        have hi' : i = ⟨5, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_5_16
      | _ + 17 => omega
    | 6 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨7, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_7
      | 8 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_8
      | 9 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_9
      | 10 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_10
      | 11 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_11
      | 12 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_12
      | 13 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_13
      | 14 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_14
      | 15 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_15
      | 16 =>
        have hi' : i = ⟨6, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_6_16
      | _ + 17 => omega
    | 7 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨8, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_7_8
      | 9 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_7_9
      | 10 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_7_10
      | 11 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_7_11
      | 12 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_7_12
      | 13 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_7_13
      | 14 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_7_14
      | 15 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_7_15
      | 16 =>
        have hi' : i = ⟨7, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_7_16
      | _ + 17 => omega
    | 8 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨9, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_8_9
      | 10 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_8_10
      | 11 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_8_11
      | 12 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_8_12
      | 13 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_8_13
      | 14 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_8_14
      | 15 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_8_15
      | 16 =>
        have hi' : i = ⟨8, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_8_16
      | _ + 17 => omega
    | 9 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 =>
        have hi' : i = ⟨9, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨10, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_9_10
      | 11 =>
        have hi' : i = ⟨9, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_9_11
      | 12 =>
        have hi' : i = ⟨9, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_9_12
      | 13 =>
        have hi' : i = ⟨9, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_9_13
      | 14 =>
        have hi' : i = ⟨9, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_9_14
      | 15 =>
        have hi' : i = ⟨9, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_9_15
      | 16 =>
        have hi' : i = ⟨9, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_9_16
      | _ + 17 => omega
    | 10 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 => omega
      | 11 =>
        have hi' : i = ⟨10, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨11, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_10_11
      | 12 =>
        have hi' : i = ⟨10, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_10_12
      | 13 =>
        have hi' : i = ⟨10, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_10_13
      | 14 =>
        have hi' : i = ⟨10, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_10_14
      | 15 =>
        have hi' : i = ⟨10, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_10_15
      | 16 =>
        have hi' : i = ⟨10, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_10_16
      | _ + 17 => omega
    | 11 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 => omega
      | 11 => omega
      | 12 =>
        have hi' : i = ⟨11, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨12, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_11_12
      | 13 =>
        have hi' : i = ⟨11, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_11_13
      | 14 =>
        have hi' : i = ⟨11, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_11_14
      | 15 =>
        have hi' : i = ⟨11, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_11_15
      | 16 =>
        have hi' : i = ⟨11, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_11_16
      | _ + 17 => omega
    | 12 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 => omega
      | 11 => omega
      | 12 => omega
      | 13 =>
        have hi' : i = ⟨12, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨13, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_12_13
      | 14 =>
        have hi' : i = ⟨12, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_12_14
      | 15 =>
        have hi' : i = ⟨12, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_12_15
      | 16 =>
        have hi' : i = ⟨12, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_12_16
      | _ + 17 => omega
    | 13 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 => omega
      | 11 => omega
      | 12 => omega
      | 13 => omega
      | 14 =>
        have hi' : i = ⟨13, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨14, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_13_14
      | 15 =>
        have hi' : i = ⟨13, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_13_15
      | 16 =>
        have hi' : i = ⟨13, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_13_16
      | _ + 17 => omega
    | 14 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 => omega
      | 11 => omega
      | 12 => omega
      | 13 => omega
      | 14 => omega
      | 15 =>
        have hi' : i = ⟨14, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨15, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_14_15
      | 16 =>
        have hi' : i = ⟨14, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_14_16
      | _ + 17 => omega
    | 15 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 => omega
      | 11 => omega
      | 12 => omega
      | 13 => omega
      | 14 => omega
      | 15 => omega
      | 16 =>
        have hi' : i = ⟨15, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨16, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact sepSeventeen_15_16
      | _ + 17 => omega
    | 16 =>
      match hj : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | 5 => omega
      | 6 => omega
      | 7 => omega
      | 8 => omega
      | 9 => omega
      | 10 => omega
      | 11 => omega
      | 12 => omega
      | 13 => omega
      | 14 => omega
      | 15 => omega
      | 16 => omega
      | _ + 17 => omega
    | _ + 17 => omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm


/--
Seventeen unit squares can be packed into a square of side length < 4.6756.
-/
theorem seventeen_square_packing_in_square_bound :
    Nonempty (Packing 17 UnitSquare (Square 4.6756)) := by
  refine ⟨⟨fun i => (sqsSeventeen i).emb, disjointSeventeen, fun i => ?_⟩⟩
  have h := insideSeventeen i
  convert h using 2; norm_num

end Seventeen

end SquarePacking
