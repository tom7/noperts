module

public import MinimalityExtra
public import MinimalityExtra.EdgeShadowLevel
public import MinimalityExtra.LinearDepth

/-!
# Solids with seven faces and a threefold axis

Take three planes `⟪eᵢ, x⟫ + z / h = 1` that a third of a turn permutes, three planes `⟪fᵢ, x⟫ - β z / h = g q / m`, and the plane `z = 0`.
Such a solid is locally Rupert if it has a view and a strictly inward motion (a witness). `Free` says this with inequalities between polynomials in the
parameters and the numbers of the witness. There are two charts for the parameters, the second one for solids that are small compared with the triangle.
`isLocallyRupert_of_witnesses`: if there are witnesses for all parameters of both charts (`HasWitnesses`), then all these solids are locally Rupert.
`CompactSevenFaces` proves that there are.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.ThreefoldBoxes

/-! ### The solid and the rows -/

section Rows
variable {R : Type} [Add R] [Sub R] [Mul R] [IntCast R]

/-- The parameters `a`, `b`, `ρ`, `s` and some polynomials in them. -/
structure Par (R : Type) where
  (a b ρ s m q h g β : R)

def mkPar (a b ρ s : R) : Par R :=
  let m := ((2 : ℤ) : R) - s
  let q := ((1 : ℤ) : R) - s + s * s
  ⟨a, b, ρ, s, m, q, b * m + a * q, ρ * a, ρ * b⟩

/-- The view, the turn and the shift. -/
structure Wit (R : Type) where
  (u₀ u₁ u₂ w₀ w₁ r t₀ t₁ t₂ : R)

def twice (x : R) : R := x + x

/-- Twice the values of the outer normals at `e₀`, `e₁` and the axis. -/
def cov (P : Par R) : ℕ → R × R × R
  | 0 => (twice P.ρ, ((0 : ℤ) : R) - P.ρ, ((2 : ℤ) : R))
  | 1 => (((0 : ℤ) : R) - P.ρ, twice P.ρ, ((2 : ℤ) : R))
  | 2 => (((0 : ℤ) : R) - P.ρ, ((0 : ℤ) : R) - P.ρ, ((2 : ℤ) : R))
  | 3 => (((1 : ℤ) : R) - twice P.s, ((1 : ℤ) : R) + P.s, ((0 : ℤ) : R) - twice P.b)
  | 4 => (P.s - ((2 : ℤ) : R), ((1 : ℤ) : R) - twice P.s, ((0 : ℤ) : R) - twice P.b)
  | 5 => (((1 : ℤ) : R) + P.s, P.s - ((2 : ℤ) : R), ((0 : ℤ) : R) - twice P.b)
  | _ => (((0 : ℤ) : R), ((0 : ℤ) : R), ((-2 : ℤ) : R))

/-- The vertices, with a common denominator as the fourth coordinate. -/
def vert (P : Par R) : ℕ → R × R × R × R
  | 0 => (((0 : ℤ) : R), ((0 : ℤ) : R), ((1 : ℤ) : R), ((1 : ℤ) : R))
  | 1 => (((0 : ℤ) : R) - twice (P.a * P.s), twice (P.a - P.a * P.s), ((0 : ℤ) : R), P.m)
  | 2 => (twice (P.a * P.s - P.a), ((0 : ℤ) : R) - twice P.a, ((0 : ℤ) : R), P.m)
  | 3 => (twice P.a, twice (P.a * P.s), ((0 : ℤ) : R), P.m)
  | 4 => (((0 : ℤ) : R) - twice (P.h * P.s), twice (P.h - P.h * P.s), (((1 : ℤ) : R) - P.g) * (P.q * P.m), P.m * (P.q + P.β * P.m))
  | 5 => (twice (P.h * P.s - P.h), ((0 : ℤ) : R) - twice P.h, (((1 : ℤ) : R) - P.g) * (P.q * P.m), P.m * (P.q + P.β * P.m))
  | 6 => (twice P.h, twice (P.h * P.s), (((1 : ℤ) : R) - P.g) * (P.q * P.m), P.m * (P.q + P.β * P.m))
  | 7 => (twice P.h, twice P.h, P.m * P.m - P.g * P.q, P.m * (P.m + P.β))
  | 8 => (((0 : ℤ) : R) - twice P.h, ((0 : ℤ) : R), P.m * P.m - P.g * P.q, P.m * (P.m + P.β))
  | _ => (((0 : ℤ) : R), ((0 : ℤ) : R) - twice P.h, P.m * P.m - P.g * P.q, P.m * (P.m + P.β))

/-- The three faces of a vertex. -/
def faces : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 2)
  | 1 => (3, 4, 6)
  | 2 => (4, 5, 6)
  | 3 => (5, 3, 6)
  | 4 => (3, 4, 1)
  | 5 => (4, 5, 2)
  | 6 => (5, 3, 0)
  | 7 => (0, 1, 3)
  | 8 => (1, 2, 4)
  | _ => (2, 0, 5)

/-- The rate at which the view moves away from the plane of a face. -/
def wall (P : Par R) (W : Wit R) (f : ℕ) : R := (cov P f).1 * W.u₀ + (cov P f).2.1 * W.u₁ + (cov P f).2.2 * W.u₂

/-- The velocity of a vertex, times twice its denominator. -/
def vel (l : R) (W : Wit R) (X : R × R × R × R) : R × R × R :=
  let z := l * X.2.2.1
  (twice (z * W.w₀ + W.r * (X.1 - twice X.2.1) + X.2.2.2 * W.t₀),
    twice (z * W.w₁ + W.r * (twice X.1 - X.2.1) + X.2.2.2 * W.t₁),
    twice (X.2.2.2 * W.t₂) - (((1 : ℤ) : R) - l) * (W.w₀ * (twice X.1 - X.2.1) + W.w₁ * (twice X.2.1 - X.1)))

def pair (N M : R × R × R) : R := N.1 * M.1 + N.2.1 * M.2.1 + N.2.2 * M.2.2
end Rows

/-- Some view has the front faces `fr` and a strictly inward motion: the inequalities. -/
def Free (P : Par ℝ) (l : ℝ) (W : Wit ℝ) (fr : ℕ → Bool) : Prop :=
  (∀ f < 7, if fr f then 0 < wall P W f else wall P W f < 0) ∧
  ∀ v < 10, ∀ f g : ℕ, (f = (faces v).1 ∨ f = (faces v).2.1 ∨ f = (faces v).2.2) →
    (g = (faces v).1 ∨ g = (faces v).2.1 ∨ g = (faces v).2.2) → fr f = true → fr g = false →
    wall P W f * pair (cov P g) (vel l W (vert P v)) - wall P W g * pair (cov P f) (vel l W (vert P v)) < 0

/-! ### Solids with three faces at each vertex -/

section Simple
variable {ι κ : Type} [Fintype ι]

/-- The number of a motion against a normal of the shadow, from the rows of a front and a back face. -/
theorem neg_of_rows {p m α : Fin 3 → ℝ} (hp : ∀ i, p i ≠ 0) (hα : ∀ i, 0 ≤ α i) (h0 : α 0 * p 0 + α 1 * p 1 + α 2 * p 2 = 0)
    (hne : ∃ i, α i ≠ 0) (h : ∀ i j, 0 < p i → p j < 0 → p i * m j - p j * m i < 0) :
    α 0 * m 0 + α 1 * m 1 + α 2 * m 2 < 0 := by
  have key : ∀ i j k : Fin 3, 0 < p i → p j < 0 → p k < 0 → α i * p i + α j * p j + α k * p k = 0 → (α i ≠ 0 ∨ α j ≠ 0 ∨ α k ≠ 0) →
      α i * m i + α j * m j + α k * m k < 0 := by
    intro i j k hi hj hk hs hn
    have h1 := h i j hi hj
    have h2 := h i k hi hk
    have hpos : 0 < α j + α k := by
      rcases (add_nonneg (hα j) (hα k)).lt_or_eq with h3 | h3
      · exact h3
      · have hj0 : α j = 0 := by linarith [hα j, hα k]
        have hk0 : α k = 0 := by linarith [hα j, hα k]
        rw [hj0, hk0] at hs
        have : α i = 0 := by simpa [hi.ne'] using hs
        exact absurd hn (by simp only [this, hj0, hk0, ne_eq, not_true_eq_false, or_self, not_false_eq_true])
    have h3 : p i * (α i * m i + α j * m j + α k * m k) = α j * (p i * m j - p j * m i) + α k * (p i * m k - p k * m i) := by
      linear_combination m i * hs
    have h4 : α j * (p i * m j - p j * m i) + α k * (p i * m k - p k * m i) < 0 := by
      rcases (hα j).lt_or_eq with h5 | h5
      · linarith only [mul_pos h5 (neg_pos.2 h1), mul_nonneg (hα k) (neg_pos.2 h2).le]
      · have : 0 < α k := by linarith
        linarith only [mul_pos this (neg_pos.2 h2), mul_nonneg (hα j) (neg_pos.2 h1).le]
    by_contra h5
    linarith only [h3, h4, mul_nonneg hi.le (not_lt.1 h5)]
  have key' : ∀ i j k : Fin 3, p i < 0 → 0 < p j → 0 < p k → α i * p i + α j * p j + α k * p k = 0 → (α i ≠ 0 ∨ α j ≠ 0 ∨ α k ≠ 0) →
      α i * m i + α j * m j + α k * m k < 0 := by
    intro i j k hi hj hk hs hn
    have h1 := h j i hj hi
    have h2 := h k i hk hi
    have hpos : 0 < α j + α k := by
      rcases (add_nonneg (hα j) (hα k)).lt_or_eq with h3 | h3
      · exact h3
      · have hj0 : α j = 0 := by linarith [hα j, hα k]
        have hk0 : α k = 0 := by linarith [hα j, hα k]
        rw [hj0, hk0] at hs
        have : α i = 0 := by simpa [hi.ne] using hs
        exact absurd hn (by simp only [this, hj0, hk0, ne_eq, not_true_eq_false, or_self, not_false_eq_true])
    have h3 : -p i * (α i * m i + α j * m j + α k * m k) = α j * (p j * m i - p i * m j) + α k * (p k * m i - p i * m k) := by
      linear_combination (-m i) * hs
    have h4 : α j * (p j * m i - p i * m j) + α k * (p k * m i - p i * m k) < 0 := by
      rcases (hα j).lt_or_eq with h5 | h5
      · linarith only [mul_pos h5 (neg_pos.2 h1), mul_nonneg (hα k) (neg_pos.2 h2).le]
      · have : 0 < α k := by linarith
        linarith only [mul_pos this (neg_pos.2 h2), mul_nonneg (hα j) (neg_pos.2 h1).le]
    by_contra h5
    linarith only [h3, h4, mul_nonneg (neg_pos.2 hi).le (not_lt.1 h5)]
  have hn : α 0 ≠ 0 ∨ α 1 ≠ 0 ∨ α 2 ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    fin_cases i <;> simp_all
  have hz : ∀ σ : ℝ, (∀ i, 0 < σ * p i) → False := fun σ hσ => by
    have h1 : α 0 * (σ * p 0) + α 1 * (σ * p 1) + α 2 * (σ * p 2) = 0 := by linear_combination σ * h0
    have a0 := mul_nonneg (hα 0) (hσ 0).le
    have a1 := mul_nonneg (hα 1) (hσ 1).le
    have a2 := mul_nonneg (hα 2) (hσ 2).le
    rcases hn with h2 | h2 | h2
    · linarith [mul_pos ((hα 0).lt_of_ne' h2) (hσ 0)]
    · linarith [mul_pos ((hα 1).lt_of_ne' h2) (hσ 1)]
    · linarith [mul_pos ((hα 2).lt_of_ne' h2) (hσ 2)]
  rcases (hp 0).lt_or_gt with h1 | h1 <;> rcases (hp 1).lt_or_gt with h2 | h2 <;> rcases (hp 2).lt_or_gt with h3 | h3
  · exact (hz (-1) fun i => by fin_cases i <;> simp <;> assumption).elim
  · linarith [key 2 0 1 h3 h1 h2 (by linarith) (by tauto)]
  · linarith [key 1 0 2 h2 h1 h3 (by linarith) (by tauto)]
  · exact key' 0 1 2 h1 h2 h3 h0 hn
  · exact key 0 1 2 h1 h2 h3 h0 hn
  · linarith [key' 1 0 2 h2 h1 h3 (by linarith) (by tauto)]
  · linarith [key' 2 0 1 h3 h1 h2 (by linarith) (by tauto)]
  · exact (hz 1 fun i => by fin_cases i <;> simp <;> assumption).elim

/-- The points `P v` and the half-spaces `⟪n f, x⟫ ≤ c f`: each point is on three planes, and on two of them lies a point that is not on the third. -/
structure Simple (n : κ → ℝ³) (c : κ → ℝ) (P : ι → ℝ³) (fc : ι → Fin 3 → κ) (nb : ι → Fin 3 → ι) : Prop where
  le : ∀ f v, ⟪n f, P v⟫ ≤ c f
  on : ∀ v i, ⟪n (fc v i), P v⟫ = c (fc v i)
  nbOn : ∀ v i j, i ≠ j → ⟪n (fc v i), P (nb v j)⟫ = c (fc v i)
  nbLt : ∀ v i, ⟪n (fc v i), P (nb v i)⟫ < c (fc v i)

namespace Simple
variable {n : κ → ℝ³} {c : κ → ℝ} {P : ι → ℝ³} {fc : ι → Fin 3 → κ} {nb : ι → Fin 3 → ι} (S : Simple n c P fc nb)
include S

omit [Fintype ι] in
theorem dual (v : ι) (i j : Fin 3) : (i ≠ j → ⟪n (fc v i), P (nb v j) - P v⟫ = 0) ∧ ⟪n (fc v i), P (nb v i) - P v⟫ < 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [inner_sub_right, S.nbOn v i j h, S.on, sub_self]
  · rw [inner_sub_right, S.on]; linarith [S.nbLt v i]

omit [Fintype ι] in
/-- The three edges at a vertex span the space. -/
theorem eq_zero (v : ι) {x : ℝ³} (h : ∀ i, ⟪x, P (nb v i) - P v⟫ = 0) : x = 0 := by
  have li : LinearIndependent ℝ (fun i => P (nb v i) - P v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (fun y => ⟪n (fc v i), y⟫) hg
    simp only [inner_sum, inner_smul_right, inner_zero_right] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [(S.dual v i j).1 hj.symm, mul_zero]) (by simp)] at h1
    exact (mul_eq_zero.1 h1).resolve_right (S.dual v i i).2.ne
  have hs := li.span_eq_top_of_card_eq_finrank (by simp)
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_zero_left]
  have hy : y ∈ Submodule.span ℝ (Set.range fun i => P (nb v i) - P v) := by rw [hs]; trivial
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => simp
  | add y z _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
  | smul r y _ h1 => rw [inner_smul_right, h1, mul_zero]

omit [Fintype ι] in
/-- A linear form that is largest at a vertex is a combination of the three normals there. -/
theorem cone (v : ι) {x : ℝ³} (h : ∀ w, ⟪x, P w⟫ ≤ ⟪x, P v⟫) :
    ∃ α : Fin 3 → ℝ, (∀ i, 0 ≤ α i) ∧ x = α 0 • n (fc v 0) + α 1 • n (fc v 1) + α 2 • n (fc v 2) := by
  refine ⟨fun i => ⟪x, P (nb v i) - P v⟫ / ⟪n (fc v i), P (nb v i) - P v⟫, fun i => ?_, ?_⟩
  · refine div_nonneg_of_nonpos ?_ (S.dual v i i).2.le
    rw [inner_sub_right]; linarith [h (nb v i)]
  · refine sub_eq_zero.1 (S.eq_zero v fun i => ?_)
    have hd := fun j => (S.dual v j i).1
    have hn := fun j => (S.dual v j j).2.ne
    simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    fin_cases i
    · have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hn 0
      simp only [Fin.zero_eta] at *; rw [h1, h2]; field_simp; ring
    · have h1 := hd 0 (by decide); have h2 := hd 2 (by decide); have h3 := hn 1
      simp only [Fin.mk_one] at *; rw [h1, h2]; field_simp; ring
    · have h1 := hd 0 (by decide); have h2 := hd 1 (by decide); have h3 := hn 2
      simp only [Fin.reduceFinMk] at *; rw [h1, h2]; field_simp; ring

/-- The solid with the vertices `P v` is the intersection of the half-spaces. -/
theorem hull_eq [Nonempty ι] : convexHull ℝ (Set.range P) = {x | ∀ f, ⟪n f, x⟫ ≤ c f} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨v, rfl⟩ f; exact S.le f v
    · intro x hx y hy a b ha hb hab f
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * ⟪n f, x⟫ + b * ⟪n f, y⟫ ≤ a * c f + b * c f :=
            add_le_add (mul_le_mul_of_nonneg_left (hx f) ha) (mul_le_mul_of_nonneg_left (hy f) hb)
        _ = c f := by rw [← add_mul, hab, one_mul]
  · intro x hx
    by_contra hx'
    obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range P))
      ((Set.finite_range P).isClosed_convexHull ℝ) hx'
    set y := (InnerProductSpace.toDual ℝ ℝ³).symm φ with hy
    have hφ : ∀ z, φ z = ⟪y, z⟫ := fun z => by rw [hy, InnerProductSpace.toDual_symm_apply]
    obtain ⟨v, hv⟩ := Finite.exists_max fun v => ⟪y, P v⟫
    obtain ⟨α, hα, hyα⟩ := S.cone v hv
    have h3 := h1 _ (subset_convexHull ℝ _ ⟨v, rfl⟩)
    have h4 := h3.trans h2
    rw [hφ, hφ, hyα] at h4
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, S.on] at h4
    linarith [mul_le_mul_of_nonneg_left (hx (fc v 0)) (hα 0), mul_le_mul_of_nonneg_left (hx (fc v 1)) (hα 1),
      mul_le_mul_of_nonneg_left (hx (fc v 2)) (hα 2)]

/-- A solid given by the half-spaces has exactly the vertices `P v`. -/
theorem range_eq [Nonempty ι] {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³))
    (h : convexHull ℝ (V : Set ℝ³) = {x | ∀ f, ⟪n f, x⟫ ≤ c f}) : (V : Set ℝ³) = Set.range P := by
  have hh := h.trans S.hull_eq.symm
  have hsub : Set.range P ⊆ (V : Set ℝ³) := by
    rintro _ ⟨v, rfl⟩
    refine extremePoints_convexHull_subset (𝕜 := ℝ) ?_
    rw [h, mem_extremePoints_iff_left]
    refine ⟨fun f => S.le f v, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, b, ha, hb, hab, he⟩ := hxy
    have hz : ∀ i, ⟪n (fc v i), x⟫ = c (fc v i) := fun i => by
      have h1 := S.on v i
      rw [← he, inner_add_right, inner_smul_right, inner_smul_right] at h1
      have h2 := mul_le_mul_of_nonneg_left (hy (fc v i)) hb.le
      have h3 : a * c (fc v i) + b * c (fc v i) = c (fc v i) := by rw [← add_mul, hab, one_mul]
      exact le_antisymm (hx _) (le_of_mul_le_mul_left (by linarith) ha)
    have hD : ∀ i, ⟪n (fc v i), x - P v⟫ = 0 := fun i => by rw [inner_sub_right, hz, S.on, sub_self]
    obtain ⟨w, hw⟩ := Finite.exists_max fun w => ⟪x - P v, P w⟫
    have li : LinearIndependent ℝ (fun i => n (fc v i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 := congrArg (fun y => ⟪y, P (nb v i) - P v⟫) hg
      simp only [sum_inner, inner_smul_left, inner_zero_left, RCLike.conj_to_real] at h1
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [(S.dual v j i).1 hj, mul_zero]) (by simp)] at h1
      exact (mul_eq_zero.1 h1).resolve_right (S.dual v i i).2.ne
    have hs := li.span_eq_top_of_card_eq_finrank (by simp)
    refine sub_eq_zero.1 (ext_inner_left ℝ fun y => ?_)
    rw [inner_zero_right]
    have hy : y ∈ Submodule.span ℝ (Set.range fun i => n (fc v i)) := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hD i
    | zero => simp
    | add y z _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul r y _ h1 => rw [inner_smul_left, h1, mul_zero]
  refine Set.Subset.antisymm (fun x hx => ?_) hsub
  by_contra hx'
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.1 hV x hx ?_
  have h1 : Set.range P ⊆ (V : Set ℝ³) \ {x} := fun y hy => ⟨hsub hy, fun e => hx' (by rw [← Set.mem_singleton_iff.1 e]; exact hy)⟩
  exact convexHull_mono h1 (hh ▸ subset_convexHull ℝ _ hx)

/-- **The rows are enough.** A view `u` sees each face from the front or from the back. If at each vertex, for each front face `f` and each back face `g`,
the motion satisfies the row of `f` and `g`, then it moves the shadow strictly inside itself. -/
theorem hasInwardMotion [Nonempty ι] {V : Finset ℝ³} (hV : (V : Set ℝ³) = Set.range P) {u ω τ : ℝ³} (hu : ∀ f, ⟪n f, u⟫ ≠ 0)
    (h : ∀ v i j, 0 < ⟪n (fc v i), u⟫ → ⟪n (fc v j), u⟫ < 0 →
      ⟪n (fc v i), u⟫ * ⟪n (fc v j), Minimality.cross ω (P v) + τ⟫ - ⟪n (fc v j), u⟫ * ⟪n (fc v i), Minimality.cross ω (P v) + τ⟫ < 0) :
    Minimality.HasInwardMotion V := by
  have hP : ∀ v, P v ∈ V := fun v => by rw [← Finset.mem_coe, hV]; exact ⟨v, rfl⟩
  obtain ⟨v⟩ := ‹Nonempty ι›
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (fc v 0) (inner_zero_right _)
  have hdet : ∃ i j, Minimality.det3 (P (nb v i) - P v) (P (nb v j) - P v) u ≠ 0 := by
    by_contra hc
    push Not at hc
    -- the three edges would lie in planes through `u`, two at a time
    have h1 : ∀ i, Minimality.cross (P (nb v i) - P v) u = 0 := fun i => S.eq_zero v fun j => by
      have := hc i j
      simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real] at this ⊢
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this ⊢
      linarith
    have h2 : ∀ i, ⟪u, u⟫ • (P (nb v i) - P v) = ⟪P (nb v i) - P v, u⟫ • u := fun i => by
      have e0 := congrArg (fun x : ℝ³ => x 0) (h1 i)
      have e1 := congrArg (fun x : ℝ³ => x 1) (h1 i)
      have e2 := congrArg (fun x : ℝ³ => x 2) (h1 i)
      simp only [Minimality.cross, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply] at e0 e1 e2
      generalize P (nb v i) - P v = e at *
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination u 1 * e2 - u 2 * e1
      · linear_combination u 2 * e0 - u 0 * e2
      · linear_combination u 0 * e1 - u 1 * e0
    have h3 := congrArg (fun x => ⟪n (fc v 0), x⟫) (h2 1)
    simp only [inner_smul_right, (S.dual v 0 1).1 (by decide), mul_zero] at h3
    have h4 := (mul_eq_zero.1 h3.symm).resolve_right (hu _)
    have h5 := congrArg (fun x => ⟪n (fc v 1), x⟫) (h2 1)
    simp only [inner_smul_right, h4, zero_mul] at h5
    exact (mul_ne_zero (inner_self_ne_zero.2 hu0) (S.dual v 1 1).2.ne) h5
  obtain ⟨i, j, hij⟩ := hdet
  refine Minimality.EdgeShadow.hasInwardMotion_of_normals (ω := ω) (τ := τ) hu0 (hP v) (hP (nb v i)) (hP (nb v j)) hij ?_
  intro x hx θ hθ hθu hmax
  rw [← Finset.mem_coe, hV] at hx
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨α, hα, e⟩ := S.cone w fun w' => hmax _ (hP w')
  have h1 := neg_of_rows (p := fun i => ⟪n (fc w i), u⟫) (m := fun i => ⟪n (fc w i), Minimality.cross ω (P w) + τ⟫) (α := α)
    (fun i => hu _) hα (by rw [← hθu, e]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]) (by
      by_contra hc
      push Not at hc
      rw [e, hc 0, hc 1, hc 2] at hθ
      simp at hθ) (h w)
  rw [e]
  simpa only [inner_add_left, inner_smul_left, RCLike.conj_to_real] using h1

/-- A solid with only one front face in some view is locally Rupert, by the theorem on a face that hides the rest. -/
theorem isLocallyRupert_of_oneFront [Finite κ] [Nonempty ι] {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hVP : (V : Set ℝ³) = Set.range P)
    (hcard : 3 ≤ V.card) {d : ℝ³} (o : κ) (ho : 0 < ⟪n o, d⟫) (hf : ∀ f, f ≠ o → ⟪n f, d⟫ < 0) : IsLocallyRupert V := by
  refine faceThatHidesTheRestIsLocallyRupert V (n o) d (c o) hV hcard ho.ne' fun v hv => ?_
  have hv' : v ∈ Set.range P := by rw [← hVP]; exact hv
  obtain ⟨w, rfl⟩ := hv'
  rcases (S.le o w).lt_or_eq with hlt | heq
  swap
  · exact Or.inl heq
  right
  let T : ℝ³ → ℝ := fun x => (c o - ⟪n o, x⟫) / ⟪n o, d⟫
  have hTc : Continuous T := by fun_prop
  rw [mem_interior]
  refine ⟨{x | ∀ f, f ≠ o → ⟪n f, x + T x • d⟫ < c f}, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨T x, ?_⟩
    have ho' : ⟪n o, x + T x • d⟫ = c o := by
      rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ ho.ne']; ring
    have hmem : x + T x • d ∈ convexHull ℝ (V : Set ℝ³) := by
      rw [hVP, S.hull_eq]
      intro f
      by_cases hfo : f = o
      · rw [hfo, ho']
      · exact (hx f hfo).le
    rw [Finset.mem_convexHull'] at hmem
    obtain ⟨a, ha, ha1, hax⟩ := hmem
    have hle : ∀ y ∈ V, ⟪n o, y⟫ ≤ c o := fun y hy => by
      have : y ∈ Set.range P := by rw [← hVP]; exact hy
      obtain ⟨z, rfl⟩ := this; exact S.le o z
    have hz : ∑ y ∈ V, a y * (c o - ⟪n o, y⟫) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha1]
      rw [one_mul, ← ho', ← hax, inner_sum]; simp only [inner_smul_right, sub_self]
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (ha y hy) (sub_nonneg.2 (hle y hy))).1 hz
    rw [← hax]
    classical
    rw [← Finset.sum_filter_of_ne (p := fun y => ⟪n o, y⟫ = c o)]
    · refine (convex_convexHull ℝ _).sum_mem (fun y hy => ha y (Finset.mem_filter.1 hy).1) ?_ fun y hy =>
        subset_convexHull ℝ _ (Finset.mem_filter.1 hy)
      rw [← ha1]
      refine Finset.sum_filter_of_ne fun y hy hne => ?_
      rcases mul_eq_zero.1 (hz' y hy) with h1 | h1
      · exact absurd h1 hne
      · linarith
    · intro y hy hne
      rcases mul_eq_zero.1 (hz' y hy) with h1 | h1
      · exact absurd (by rw [h1, zero_smul]) hne
      · linarith
  · have : {x | ∀ f, f ≠ o → ⟪n f, x + T x • d⟫ < c f} = ⋂ f, {x | f ≠ o → ⟪n f, x + T x • d⟫ < c f} := by ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun f => ?_
    by_cases hfo : f = o
    · simp [hfo]
    · simp only [ne_eq, hfo, not_false_eq_true, forall_const]
      exact isOpen_lt (by fun_prop) continuous_const
  · intro f hfo
    rw [inner_add_right, inner_smul_right]
    have hT : 0 < T (P w) := div_pos (by linarith) ho
    linarith only [S.le f w, mul_pos hT (neg_pos.2 (hf f hfo))]
end Simple
end Simple

/-! ### The ten vertices -/

section Solid

/-- The point `x₀ e₀ + x₁ e₁` of the plane, scaled by `r`, at the height `h z`. -/
noncomputable def pl (r h x₀ x₁ z : ℝ) : ℝ³ := !₂[r * (x₀ - x₁ / 2), r * (√3 / 2 * x₁), h * z]

noncomputable def nrm (r h : ℝ) (N : ℝ × ℝ × ℝ) : ℝ³ :=
  pl (1 / r) (1 / h) ((2 * N.1 + N.2.1) / 3) ((N.1 + 2 * N.2.1) / 3) (N.2.2 / 2)

noncomputable def pt (r h : ℝ) (X : ℝ × ℝ × ℝ × ℝ) : ℝ³ := pl r h (X.1 / X.2.2.2) (X.2.1 / X.2.2.2) (X.2.2.1 / X.2.2.2)

theorem sqrt3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem inner_nrm {r h : ℝ} (hr : r ≠ 0) (hh : h ≠ 0) (N : ℝ × ℝ × ℝ) (x₀ x₁ z : ℝ) :
    ⟪nrm r h N, pl r h x₀ x₁ z⟫ = (N.1 * x₀ + N.2.1 * x₁ + N.2.2 * z) / 2 := by
  simp only [nrm, pl, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  linear_combination (x₁ * (N.1 + 2 * N.2.1)) * sqrt3

theorem inner_nrm' (r h : ℝ) (N : ℝ × ℝ × ℝ) (x : ℝ³) :
    ⟪nrm r h N, x⟫ = 1 / r * (N.1 / 2 * x 0 + √3 / 2 * ((N.1 + 2 * N.2.1) / 3) * x 1) + 1 / h * (N.2.2 / 2 * x 2) := by
  simp only [nrm, pl, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The turn of a witness. -/
noncomputable def turn (r h l : ℝ) (W : Wit ℝ) : ℝ³ :=
  !₂[-(r * l / h * (√3 / 2 * W.w₁)), r * l / h * (W.w₀ - W.w₁ / 2), √3 * W.r]

theorem velocity {r h l : ℝ} (hr : r ≠ 0) (hh : h ≠ 0) (hl : r * r * l = h * h * (1 - l)) (W : Wit ℝ) (X : ℝ × ℝ × ℝ × ℝ) (hX : X.2.2.2 ≠ 0) :
    Minimality.cross (turn r h l W) (pt r h X) + pl r h W.t₀ W.t₁ W.t₂ =
      pl r h ((vel l W X).1 / (2 * X.2.2.2)) ((vel l W X).2.1 / (2 * X.2.2.2)) ((vel l W X).2.2 / (2 * X.2.2.2)) := by
  have hl' : 1 - l = r * r * l / (h * h) := by field_simp; linarith
  ext i
  fin_cases i <;> simp only [Minimality.cross, turn, pt, pl, vel, twice, PiLp.add_apply, PiLp.toLp_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one, hl']
  · field_simp; linear_combination (-2 * X.2.1 * W.r) * sqrt3
  · field_simp; ring
  · field_simp; linear_combination (-(X.2.1 * W.w₁ * l * r ^ 2)) * sqrt3

noncomputable def con (P : Par ℝ) (f : ℕ) : ℝ := if f < 3 then 1 else if f < 6 then P.a * P.q / P.m else 0

/-- The distance of a vertex from the plane of a face, up to a positive factor. -/
noncomputable def slack (P : Par ℝ) (f v : ℕ) : ℝ :=
  let i := (v + 2) % 3
  let j := (v + 1) % 3
  if v = 0 then if f < 3 then 0 else if f < 6 then P.h / P.m else 1
  else if v < 4 then
    if f = j then P.m + P.g * (1 - 2 * P.s) else if f = i then P.m + P.g * (1 + P.s) else if f < 3 then P.m * (1 - P.g)
    else if f = j + 3 then 3 * (P.a * P.q) else 0
  else if v < 7 then
    if f = j then 3 * (P.ρ * P.h * (1 - P.s)) else if f = i then 3 * (P.ρ * P.h) else if f = j + 3 then 3 * (P.q * P.h)
    else if f = 6 then (1 - P.g) * (P.q * P.m) else 0
  else
    if f = j then 3 * (P.ρ * P.h) else if f = j + 3 then 3 * (P.h * (1 - P.s)) else if f = i + 3 then 0 else if f < 3 then 0
    else if f = 6 then P.m * P.m - P.g * P.q else 3 * P.h

structure Range (a' b' r' s' h' : ℝ) : Prop where
  a : 0 < a'
  b : 0 < b'
  r : 0 < r'
  s : 0 ≤ s'
  s1 : s' < 1
  g : r' * a' < 1
  h : 0 < h'

variable {a b r s h : ℝ}

theorem Range.facts (H : Range a b r s h) : 0 < (mkPar a b r s).m ∧ 0 < (mkPar a b r s).q ∧ 0 < (mkPar a b r s).h ∧
    0 < 1 - (mkPar a b r s).g ∧ 0 < (mkPar a b r s).m + (mkPar a b r s).g * (1 - 2 * s) ∧
    0 < (mkPar a b r s).m * (mkPar a b r s).m - (mkPar a b r s).g * (mkPar a b r s).q ∧ 0 < (mkPar a b r s).g ∧ 0 < (mkPar a b r s).β := by
  obtain ⟨ha, hb, hr, hs, hs1, hg, hh⟩ := H
  have hm : 0 < 2 - s := by linarith
  have hq : 0 < 1 - s + s * s := by nlinarith only [hs1]
  have hg0 := mul_pos hr ha
  simp only [mkPar, Int.cast_ofNat, Int.cast_one]
  refine ⟨hm, hq, by positivity, by linarith, ?_, ?_, hg0, mul_pos hr hb⟩
  · rcases le_total 0 (1 - 2 * s) with h1 | h1
    · linarith [mul_nonneg hg0.le h1]
    · nlinarith only [hs, hs1, hg, hg0]
  · nlinarith only [hs1, hg]

theorem slack_eq (H : Range a b r s h) (f : Fin 7) (v : Fin 10) :
    let P := mkPar a b r s
    let N := cov P f
    let X := vert P v
    con P f * X.2.2.2 - (N.1 * X.1 + N.2.1 * X.2.1 + N.2.2 * X.2.2.1) / 2 = slack P f v := by
  have hm : 2 - s ≠ 0 := by linarith [H.s1]
  fin_cases f <;> fin_cases v <;> simp [con, slack, cov, vert, mkPar, twice] <;> field_simp <;> ring

theorem vert_pos (H : Range a b r s h) (v : Fin 10) : 0 < (vert (mkPar a b r s) v).2.2.2 := by
  obtain ⟨hm, hq, -, -, -, -, -, hβ⟩ := H.facts
  fin_cases v <;> simp only [vert, Int.cast_one, zero_lt_one] <;> positivity

def OnFace (f v : ℕ) : Prop := f = (faces v).1 ∨ f = (faces v).2.1 ∨ f = (faces v).2.2
instance (f v : ℕ) : Decidable (OnFace f v) := by unfold OnFace; infer_instance

theorem slack_zero (P : Par ℝ) (f : Fin 7) (v : Fin 10) (h : OnFace f v) : slack P f v = 0 := by
  fin_cases f <;> fin_cases v <;> first | (exact absurd h (by decide)) | simp [slack]

theorem slack_pos (H : Range a b r s h) (f : Fin 7) (v : Fin 10) (hf : ¬ OnFace f v) : 0 < slack (mkPar a b r s) f v := by
  obtain ⟨hm, hq, hh, hg, h1, h2, hg0, -⟩ := H.facts
  have hs1 : 0 < 1 - (mkPar a b r s).s := sub_pos.2 H.s1
  have hs0 : 0 ≤ (mkPar a b r s).s := H.s
  have ha : 0 < (mkPar a b r s).a := H.a
  have hr : 0 < (mkPar a b r s).ρ := H.r
  replace h1 : 0 < (mkPar a b r s).m + (mkPar a b r s).g * (1 - 2 * (mkPar a b r s).s) := h1
  generalize mkPar a b r s = P at *
  fin_cases f <;> fin_cases v <;> first | (exact absurd (by decide) hf) | (simp [slack] <;> first | assumption | positivity | linarith)

def faceTable : Fin 10 → Fin 3 → Fin 7 :=
  ![![0, 1, 2], ![3, 4, 6], ![4, 5, 6], ![5, 3, 6], ![3, 4, 1], ![4, 5, 2], ![5, 3, 0], ![0, 1, 3], ![1, 2, 4], ![2, 0, 5]]

/-- The other end of the edge at `v` that leaves the `i`-th face of `v`. -/
def nextTable : Fin 10 → Fin 3 → Fin 10 :=
  ![![8, 9, 7], ![2, 3, 4], ![3, 1, 5], ![1, 2, 6], ![8, 7, 1], ![9, 8, 2], ![7, 9, 3], ![4, 6, 0], ![5, 4, 0], ![6, 5, 0]]

noncomputable def normal (a b r s h : ℝ) (f : Fin 7) : ℝ³ := nrm r h (cov (mkPar a b r s) f)
noncomputable def vertex (a b r s h : ℝ) (v : Fin 10) : ℝ³ := pt r h (vert (mkPar a b r s) v)

theorem inner_vertex (H : Range a b r s h) (f : Fin 7) (v : Fin 10) :
    ⟪normal a b r s h f, vertex a b r s h v⟫ =
      con (mkPar a b r s) f - slack (mkPar a b r s) f v / (vert (mkPar a b r s) v).2.2.2 := by
  have hW := (vert_pos H v).ne'
  rw [normal, vertex, pt, inner_nrm H.r.ne' H.h.ne', ← slack_eq H f v]
  field_simp; ring

theorem simple (H : Range a b r s h) :
    Simple (normal a b r s h) (fun f => con (mkPar a b r s) f) (vertex a b r s h) faceTable nextTable := by
  have h0 : ∀ (f : Fin 7) (v : Fin 10), OnFace f v → ⟪normal a b r s h f, vertex a b r s h v⟫ = con (mkPar a b r s) f := fun f v hf => by
    rw [inner_vertex H, slack_zero _ f v hf, zero_div, sub_zero]
  have h1 : ∀ (f : Fin 7) (v : Fin 10), ¬ OnFace f v → ⟪normal a b r s h f, vertex a b r s h v⟫ < con (mkPar a b r s) f := fun f v hf => by
    rw [inner_vertex H]; exact sub_lt_self _ (div_pos (slack_pos H f v hf) (vert_pos H v))
  refine ⟨fun f v => ?_, fun v i => h0 _ _ ?_, fun v i j hij => h0 _ _ ?_, fun v i => h1 _ _ ?_⟩
  · by_cases hf : OnFace f v
    · exact (h0 f v hf).le
    · exact (h1 f v hf).le
  · revert v i; decide
  · revert v i j; decide
  · revert v i; decide

/-- The rows of a witness give a strictly inward motion. -/
theorem hasInwardMotion_of_free (H : Range a b r s h) {l : ℝ} (hl : r * r * l = h * h * (1 - l)) {W : Wit ℝ} {fr : ℕ → Bool}
    (hF : Free (mkPar a b r s) l W fr) {V : Finset ℝ³} (hV : (V : Set ℝ³) = Set.range (vertex a b r s h)) : Minimality.HasInwardMotion V := by
  have hw : ∀ f : Fin 7, ⟪normal a b r s h f, pl r h W.u₀ W.u₁ W.u₂⟫ = wall (mkPar a b r s) W f / 2 := fun f => by
    rw [normal, inner_nrm H.r.ne' H.h.ne', wall]
  have hm : ∀ (f : Fin 7) (v : Fin 10), ⟪normal a b r s h f, Minimality.cross (turn r h l W) (vertex a b r s h v) + pl r h W.t₀ W.t₁ W.t₂⟫ =
      pair (cov (mkPar a b r s) f) (vel l W (vert (mkPar a b r s) v)) / (4 * (vert (mkPar a b r s) v).2.2.2) := fun f v => by
    have hX := (vert_pos H v).ne'
    rw [normal, vertex, velocity H.r.ne' H.h.ne' hl W _ hX, inner_nrm H.r.ne' H.h.ne', pair]
    field_simp; ring
  refine (simple H).hasInwardMotion hV (u := pl r h W.u₀ W.u₁ W.u₂) (ω := turn r h l W) (τ := pl r h W.t₀ W.t₁ W.t₂) (fun f => ?_) fun v i j hi hj => ?_
  · have h1 := hF.1 f f.2
    rw [hw]
    split at h1
    · exact (half_pos h1).ne'
    · exact (div_neg_of_neg_of_pos h1 two_pos).ne
  · rw [hw] at hi hj
    have ti : fr (faceTable v i) = true := by
      by_contra hc
      have h1 := hF.1 (faceTable v i) (Fin.is_lt _)
      simp only [hc] at h1
      simp only [Bool.false_eq_true, ite_false] at h1; linarith
    have tj : fr (faceTable v j) = false := by
      by_contra hc
      have h1 := hF.1 (faceTable v j) (Fin.is_lt _)
      simp only [Bool.not_eq_false] at hc
      simp only [hc, ite_true] at h1; linarith
    have hon : ∀ (v : Fin 10) (i : Fin 3), OnFace (faceTable v i) v := by decide
    have h1 := hF.2 v v.2 _ _ (hon v i) (hon v j) ti tj
    rw [hw, hw, hm, hm]
    have hX := vert_pos H v
    have h2 : ∀ p q x y z : ℝ, z ≠ 0 → p / 2 * (y / (4 * z)) - q / 2 * (x / (4 * z)) = (p * y - q * x) / (8 * z) := by
      intro p q x y z hz; field_simp; ring
    rw [h2 _ _ _ _ _ hX.ne']
    exact div_neg_of_neg_of_pos h1 (by positivity)

/-- Three directions that a third of a turn permutes. -/
noncomputable def third : Fin 3 → ℝ³ := ![!₂[1, 0, 0], !₂[-1 / 2, √3 / 2, 0], !₂[-1 / 2, -(√3 / 2), 0]]

/-- The solid with the seven faces. -/
def sevenFaces (g β s h : ℝ) : Set ℝ³ :=
  {x | 0 ≤ x 2 ∧ ∀ i : Fin 3, ⟪third i, x⟫ + x 2 / h ≤ 1 ∧
    ⟪s • third (i + 1) - (1 - s) • third (i + 2), x⟫ - β * (x 2 / h) ≤ g * (1 - s + s * s) / (2 - s)}

theorem sevenFaces_eq (H : Range a b r s h) :
    sevenFaces (r * a) (r * b) s h = {x | ∀ f : Fin 7, ⟪normal a b r s h f, x⟫ ≤ con (mkPar a b r s) f} := by
  have hr := H.r
  have hh := H.h
  have hm : 0 < 2 - s := by linarith [H.s1]
  ext x
  simp only [sevenFaces, Set.mem_ofPred_eq]
  have q0 : ⟪normal a b r s h 0, x⟫ = ⟪third 0, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have q1 : ⟪normal a b r s h 1, x⟫ = ⟪third 1, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have q2 : ⟪normal a b r s h 2, x⟫ = ⟪third 2, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p0 : r * ⟪normal a b r s h 3, x⟫ = ⟪s • third 1 - (1 - s) • third 2, x⟫ - r * b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p1 : r * ⟪normal a b r s h 4, x⟫ = ⟪s • third 2 - (1 - s) • third 0, x⟫ - r * b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p2 : r * ⟪normal a b r s h 5, x⟫ = ⟪s • third 0 - (1 - s) • third 1, x⟫ - r * b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have t0 : ⟪normal a b r s h 6, x⟫ = -(x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov]; field_simp
  have hc : ∀ y : ℝ, y ≤ a * (1 - s + s * s) / (2 - s) ↔ r * y ≤ r * a * (1 - s + s * s) / (2 - s) := fun y => by
    rw [show r * a * (1 - s + s * s) / (2 - s) = r * (a * (1 - s + s * s) / (2 - s)) by ring, mul_le_mul_iff_right₀ hr]
  have hz : 0 ≤ x 2 ↔ -(x 2 / h) ≤ 0 := by
    refine ⟨fun h1 => neg_nonpos.2 (div_nonneg h1 hh.le), fun h1 => ?_⟩
    have := mul_nonneg (neg_nonpos.1 h1) hh.le
    rwa [div_mul_cancel₀ _ hh.ne'] at this
  have c0 : ∀ f : Fin 7, f.1 < 3 → con (mkPar a b r s) f = 1 := fun f hf => by simp [con, hf]
  have c1 : ∀ f : Fin 7, 3 ≤ f.1 → f.1 < 6 → con (mkPar a b r s) f = a * (1 - s + s * s) / (2 - s) := fun f h1 h2 => by
    simp [con, not_lt.2 h1, h2, mkPar]
  have c2 : con (mkPar a b r s) (6 : Fin 7) = 0 := by simp [con]
  constructor
  · rintro ⟨h1, h2⟩ f
    fin_cases f
    · exact (q0.trans_le (h2 0).1).trans_eq (c0 0 (by decide)).symm
    · exact (q1.trans_le (h2 1).1).trans_eq (c0 1 (by decide)).symm
    · exact (q2.trans_le (h2 2).1).trans_eq (c0 2 (by decide)).symm
    · exact ((hc _).2 (p0.trans_le (h2 0).2)).trans_eq (c1 3 (by decide) (by decide)).symm
    · exact ((hc _).2 (p1.trans_le (h2 1).2)).trans_eq (c1 4 (by decide) (by decide)).symm
    · exact ((hc _).2 (p2.trans_le (h2 2).2)).trans_eq (c1 5 (by decide) (by decide)).symm
    · exact (t0.trans_le (hz.1 h1)).trans_eq c2.symm
  · intro H
    refine ⟨hz.2 (t0.symm.trans_le ((H 6).trans_eq c2)), fun i => ?_⟩
    fin_cases i
    · exact ⟨q0.symm.trans_le ((H 0).trans_eq (c0 0 (by decide))), p0.symm.trans_le ((hc _).1 ((H 3).trans_eq (c1 3 (by decide) (by decide))))⟩
    · exact ⟨q1.symm.trans_le ((H 1).trans_eq (c0 1 (by decide))), p1.symm.trans_le ((hc _).1 ((H 4).trans_eq (c1 4 (by decide) (by decide))))⟩
    · exact ⟨q2.symm.trans_le ((H 2).trans_eq (c0 2 (by decide))), p2.symm.trans_le ((hc _).1 ((H 5).trans_eq (c1 5 (by decide) (by decide))))⟩

/-- If the lower faces lean outwards enough, one of the upper faces hides the rest. -/
theorem isLocallyRupert_of_steep {g β s h : ℝ} (hg : 0 < g) (hg1 : g < 1) (hs : 0 ≤ s) (hs1 : s < 1) (hh : 0 < h) (hβ : 1 + s < β)
    {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hS : convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h) : IsLocallyRupert V := by
  have H : Range g β 1 s h := ⟨hg, by linarith, one_pos, hs, hs1, by linarith, hh⟩
  have S := simple H
  have hE := sevenFaces_eq H
  rw [one_mul, one_mul] at hE
  have hR := S.range_eq hV (hS.trans hE)
  have hmem : ∀ v, vertex g β 1 s h v ∈ V := fun v => by rw [← Finset.mem_coe, hR]; exact ⟨v, rfl⟩
  have hne : ∀ (f : Fin 7) (v w : Fin 10), OnFace f v → ¬ OnFace f w → vertex g β 1 s h v ≠ vertex g β 1 s h w := fun f v w h1 h2 e => by
    have h3 := inner_vertex H f v
    rw [e, inner_vertex H f w, slack_zero _ f v h1, zero_div] at h3
    linarith [div_pos (slack_pos H f w h2) (vert_pos H w)]
  have hcard : 3 ≤ V.card := Finset.two_lt_card.2 ⟨_, hmem 0, _, hmem 1, _, hmem 2, hne 0 0 1 (by decide) (by decide),
    hne 0 0 2 (by decide) (by decide), hne 3 1 2 (by decide) (by decide)⟩
  set μ : ℝ := 1 + β / (1 + s) with hμ
  have hs0 : 0 < 1 + s := by linarith
  have h1 : 1 < β / (1 + s) := (one_lt_div hs0).2 hβ
  have h2 : β / (1 + s) * (1 + s) = β := div_mul_cancel₀ _ hs0.ne'
  have h3 : μ * (1 + s) < 2 * β := by rw [hμ]; linarith only [hβ, h2]
  have hμ2 : 2 < μ := by linarith
  refine S.isLocallyRupert_of_oneFront hV hR hcard (d := pl 1 h μ 0 1) 0 ?_ fun f hf => ?_
  · rw [normal, inner_nrm one_ne_zero hh.ne']
    simp [cov, mkPar, twice]; linarith
  · rw [normal, inner_nrm one_ne_zero hh.ne']
    fin_cases f
    · exact absurd rfl hf
    all_goals simp [cov, mkPar, twice]
    all_goals nlinarith
end Solid

/-! ### The two charts -/

/-- The parameters of the two charts. -/
def par {R : Type} [Add R] [Sub R] [Mul R] [IntCast R] (first : Bool) (x y s : R) : Par R :=
  if first then mkPar x (y * (((1 : ℤ) : R) + s)) ((1 : ℤ) : R) s else mkPar (((1 : ℤ) : R) - y) y x s

/-- The front faces of the five kinds of views. -/
def front : ℕ → ℕ → Bool
  | 0, f => f == 3 || f == 6
  | 1, f => f == 0 || f == 5
  | 2, f => f == 0 || f == 1 || f == 3
  | 3, f => f == 0 || f == 1 || f == 2
  | _, f => f == 3 || f == 4 || f == 6

/-- There are a view and a motion for the solid with these parameters. -/
def HasWitness (first : Bool) (g B' s l : ℝ) : Prop := ∃ (W : Wit ℝ) (fr : ℕ → Bool), Free (par first g B' s) l W fr

/-- There are a view and a motion for all parameters of a chart. In the first chart this is not needed for the small solids of the second one. -/
def HasWitnesses (first : Bool) : Prop :=
  ∀ x y s l : ℝ, 0 ≤ x → x ≤ (if first then 1 else 3 / 8) → 0 ≤ y → y ≤ 1 → 0 ≤ s → s ≤ 1 → 0 ≤ l → l ≤ 1 →
    (first = true ∧ x + y * (1 + s) ≤ 3 / 8) ∨ HasWitness first x y s l

/-- **Seven faces and a threefold axis.** The solid `0 ≤ z` between three planes that go down and three planes that go up, each three permuted by a
third of a turn, for all heights `h`. The number `s` is the angle between the two triangles, `s = 0` for solids with a mirror.
Because of `g < 1` the face `z = 0` is a triangle. For `g > 1` it can be a hexagon (a tetrahedron with three corners cut off); for those
solids see `MinimalityExtra.ThreefoldHexagon`. -/
def SevenFacesWithThreefoldAxisIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (g β s h : ℝ), 0 < g → g < 1 → 0 < β → 0 ≤ s → s < 1 → 0 < h → ConvexIndependent ℝ ((↑) : V → ℝ³) →
    convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h → IsLocallyRupert V

/-- If there are witnesses in both charts, then all the solids are locally Rupert. -/
theorem isLocallyRupert_of_witnesses (h₁ : HasWitnesses true) (h₂ : HasWitnesses false) : SevenFacesWithThreefoldAxisIsLocallyRupert := by
  intro V g β s h hg hg1 hβ hs hs1 hh hV hS
  have hs0 : 0 < 1 + s := by linarith
  rcases lt_or_ge (1 + s) β with hst | hst
  · exact isLocallyRupert_of_steep hg hg1 hs hs1 hh hst hV hS
  have fin : ∀ {a b r l : ℝ} {W : Wit ℝ} {fr : ℕ → Bool}, Range a b r s h → r * a = g → r * b = β → r * r * l = h * h * (1 - l) →
      Free (mkPar a b r s) l W fr → IsLocallyRupert V := by
    intro a b r l W fr H e1 e2 hl hF
    have hE := sevenFaces_eq H
    rw [e1, e2] at hE
    exact (hasInwardMotion_of_free H hl hF ((simple H).range_eq hV (hS.trans hE))).isLocallyRupert
  have hc := h₁ g (β / (1 + s)) s (h * h / (1 + h * h)) hg.le hg1.le (by positivity) ((div_le_one hs0).2 hst) hs hs1.le (by positivity)
    ((div_le_one (by positivity)).2 (by linarith))
  rw [div_mul_cancel₀ _ hs0.ne'] at hc
  rcases hc with ⟨-, hsm⟩ | ⟨W, fr, hF⟩
  · set r := g + β with hr
    have hr0 : 0 < r := by linarith
    have hc := h₂ r (β / r) s (h * h / (r * r + h * h)) hr0.le hsm (by positivity) ((div_le_one hr0).2 (by linarith)) hs hs1.le (by positivity)
      ((div_le_one (by positivity)).2 (by nlinarith only []))
    rcases hc with ⟨hc, -⟩ | ⟨W, fr, hF⟩
    · exact absurd hc (by decide)
    · have e1 : r * (1 - β / r) = g := by field_simp; linarith
      simp only [par, Bool.false_eq_true, ite_false, Int.cast_one] at hF
      refine fin ⟨?_, by positivity, hr0, hs, hs1, by rw [e1]; exact hg1, hh⟩ e1 (by field_simp) (by field_simp; ring) hF
      exact pos_of_mul_pos_right (by rw [e1]; exact hg) hr0.le
  · simp only [par, ite_true, Int.cast_one, div_mul_cancel₀ _ hs0.ne'] at hF
    exact fin ⟨hg, hβ, one_pos, hs, hs1, by linarith, hh⟩ (one_mul _) (one_mul _) (by field_simp; ring) hF

/-- The solids exist: for all parameters there is a finite set of vertices, and it has ten elements at the points `vertex g β 1 s h`. -/
theorem exists_vertices {g β s h : ℝ} (hg : 0 < g) (hg1 : g < 1) (hβ : 0 < β) (hs : 0 ≤ s) (hs1 : s < 1) (hh : 0 < h) :
    ∃ V : Finset ℝ³, ConvexIndependent ℝ ((↑) : V → ℝ³) ∧ convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h ∧
      (V : Set ℝ³) = Set.range (vertex g β 1 s h) := by
  have H : Range g β 1 s h := ⟨hg, hβ, one_pos, hs, hs1, by linarith, hh⟩
  have hE := sevenFaces_eq H
  rw [one_mul, one_mul] at hE
  have hfin := Set.finite_range (vertex g β 1 s h)
  set K := convexHull ℝ (Set.range (vertex g β 1 s h)) with hK
  have hsub : K.extremePoints ℝ ⊆ Set.range (vertex g β 1 s h) := extremePoints_convexHull_subset
  have hf := hfin.subset hsub
  have h1 : ConvexIndependent ℝ ((↑) : hf.toFinset → ℝ³) := by
    have := (convex_convexHull ℝ (Set.range (vertex g β 1 s h))).convexIndependent_extremePoints
    rw [← hK, ← hf.coe_toFinset] at this
    exact this
  have h2 : convexHull ℝ (hf.toFinset : Set ℝ³) = sevenFaces g β s h := by
    rw [hf.coe_toFinset, hE, ← (simple H).hull_eq, ← hK, ← (hf.isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints (hfin.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
  exact ⟨hf.toFinset, h1, h2, (simple H).range_eq h1 (h2.trans hE)⟩

end MinimalityExtra.ThreefoldBoxes
