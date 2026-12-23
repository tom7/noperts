module

public import Minimality.Sector
public import Minimality.Type16Limit
public import Minimality.Type16Main

@[expose] public section

/-!
# Type 16: no horizontal-double-normal exception at the two-triangle views (§22.2)

Proposition 22.2 (`isRupert_of_tiltHides`) at the named views of type 16 where both faces seen
edge-on are triangles: the edges `04`, `06`, `14`, `24`, `45`, `46` and the vertex crossings
`046/145`, `036/146`, `046/245`, `036/024`.  There every closing is realized on both face
circles (a triangle has no middle on the far side of its chord), so the limit rim of any
certificate at that view has a hiding tilt as soon as (G1) holds there (`G1Edge`, `G1Vtx`:
the axle is the only pair of points over one point, every other point over a support line lies
on one of the two triangles with the line's ends).  With a horizontal double normal at the view,
(G1) fails only in codimension 2 (§22.4).

* `triEdge16`, `G1Edge`, `G1Vtx`, `Sec16`: the tilt alternative at the named views.
* `Sec16.tiltHides`: the limit rim of a certificate at a view with `Sec16` has a hiding tilt.
* `isRupert_of_certL_seq_sec`, `isRupert_of_cert_seq_sec`: Lemma 18.2 with
  "no horizontal double normal, or `Sec16`" at the limit view.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### The two-triangle views of type 16 -/

theorem planeLine_eq_cross16 (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ³) :
    planeLine p₀ p₁ p₂ q₀ q₁ q₂ =
      cross (cross (p₁ - p₀) (p₂ - p₀)) (cross (q₁ - q₀) (q₂ - q₀)) := by
  ext i; fin_cases i <;>
    simp only [planeLine, det3_expand, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] <;> ring

/-- A point off a facet is off the plane of three non-collinear points of the facet. -/
theorem Face16.det3_ne {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (F : Face16 x S) {i j a b : Fin 7}
    (hi : i ∈ S) (hj : j ∈ S) (ha : a ∈ S) (hb : b ∉ S)
    (hc : cross (x j - x i) (x a - x i) ≠ 0) :
    det3 (x j - x i) (x a - x i) (x b - x i) ≠ 0 := by
  set e := cross (x j - x i) (x a - x i) with he
  have hN : F.N = (⟪F.N, e⟫ / ⟪e, e⟫) • e := eq_smul_of_cross_eq_zero hc (by
    rw [he, cross_cross_eq, real_inner_comm, F.inner_sub hj hi, real_inner_comm,
      F.inner_sub ha hi, zero_smul, zero_smul, sub_zero])
  intro h0
  have k := F.hN (x b) (x i)
  rw [F.zero i hi, sub_zero, hN, real_inner_smul_left] at k
  have : ⟪e, x b - x i⟫ = 0 := h0
  rw [this, mul_zero] at k
  linarith [F.neg b hb]

theorem sgnB_cases (ε : Bool) : sgnB ε = 1 ∨ sgnB ε = -1 := by
  cases ε <;> simp [sgnB]

/-! ### The limit lemma with the tilt alternative -/

/-! ### Type 16 outside the HDN set at its one-circle views and codimension 2 -/

/-- No horizontal double normal at the view `w − v`, or (G1) there for the two triangles
`vwa`, `vwb`. -/
def HDNOrG1Edge (V : Finset ℝ³) (v w a b : ℝ³) : Prop :=
  NoHDNAt V (w - v) ∨ G1Edge V v w a b

/-- At every view along the line of two planes given by affine face functions: no horizontal
double normal, or (G1) for the triangles `p₀ p₁ p₂`, `q₀ q₁ q₂` on them. -/
def HDNOrG1Aff (V : Finset ℝ³) (fP fQ : ℝ³ →ᵃ[ℝ] ℝ) (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ³) : Prop :=
  ∀ u : ℝ³, u ≠ 0 → fP.linear u = 0 → fQ.linear u = 0 → NoHDNAt V u ∨ G1Vtx V u p₀ p₁ p₂ q₀ q₁ q₂

theorem affine_planeLine_perp {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (f : ℝ³ →ᵃ[ℝ] ℝ)
    (h : ∀ i, (i ∈ S → f (x i) = 0) ∧ (i ∉ S → f (x i) < 0)) {p₀ p₁ p₂ q₀ q₁ q₂ : Fin 7}
    (h₀ : p₀ ∈ S) (h₁ : p₁ ∈ S) (h₂ : p₂ ∈ S) :
    f.linear (planeLine (x p₀) (x p₁) (x p₂) (x q₀) (x q₁) (x q₂)) = 0 := by
  set F := Face16.ofAffine f h
  rw [← Face16.ofAffine_inner f h]
  have := inner_planeLine_left (q₀ := x q₀) (q₁ := x q₁) (q₂ := x q₂)
    (F.inner_sub h₁ h₀) (F.inner_sub h₂ h₀)
  exact this

theorem affine_planeLine_perp' {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (f : ℝ³ →ᵃ[ℝ] ℝ)
    (h : ∀ i, (i ∈ S → f (x i) = 0) ∧ (i ∉ S → f (x i) < 0)) {p₀ p₁ p₂ q₀ q₁ q₂ : Fin 7}
    (k₀ : q₀ ∈ S) (k₁ : q₁ ∈ S) (k₂ : q₂ ∈ S) :
    f.linear (planeLine (x p₀) (x p₁) (x p₂) (x q₀) (x q₁) (x q₂)) = 0 := by
  set F := Face16.ofAffine f h
  rw [← Face16.ofAffine_inner f h]
  exact inner_planeLine_right (F.inner_sub k₁ k₀) (F.inner_sub k₂ k₀)

end Minimality

end
