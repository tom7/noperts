module

public import Simplicial.Types
public import Minimality.Crossing
public import Minimality.FewVertices
public import Minimality.Type08Lemmas

@[expose] public section

/-!
# Triangular shadows

A solid *has a triangular shadow* if in some direction its shadow is a triangle whose corners are the
images of three vertices, with all other vertices strictly inside. Such a solid has a strictly
inward first-order motion (`HasTriangularShadow.hasInwardMotion`), so it is locally Rupert and Rupert.
The property is affine: No angle or length occurs in it.

Let `abc` be three vertices such that `ab`, `bc`, `ca` are edges, each with its two faces. The shadow along
`u` is the triangle `abc` when `u` lies in a supporting plane at each of the three edges. The normal of
a supporting plane at `ab` is a positive combination of the normals of the two faces at `ab`. So we
look for three such combinations with determinant 0. The determinant is linear in each of them, so
if it takes both signs on the eight choices of one face at each edge, it has a zero
(`OrientedFaces.nonneg_corners`, stated as the contrapositive).

Two such triangles `abc` and `bcd` of a tetrahedron `abcd` whose faces `abd` and `acd` are faces of the
solid share the two choices `abd`, `acd`, `K`, where `K` is a face at `bc`. The determinant is not zero
at both (`OrientedFaces.exists_ne_zero`). So the sign passes from one triangle to the next.
-/

open scoped RealInnerProductSpace
open Minimality Finset

namespace Simplicial

/-- The shadow of `V` in some direction `u` is a triangle: Its corners are the images of `a`, `b`, `c`, and
every other point of `V` lies over an interior point of it. -/
def HasTriangularShadow (V : Finset ℝ³) : Prop :=
  ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ u : ℝ³, det3 (b - a) (c - a) u ≠ 0 ∧
    ∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c → ∃ t α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      v + t • u = α • a + β • b + γ • c

/-- A solid with a triangular shadow has a strictly inward first-order motion. -/
theorem HasTriangularShadow.hasInwardMotion {V : Finset ℝ³} (h : HasTriangularShadow V) :
    HasInwardMotion V := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, u, hu, hin⟩ := h
  have hn : cross (b - a) (c - a) ≠ 0 := fun h0 => hu (by simp [det3, h0])
  have hab : a ≠ b := by rintro rfl; exact hu (by simp [det3_expand])
  have hac : a ≠ c := by rintro rfl; exact hu (by simp [det3_expand])
  have hbc : b ≠ c := by
    rintro rfl; exact hu (by simp only [det3_expand]; ring)
  refine hasInwardMotion_of_crossing V {a, b, c} ?_ (cross (b - a) (c - a))
    ⟪cross (b - a) (c - a), a⟫ ?_ (a := a) (b := b) (d := c) (by simp) (by simp) (by simp)
    (affineIndependent_of_cross_ne_zero hn) u hu ?_
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    have e : ∀ v, det3 (b - a) (c - a) (v - a) = 0 →
        ⟪cross (b - a) (c - a), v⟫ = ⟪cross (b - a) (c - a), a⟫ := fun v h0 => by
      rw [det3, inner_sub_right] at h0; linarith
    rcases hv with rfl | rfl | rfl
    · rfl
    · exact e _ (by simp only [det3_expand]; ring)
    · exact e _ (by simp only [det3_expand]; ring)
  · intro v hv hvW
    simp only [mem_insert, mem_singleton, not_or] at hvW
    obtain ⟨t, α, β, γ, hα, hβ, hγ, h1, e⟩ := hin v hv hvW.1 hvW.2.1 hvW.2.2
    refine ⟨t, fun w => if w = a then α else if w = b then β else γ, fun w _ => ?_, ?_, ?_⟩
    · dsimp only; split_ifs <;> assumption
    · rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
      simp [hab.symm, hac.symm, hbc.symm, ← add_assoc, h1]
    · rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton, e]
      simp [hab.symm, hac.symm, hbc.symm, add_assoc]

/-! ### Three planes through one direction -/

/-- The determinant of three normals does not change under a cyclic shift. -/
theorem det3_cyclic (p q r : ℝ³) : det3 p q r = det3 q r p := by
  simp only [det3_expand]; ring

/-- The bracket of four points as a determinant of three differences. -/
theorem det4_eq_det3 (a b c d : ℝ³) : det4 a b c d = det3 (b - a) (c - a) (d - a) := rfl

/-- `n` is a positive combination of `P false` and `P true`, as far as inner products can tell. -/
private def Between (P : Bool → ℝ³) (n : ℝ³) : Prop :=
  ∀ v, ((∀ i, ⟪P i, v⟫ = 0) → ⟪n, v⟫ = 0) ∧
    ((∀ i, 0 ≤ ⟪P i, v⟫) → (∃ i, 0 < ⟪P i, v⟫) → 0 < ⟪n, v⟫)

private theorem between_mix (P : Bool → ℝ³) (i i' : Bool) {ε τ : ℝ} (hε : 0 < ε) (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) :
    Between P ((1 - τ) • (P i + ε • P (!i)) + τ • (P i' + ε • P (!i'))) := by
  have key : ∀ v, (∀ i, 0 ≤ ⟪P i, v⟫) → (∃ i, 0 < ⟪P i, v⟫) → ∀ i, 0 < ⟪P i, v⟫ + ε * ⟪P (!i), v⟫ := by
    intro v hv ⟨j, hj⟩ i
    have hi := hv i
    have hi' := mul_nonneg hε.le (hv (!i))
    rcases eq_or_ne j i with rfl | hne
    · linarith
    · have : j = !i := by cases i <;> cases j <;> simp_all
      subst this
      have := mul_pos hε hj
      linarith
  intro v
  simp only [inner_add_left, real_inner_smul_left]
  refine ⟨fun h => by simp [h], fun h hj => ?_⟩
  have k1 := key v h hj i
  have k2 := key v h hj i'
  rcases eq_or_lt_of_le h0 with rfl | hτ
  · linarith
  · have := mul_nonneg (sub_nonneg.2 h1) k1.le
    have := mul_pos hτ k2
    linarith

/-- A determinant that takes both signs at the corners has a zero inside. -/
private theorem exists_between_det3_eq_zero (P Q R : Bool → ℝ³) {i j k i' j' k' : Bool}
    (hp : 0 < det3 (P i) (Q j) (R k)) (hn : det3 (P i') (Q j') (R k') < 0) :
    ∃ p q r, Between P p ∧ Between Q q ∧ Between R r ∧ det3 p q r = 0 := by
  have cont : ∀ i j k, Continuous fun ε : ℝ =>
      det3 (P i + ε • P (!i)) (Q j + ε • Q (!j)) (R k + ε • R (!k)) := by
    intro i j k
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have e1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < det3 (P i + ε • P (!i)) (Q j + ε • Q (!j)) (R k + ε • R (!k)) :=
    ((cont i j k).continuousAt.eventually_const_lt (by simpa using hp)).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      det3 (P i' + ε • P (!i')) (Q j' + ε • Q (!j')) (R k' + ε • R (!k')) < 0 :=
    ((cont i' j' k').continuousAt.eventually_lt_const (by simpa using hn)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  have hε' : 0 < ε := hε
  set F : ℝ → ℝ := fun τ => det3 ((1 - τ) • (P i + ε • P (!i)) + τ • (P i' + ε • P (!i')))
    ((1 - τ) • (Q j + ε • Q (!j)) + τ • (Q j' + ε • Q (!j')))
    ((1 - τ) • (R k + ε • R (!k)) + τ • (R k' + ε • R (!k'))) with hF
  have hFc : Continuous F := by
    simp only [hF, det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have hF0 : 0 ≤ F 0 := by simpa [hF] using h1.le
  have hF1 : F 1 ≤ 0 := by simpa [hF] using h2.le
  obtain ⟨τ, hτ, h0⟩ := intermediate_value_Icc' zero_le_one hFc.continuousOn ⟨hF1, hF0⟩
  exact ⟨_, _, _, between_mix P i i' hε' hτ.1 hτ.2, between_mix Q j j' hε' hτ.1 hτ.2,
    between_mix R k k' hε' hτ.1 hτ.2, h0⟩

/-- **Three planes through one direction.** If `p`, `q`, `r` are inner normals of supporting planes of `V`
that touch it only at `ab`, `bc`, `ca`, and their determinant is 0, then `abc` is a triangular shadow. -/
theorem hasTriangularShadow_of_planes {V : Finset ℝ³} {a b c p q r : ℝ³} (ha : a ∈ V) (hb : b ∈ V)
    (hc : c ∈ V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hp : ⟪p, b - a⟫ = 0)
    (hq : ⟪q, c - b⟫ = 0) (hr : ⟪r, a - c⟫ = 0) (hp' : ∀ v ∈ V, v ≠ a → v ≠ b → 0 < ⟪p, v - a⟫)
    (hq' : ∀ v ∈ V, v ≠ b → v ≠ c → 0 < ⟪q, v - b⟫)
    (hr' : ∀ v ∈ V, v ≠ c → v ≠ a → 0 < ⟪r, v - c⟫) (h0 : det3 p q r = 0) :
    HasTriangularShadow V := by
  have pc : 0 < ⟪p, c - a⟫ := hp' c hc hca hbc.symm
  have qa : 0 < ⟪q, a - b⟫ := hq' a ha hab hca.symm
  have rb : 0 < ⟪r, b - a⟫ := by
    have := hr' b hb hbc hab.symm
    simp only [inner_sub_right] at this hr ⊢
    linarith
  have ra : ⟪r, c - a⟫ = 0 := by
    simp only [inner_sub_right] at hr ⊢
    linarith
  set u := cross p r with hu
  have pu : ⟪p, u⟫ = 0 := by
    simp only [hu, cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have ru : ⟪r, u⟫ = 0 := by
    simp only [hu, cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have qu : ⟪q, u⟫ = 0 := by
    have : ⟪q, u⟫ = -det3 p q r := by
      rw [real_inner_comm, hu]
      change det3 p r q = _
      simp only [det3_expand]; ring
    rw [this, h0, neg_zero]
  have hD : det3 (b - a) (c - a) u ≠ 0 := by
    intro hD
    have g1 := det3_mul_det3 p r u (b - a) (c - a) u
    rw [hD, hp, pu, ra, ru, mul_zero] at g1
    have u0 : u = 0 := by
      have : ⟪p, c - a⟫ * ⟪r, b - a⟫ * ⟪u, u⟫ = 0 := by linear_combination g1
      exact inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_pos pc rb).ne')
    have g2 := det3_mul_det3 p r (cross (b - a) (c - a)) (b - a) (c - a) (cross (b - a) (c - a))
    have l1 : det3 p r (cross (b - a) (c - a)) = 0 := by
      change ⟪cross p r, _⟫ = 0
      rw [← hu, u0, inner_zero_left]
    have z1 : ⟪cross (b - a) (c - a), b - a⟫ = 0 := by
      change det3 _ _ _ = 0
      simp only [det3_expand]; ring
    have z2 : ⟪cross (b - a) (c - a), c - a⟫ = 0 := by
      change det3 _ _ _ = 0
      simp only [det3_expand]; ring
    rw [l1, hp, ra, z1, z2, zero_mul] at g2
    have : ⟪p, c - a⟫ * ⟪r, b - a⟫ * ⟪cross (b - a) (c - a), cross (b - a) (c - a)⟫ = 0 := by
      linear_combination g2
    have n0 := inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_pos pc rb).ne')
    -- `b - a` and `c - a` are parallel, but `p` vanishes on the first only
    have g3 : det3 (b - a) (c - a) (cross p r) = 0 := by
      change ⟪cross (b - a) (c - a), _⟫ = 0
      rw [n0, inner_zero_left]
    have g4 : det3 (b - a) (c - a) (cross p r) = ⟪p, b - a⟫ * ⟪r, c - a⟫ - ⟪p, c - a⟫ * ⟪r, b - a⟫ := by
      simp only [det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
    rw [g3, hp, ra] at g4
    have := mul_pos pc rb
    linarith
  refine ⟨a, ha, b, hb, c, hc, u, hD, fun v hv va vb vc => ?_⟩
  set D := det3 (b - a) (c - a) u with hDdef
  obtain ⟨β, γ, t, e⟩ : ∃ β γ t : ℝ, v - a = β • (b - a) + γ • (c - a) + t • u := by
    refine ⟨D⁻¹ * det3 (v - a) (c - a) u, D⁻¹ * det3 (b - a) (v - a) u,
      D⁻¹ * det3 (b - a) (c - a) (v - a), ?_⟩
    have := cramer (b - a) (c - a) u (v - a)
    rw [← hDdef] at this
    rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← this, smul_smul, inv_mul_cancel₀ hD,
      one_smul]
  have e1 : ⟪p, v - a⟫ = γ * ⟪p, c - a⟫ := by
    rw [e]; simp only [inner_add_right, real_inner_smul_right, hp, pu]; ring
  have e2 : ⟪r, v - c⟫ = β * ⟪r, b - a⟫ := by
    have : v - c = (v - a) - (c - a) := by abel
    rw [this, inner_sub_right, ra, e]; simp only [inner_add_right, real_inner_smul_right, ra, ru]; ring
  have e3 : ⟪q, v - b⟫ = (1 - β - γ) * ⟪q, a - b⟫ := by
    have h1 : v - b = (v - a) + (a - b) := by abel
    have h2 : b - a = -(a - b) := by abel
    have h3 : c - a = (c - b) - (a - b) := by abel
    rw [h1, inner_add_right, e]
    simp only [inner_add_right, real_inner_smul_right, qu]
    rw [h3, h2, inner_sub_right, inner_neg_right, hq]; ring
  have hγ : 0 < γ := pos_of_mul_pos_left (e1 ▸ hp' v hv va vb) pc.le
  have hβ : 0 < β := pos_of_mul_pos_left (e2 ▸ hr' v hv vc va) rb.le
  have hα : 0 < 1 - β - γ := pos_of_mul_pos_left (e3 ▸ hq' v hv vb vc) qa.le
  refine ⟨-t, 1 - β - γ, β, γ, hα, hβ, hγ, by ring, ?_⟩
  linear_combination (norm := module) e

/-! ### The faces of a simplicial type -/

/-- The vertices of a face. -/
def support (f : Fin 7 × Fin 7 × Fin 7) : Finset (Fin 7) := {f.1, f.2.1, f.2.2}

/-- The inner normal of a face. -/
noncomputable def normal (x : Fin 7 → ℝ³) (f : Fin 7 × Fin 7 × Fin 7) : ℝ³ :=
  cross (x f.2.1 - x f.1) (x f.2.2 - x f.1)

section
variable {k : Fin 5} {x : Fin 7 → ℝ³} {f : Fin 7 × Fin 7 × Fin 7}

private theorem normal_eq {i : Fin 7} (hi : i ∈ support f) : ⟪normal x f, x i⟫ = ⟪normal x f, x f.1⟫ := by
  have e : ∀ v, det3 (x f.2.1 - x f.1) (x f.2.2 - x f.1) (v - x f.1) = 0 →
      ⟪normal x f, v⟫ = ⟪normal x f, x f.1⟫ := fun v h0 => by
    rw [det3, inner_sub_right] at h0; exact sub_eq_zero.1 h0
  simp only [support, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rfl
  · exact e _ (by simp only [det3_expand]; ring)
  · exact e _ (by simp only [det3_expand]; ring)

/-- The normal of a face vanishes on the face. -/
theorem inner_normal_eq_zero {i l : Fin 7} (hi : i ∈ support f) (hl : l ∈ support f) :
    ⟪normal x f, x l - x i⟫ = 0 := by
  rw [inner_sub_right, normal_eq hi, normal_eq hl, sub_self]

/-- The normal of a face is positive from the face to any other vertex. -/
theorem OrientedFaces.inner_normal_pos (h : OrientedFaces k x) (hf : f ∈ faces k) {i l : Fin 7}
    (hi : i ∈ support f) (hl : l ∉ support f) : 0 < ⟪normal x f, x l - x i⟫ := by
  simp only [support, mem_insert, mem_singleton, not_or] at hl
  have := h f hf l hl.1 hl.2.1 hl.2.2
  rw [det4, inner_sub_right] at this
  rw [inner_sub_right, normal_eq hi]
  exact this

theorem OrientedFaces.inner_normal_nonneg (h : OrientedFaces k x) (hf : f ∈ faces k) {i : Fin 7}
    (hi : i ∈ support f) (l : Fin 7) : 0 ≤ ⟪normal x f, x l - x i⟫ := by
  by_cases hl : l ∈ support f
  · exact (inner_normal_eq_zero hi hl).ge
  · exact (h.inner_normal_pos hf hi hl).le

/-- `P false` and `P true` are the two faces of type `30 + k` at the edge `ab`. -/
def EdgeFaces (k : Fin 5) (a b : Fin 7) (P : Bool → Fin 7 × Fin 7 × Fin 7) : Prop :=
  a ≠ b ∧ (∀ i, P i ∈ faces k ∧ a ∈ support (P i) ∧ b ∈ support (P i)) ∧
    ∀ l, l ∈ support (P false) → l ∈ support (P true) → l = a ∨ l = b

instance (a b : Fin 7) (P : Bool → Fin 7 × Fin 7 × Fin 7) : Decidable (EdgeFaces k a b P) := by
  unfold EdgeFaces; infer_instance

private theorem edge_plane (h : OrientedFaces k x) {a b : Fin 7} {P : Bool → Fin 7 × Fin 7 × Fin 7}
    (hP : EdgeFaces k a b P) {p : ℝ³} (hp : Between (fun i => normal x (P i)) p) :
    ⟪p, x b - x a⟫ = 0 ∧ ∀ v ∈ univ.image x, v ≠ x a → v ≠ x b → 0 < ⟪p, v - x a⟫ := by
  refine ⟨(hp _).1 fun i => inner_normal_eq_zero (hP.2.1 i).2.1 (hP.2.1 i).2.2, fun v hv ha hb => ?_⟩
  obtain ⟨l, -, rfl⟩ := mem_image.1 hv
  refine (hp _).2 (fun i => h.inner_normal_nonneg (hP.2.1 i).1 (hP.2.1 i).2.1 l) ?_
  by_contra hno
  push Not at hno
  have hl : ∀ i, l ∈ support (P i) := fun i => by
    by_contra hl
    exact (hno i).not_gt (h.inner_normal_pos (hP.2.1 i).1 (hP.2.1 i).2.1 hl)
  rcases hP.2.2 l (hl _) (hl _) with rfl | rfl
  · exact ha rfl
  · exact hb rfl

/-- **A triangle of edges that is not a shadow has one sign.** Let `P`, `Q`, `R` be the pairs of faces at
the edges `ab`, `bc`, `ca`. If the solid has no triangular shadow and the determinant of the normals is
positive for one choice of a face at each edge, then it is nonnegative for all eight. -/
theorem OrientedFaces.nonneg_corners (h : OrientedFaces k x)
    (hno : ¬ HasTriangularShadow (univ.image x)) (a b c : Fin 7)
    {P Q R : Bool → Fin 7 × Fin 7 × Fin 7} (hP : EdgeFaces k a b P) (hQ : EdgeFaces k b c Q)
    (hR : EdgeFaces k c a R) {i j l : Bool}
    (hpos : 0 < det3 (normal x (P i)) (normal x (Q j)) (normal x (R l))) (i' j' l' : Bool) :
    0 ≤ det3 (normal x (P i')) (normal x (Q j')) (normal x (R l')) := by
  by_contra hn
  obtain ⟨p, q, r, hp, hq, hr, h0⟩ := exists_between_det3_eq_zero (fun i => normal x (P i))
    (fun i => normal x (Q i)) (fun i => normal x (R i)) hpos (not_le.1 hn)
  have inj : ∀ {a b : Fin 7} {P : Bool → Fin 7 × Fin 7 × Fin 7} (_ : EdgeFaces k a b P) (c : Fin 7),
      c ≠ a → c ≠ b → x c ≠ x a := by
    intro a b P hP c ca cb e
    have : ¬ ∀ i, c ∈ support (P i) := fun hc => by
      rcases hP.2.2 c (hc _) (hc _) with e | e
      · exact ca e
      · exact cb e
    push Not at this
    obtain ⟨i, hi⟩ := this
    have := h.inner_normal_pos (hP.2.1 i).1 (hP.2.1 i).2.1 hi
    rw [e, sub_self, inner_zero_right] at this
    exact this.false
  have hm : ∀ a, x a ∈ univ.image x := fun a => mem_image_of_mem x (mem_univ a)
  obtain ⟨p1, p2⟩ := edge_plane h hP hp
  obtain ⟨q1, q2⟩ := edge_plane h hQ hq
  obtain ⟨r1, r2⟩ := edge_plane h hR hr
  exact hno (hasTriangularShadow_of_planes (hm a) (hm b) (hm c)
    (inj hQ a hP.1 hR.1.symm) (inj hR b hQ.1 hP.1.symm) (inj hP c hR.1 hQ.1.symm)
    p1 q1 r1 p2 q2 r2 h0)

/-- **The common corners of two neighboring triangles.** Let `a b c d` be a tetrahedron whose faces `M = abd`
and `N = acd` are faces of the solid, and let `K` be the two faces of the solid at the edge `bc`. The
determinants of `M`, `N` with the two faces `K` are not both 0. -/
theorem OrientedFaces.exists_ne_zero (h : OrientedFaces k x) (a b c d : Fin 7)
    {M N : Fin 7 × Fin 7 × Fin 7} {K : Bool → Fin 7 × Fin 7 × Fin 7} (hK : EdgeFaces k b c K)
    (hM : M ∈ faces k ∧ a ∈ support M ∧ b ∈ support M ∧ d ∈ support M ∧ c ∉ support M)
    (hN : N ∈ faces k ∧ a ∈ support N ∧ c ∈ support N ∧ d ∈ support N ∧ b ∉ support N)
    (hy : ∃ y y', y ∈ support (K false) ∧ y ∉ support (K true) ∧ y' ∈ support (K true) ∧
      y' ∉ support (K false))
    (had : ∃ f ∈ faces k, a ∈ support f ∧ d ∉ support f) :
    ∃ i, det3 (normal x M) (normal x N) (normal x (K i)) ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨hM0, hMa, hMb, hMd, hMc⟩ := hM
  obtain ⟨hN0, hNa, hNc, hNd, hNb⟩ := hN
  have m0 := h.inner_normal_pos hM0 hMb hMc
  have n0 := h.inner_normal_pos hN0 hNc hNb
  have n1 : ⟪normal x N, x c - x b⟫ = -⟪normal x N, x b - x c⟫ := by
    rw [← inner_neg_right, neg_sub]
  have n2 : ⟪normal x N, x d - x b⟫ = -⟪normal x N, x b - x c⟫ := by
    have := inner_normal_eq_zero (x := x) hNc hNd
    simp only [inner_sub_right] at this ⊢
    linarith
  -- `d - a` is orthogonal to both faces at `bc`
  have hκ : ∀ i, ⟪normal x (K i), x d - x a⟫ = 0 := by
    intro i
    have g := det3_mul_det3 (normal x M) (normal x N) (normal x (K i)) (x c - x b) (x d - x a) (x d - x b)
    rw [hno i, inner_normal_eq_zero hMa hMd, inner_normal_eq_zero hMb hMd, inner_normal_eq_zero hNa hNd,
      n1, n2, inner_normal_eq_zero (hK.2.1 i).2.1 (hK.2.1 i).2.2, zero_mul] at g
    have : (⟪normal x M, x c - x b⟫ * ⟪normal x N, x b - x c⟫) * ⟪normal x (K i), x d - x a⟫ = 0 := by
      linear_combination -g
    exact (mul_eq_zero.1 this).resolve_left (mul_pos m0 n0).ne'
  -- the faces at `bc` and `M` have independent normals
  obtain ⟨y, y', hy0, hy1, hy0', hy1'⟩ := hy
  have a0 := h.inner_normal_pos (hK.2.1 false).1 (hK.2.1 false).2.1 hy1'
  have a1 := h.inner_normal_pos (hK.2.1 true).1 (hK.2.1 true).2.1 hy1
  have hD : det3 (normal x (K false)) (normal x (K true)) (normal x M) ≠ 0 := by
    intro h0
    have g := det3_mul_det3 (normal x (K false)) (normal x (K true)) (normal x M) (x c - x b)
      (x y - x b) (x y' - x b)
    rw [h0, inner_normal_eq_zero (hK.2.1 false).2.1 (hK.2.1 false).2.2,
      inner_normal_eq_zero (hK.2.1 true).2.1 (hK.2.1 true).2.2,
      inner_normal_eq_zero (hK.2.1 false).2.1 hy0, inner_normal_eq_zero (hK.2.1 true).2.1 hy0'] at g
    have := mul_pos (mul_pos a0 a1) m0
    linarith
  have e := eq_zero_of_inner3 hD (hκ false) (hκ true) (inner_normal_eq_zero hMa hMd)
  obtain ⟨f, hf, h1, h2⟩ := had
  have := h.inner_normal_pos hf h1 h2
  rw [e, inner_zero_right] at this
  exact this.false

/-- **The corner at a vertex of degree 3.** If `v` has the neighbors `a`, `b`, `c` only, the determinant of the
normals of the faces `vab`, `vbc`, `vca` has the sign of the tetrahedron `v a b c`. -/
theorem OrientedFaces.vertex_sign (h : OrientedFaces k x) (v a b c : Fin 7)
    {P Q R : Fin 7 × Fin 7 × Fin 7}
    (hP : P ∈ faces k ∧ v ∈ support P ∧ a ∈ support P ∧ b ∈ support P ∧ c ∉ support P)
    (hQ : Q ∈ faces k ∧ v ∈ support Q ∧ b ∈ support Q ∧ c ∈ support Q ∧ a ∉ support Q)
    (hR : R ∈ faces k ∧ v ∈ support R ∧ c ∈ support R ∧ a ∈ support R ∧ b ∉ support R) :
    0 < det3 (normal x P) (normal x Q) (normal x R) * det4 (x v) (x a) (x b) (x c) := by
  obtain ⟨p0, pv, pa, pb, pc⟩ := hP
  obtain ⟨q0, qv, qb, qc, qa⟩ := hQ
  obtain ⟨r0, rv, rc, ra, rb⟩ := hR
  have g := det3_mul_det3 (normal x P) (normal x Q) (normal x R) (x a - x v) (x b - x v) (x c - x v)
  rw [inner_normal_eq_zero pv pa, inner_normal_eq_zero pv pb, inner_normal_eq_zero qv qb,
    inner_normal_eq_zero qv qc, inner_normal_eq_zero rv rc, inner_normal_eq_zero rv ra] at g
  have := mul_pos (mul_pos (h.inner_normal_pos p0 pv pc) (h.inner_normal_pos q0 qv qa))
    (h.inner_normal_pos r0 rv rb)
  change 0 < _ * det3 (x a - x v) (x b - x v) (x c - x v)
  rw [g]
  linarith

end

end Simplicial

end
