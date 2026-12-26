module

public import MinimalityExtra
public import MinimalityExtra.Simplicial.Types
public import MinimalityExtra.EdgeShadow

/-!
# From the list of the faces to the orientations of the faces

`hasType_of_faces`: Each of the ten triangles of an octahedron with one cap is a face: an affine function is zero at its corners and negative at the other vertices. Then the triangles, in the order of
`Simplicial.faces 4`, have all other vertices on their positive side, or all of them have the other vertices on their negative side.

Why: All other vertices are on the same side of a face. Two faces with a common edge have the same sign, since the list goes along the edge in opposite directions.
-/

@[expose] public section

namespace MinimalityExtra.TypeOfFaces

open scoped RealInnerProductSpace
open Minimality Simplicial

/-- The faces of an octahedron with one cap, as in `IsCappedOctahedron`. -/
def capFaces : List (Finset (Fin 7)) :=
  [{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}]

theorem lin_sub (φ : ℝ³ →ᵃ[ℝ] ℝ) (y z : ℝ³) : φ.linear (y - z) = φ y - φ z := φ.linear_apply_vsub y z

/-- Three points are not on a line if an affine function is zero at two different ones and not at the third. -/
theorem cross_ne {a b c : ℝ³} (ψ : ℝ³ →ᵃ[ℝ] ℝ) (ha : ψ a < 0) (hb : ψ b = 0) (hc : ψ c = 0) (hbc : b ≠ c) : Minimality.cross (b - a) (c - a) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : ℝ³ => v 0) h
  have h1 := congrArg (fun v : ℝ³ => v 1) h
  have h2 := congrArg (fun v : ℝ³ => v 2) h
  simp [Minimality.cross] at h0 h1 h2
  have ip : ∀ u v : ℝ³, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := fun u v => by simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have e : ⟪b - a, b - a⟫ • (c - a) = ⟪b - a, c - a⟫ • (b - a) := by
    rw [ip, ip]
    ext i
    fin_cases i <;> simp
    · linear_combination (b 2 - a 2) * h1 - (b 1 - a 1) * h2
    · linear_combination (b 0 - a 0) * h2 - (b 2 - a 2) * h0
    · linear_combination (b 1 - a 1) * h0 - (b 0 - a 0) * h1
  have k := congrArg ψ.linear e
  simp only [map_smul, lin_sub, hb, hc, smul_eq_mul, zero_sub] at k
  have k' := mul_right_cancel₀ (neg_pos.2 ha).ne' k
  rw [k'] at e
  have ba : b - a ≠ 0 := by
    intro g
    have := sub_eq_zero.1 g
    rw [this] at hb; exact absurd hb ha.ne
  have p := real_inner_self_pos.2 ba
  rw [k'] at p
  have := smul_right_injective ℝ³ p.ne' e
  exact hbc (sub_left_injective this).symm

/-- The affine function of a plane is a multiple of the determinant. -/
theorem exists_factor {a b c : ℝ³} (φ : ℝ³ →ᵃ[ℝ] ℝ) (ha : φ a = 0) (hb : φ b = 0) (hc : φ c = 0) (h : Minimality.cross (b - a) (c - a) ≠ 0) :
    ∃ κ N : ℝ, 0 < N ∧ ∀ v, φ v * N = det4 a b c v * κ := by
  set M := Minimality.cross (b - a) (c - a) with hM
  have p := real_inner_self_pos.2 h
  refine ⟨φ.linear M, ⟪M, M⟫, p, fun v => ?_⟩
  have h3 : Minimality.det3 (b - a) (c - a) M ≠ 0 := by
    rw [Minimality.det3, ← hM]; exact p.ne'
  obtain ⟨α, β, γ, e⟩ := Minimality.EdgeShadow.exists_coords h3 (v - a)
  have e1 : det4 a b c v = γ * ⟪M, M⟫ := by
    rw [det4, ← hM, e, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hM, inner_cross_left, inner_cross_right]
    ring
  have e2 : φ v = γ * φ.linear M := by
    have k := congrArg φ.linear e
    simp only [map_add, map_smul, lin_sub, ha, hb, hc, smul_eq_mul] at k
    linarith
  rw [e1, e2]; ring

/-- All other vertices are on the positive side of the face, with the sign `ε`. -/
def Pos (ε : ℝ) (x : Fin 7 → ℝ³) (f : Fin 7 × Fin 7 × Fin 7) : Prop :=
  ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → 0 < ε * det4 (x f.1) (x f.2.1) (x f.2.2) (x l)

variable {x : Fin 7 → ℝ³}

theorem injective_of_faces (H : ∀ f ∈ capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) : Function.Injective x := by
  intro i j e
  by_contra hij
  obtain ⟨f, hf, h1, h2⟩ := (by decide : ∀ i j : Fin 7, i ≠ j → ∃ f ∈ capFaces, i ∈ f ∧ j ∉ f) i j hij
  obtain ⟨φ, hφ⟩ := H f hf
  have a := (hφ i).1 h1
  have b := (hφ j).2 h2
  rw [e] at a; linarith

set_option maxRecDepth 100000 in
theorem pos_or (H : ∀ f ∈ capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) :
    ∀ f ∈ faces 4, Pos 1 x f ∨ Pos (-1) x f := by
  intro f hf
  obtain ⟨g1, g2, n1, n2, n3⟩ := (by decide : ∀ f ∈ faces 4, ({f.1, f.2.1, f.2.2} : Finset (Fin 7)) ∈ capFaces ∧
    (∃ g ∈ capFaces, f.1 ∉ g ∧ f.2.1 ∈ g ∧ f.2.2 ∈ g) ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2) f hf
  obtain ⟨g, hg, m1, m2, m3⟩ := g2
  obtain ⟨φ, hφ⟩ := H _ g1
  obtain ⟨ψ, hψ⟩ := H g hg
  obtain ⟨κ, N, N0, hκ⟩ := exists_factor φ ((hφ f.1).1 (by simp)) ((hφ f.2.1).1 (by simp)) ((hφ f.2.2).1 (by simp))
    (cross_ne ψ ((hψ _).2 m1) ((hψ _).1 m2) ((hψ _).1 m3) ((injective_of_faces H).ne n1))
  have key : ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → det4 (x f.1) (x f.2.1) (x f.2.2) (x l) * κ < 0 := fun l h1 h2 h3 => by
    rw [← hκ]; exact mul_neg_of_neg_of_pos ((hφ l).2 (by simp [h1, h2, h3])) N0
  rcases le_or_gt κ 0 with g | g
  · left; intro l h1 h2 h3
    rw [one_mul]; by_contra hc
    exact absurd (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) g) (not_le.2 (key l h1 h2 h3))
  · right; intro l h1 h2 h3
    by_contra hc
    exact absurd (mul_nonneg (by linarith) g.le) (not_le.2 (key l h1 h2 h3))

/-- Two neighbors have the same sign. -/
theorem Pos.step {ε : ℝ} {f g : Fin 7 × Fin 7 × Fin 7} (hε : ε = 1 ∨ ε = -1) (hf : Pos ε x f) (hg : Pos 1 x g ∨ Pos (-1) x g) (l l' : Fin 7)
    (h : l ≠ f.1 ∧ l ≠ f.2.1 ∧ l ≠ f.2.2) (h' : l' ≠ g.1 ∧ l' ≠ g.2.1 ∧ l' ≠ g.2.2)
    (e : det4 (x f.1) (x f.2.1) (x f.2.2) (x l) = det4 (x g.1) (x g.2.1) (x g.2.2) (x l')) : Pos ε x g := by
  have a := hf l h.1 h.2.1 h.2.2
  rw [e] at a
  rcases hg with hg | hg <;> rcases hε with rfl | rfl
  · exact hg
  · have b := hg l' h'.1 h'.2.1 h'.2.2; linarith
  · have b := hg l' h'.1 h'.2.1 h'.2.2; linarith
  · exact hg

theorem det4_expand (a b c d : ℝ³) : det4 a b c d = ((b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1)) * (d 0 - a 0) +
    ((b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2)) * (d 1 - a 1) + ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * (d 2 - a 2) := by
  simp [det4, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

set_option maxRecDepth 100000 in
theorem pos_all (H : ∀ f ∈ faces 4, Pos 1 x f ∨ Pos (-1) x f) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h0 : Pos ε x (0, 6, 1)) : ∀ f ∈ faces 4, Pos ε x f := by
  have f1 : Pos ε x (1, 6, 2) := h0.step hε (H _ (by decide)) 2 0 (by decide) (by decide) (by simp only [det4_expand]; ring)
  have f2 : Pos ε x (0, 2, 6) := h0.step hε (H _ (by decide)) 2 1 (by decide) (by decide) (by simp only [det4_expand]; ring)
  have f3 : Pos ε x (0, 1, 5) := h0.step hε (H _ (by decide)) 5 6 (by decide) (by decide) (by simp only [det4_expand]; ring)
  have f4 : Pos ε x (1, 2, 3) := f1.step hε (H _ (by decide)) 3 6 (by decide) (by decide) (by simp only [det4_expand]; ring)
  have f5 : Pos ε x (0, 4, 2) := f2.step hε (H _ (by decide)) 4 6 (by decide) (by decide) (by simp only [det4_expand]; ring)
  have f6 : Pos ε x (0, 5, 4) := f3.step hε (H _ (by decide)) 4 1 (by decide) (by decide) (by simp only [det4_expand]; ring)
  have f7 : Pos ε x (1, 3, 5) := f3.step hε (H _ (by decide)) 3 0 (by decide) (by decide) (by simp only [det4_expand]; ring)
  have f8 : Pos ε x (2, 4, 3) := f4.step hε (H _ (by decide)) 4 1 (by decide) (by decide) (by simp only [det4_expand]; ring)
  have f9 : Pos ε x (3, 4, 5) := f7.step hε (H _ (by decide)) 4 1 (by decide) (by decide) (by simp only [det4_expand]; ring)
  intro f hf
  have : f = (0, 6, 1) ∨ f = (1, 6, 2) ∨ f = (0, 2, 6) ∨ f = (0, 1, 5) ∨ f = (1, 2, 3) ∨ f = (0, 4, 2) ∨ f = (0, 5, 4) ∨ f = (1, 3, 5) ∨ f = (2, 4, 3) ∨ f = (3, 4, 5) :=
    (by decide : ∀ f ∈ faces 4, f = (0, 6, 1) ∨ f = (1, 6, 2) ∨ f = (0, 2, 6) ∨ f = (0, 1, 5) ∨ f = (1, 2, 3) ∨ f = (0, 4, 2) ∨ f = (0, 5, 4) ∨
      f = (1, 3, 5) ∨ f = (2, 4, 3) ∨ f = (3, 4, 5)) f hf
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **The list of the faces determines the orientations**, up to a mirror image. -/
theorem hasType_of_faces (H : ∀ f ∈ capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) : HasType 4 x := by
  have P := pos_or H
  rcases P (0, 6, 1) (by decide) with h | h
  · left; intro f hf l h1 h2 h3
    have := pos_all P (Or.inl rfl) h f hf l h1 h2 h3
    rwa [one_mul] at this
  · right; intro f hf l h1 h2 h3
    have := pos_all P (Or.inr rfl) h f hf l h1 h2 h3
    refine this.trans_eq ?_
    simp only [det4_expand, PiLp.neg_apply]; ring

end MinimalityExtra.TypeOfFaces
