module

public import MinimalityExtra
public import MinimalityExtra.UnimodalOutline
public import MinimalityExtra.ThreefoldAcute

/-!
# The view along an edge between the two triangles

`cap x z p` has the apex `0`, the vertices `p 0`, `p 1`, `p 2` and the vertices `w k = z p k + x (p i + p j)`. Its faces, for `0 < z < x` and
`1 < 2 x + z`, are the triangles `0, p i, p j`, the triangles `p i, p j, w k`, the triangles `p i, w j, w k`, and `w 0, w 1, w 2`.
We look along the edge from `p 0` to `w 2`, that is along `u = (x - 1) p 0 + x p 1 + z p 2`. There is a view next to `u` that is unimodal, and so
the solid is locally Rupert, in two cases (`isLocallyRupert_cap_edge`):

* `1 ≤ x`;
* the opposite edge from `p 2` to `w 1` rises along `u`, that is `0 < ⟪w 1 - p 2, u⟫`.

All vectors are given by their coordinates in the basis `p`, and all faces by linear functions of these coordinates. So the signs do not depend on
the angles between the `p i`. Only the heights do, through one number `g`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ThreefoldEdge

open Robust ArcCap ThreefoldNear MinimalityExtra

/-! ## Coordinates in the basis of the three edges -/

/-- The dot product of two coordinate vectors. -/
def dt (f c : Fin 3 → ℝ) : ℝ := f 0 * c 0 + f 1 * c 1 + f 2 * c 2

theorem dt_mk (a b c d e f : ℝ) : dt ![a, b, c] ![d, e, f] = a * d + b * e + c * f := rfl

/-- The vector with the coordinates `c`. -/
noncomputable def comb (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) : ℝ³ := c 0 • p 0 + c 1 • p 1 + c 2 • p 2

/-- The normal vector of the planes on which the function `dt f` of the coordinates is constant. -/
noncomputable def dual (p : Fin 3 → ℝ³) (f : Fin 3 → ℝ) : ℝ³ :=
  f 0 • cross (p 1) (p 2) + f 1 • cross (p 2) (p 0) + f 2 • cross (p 0) (p 1)

/-- The coordinates of the vertices of `cap x z p`. -/
def cv (x z : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![z, x, x], ![x, z, x], ![x, x, z]]

theorem cv0 (x z : ℝ) : cv x z 0 = ![0, 0, 0] := rfl
theorem cv1 (x z : ℝ) : cv x z 1 = ![1, 0, 0] := rfl
theorem cv2 (x z : ℝ) : cv x z 2 = ![0, 1, 0] := rfl
theorem cv3 (x z : ℝ) : cv x z 3 = ![0, 0, 1] := rfl
theorem cv4 (x z : ℝ) : cv x z 4 = ![z, x, x] := rfl
theorem cv5 (x z : ℝ) : cv x z 5 = ![x, z, x] := rfl
theorem cv6 (x z : ℝ) : cv x z 6 = ![x, x, z] := rfl

theorem forall_seven {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ j, P j := by
  intro j; fin_cases j <;> assumption

theorem cap_eq_comb (x z : ℝ) (p : Fin 3 → ℝ³) : ∀ i, cap x z p i = comb p (cv x z i) := by
  apply forall_seven
  · change (0 : ℝ³) = (0 : ℝ) • p 0 + (0 : ℝ) • p 1 + (0 : ℝ) • p 2; module
  · change p 0 = (1 : ℝ) • p 0 + (0 : ℝ) • p 1 + (0 : ℝ) • p 2; module
  · change p 1 = (0 : ℝ) • p 0 + (1 : ℝ) • p 1 + (0 : ℝ) • p 2; module
  · change p 2 = (0 : ℝ) • p 0 + (0 : ℝ) • p 1 + (1 : ℝ) • p 2; module
  · rfl
  · rfl
  · rfl

theorem inner_dual_comb (p : Fin 3 → ℝ³) (f c : Fin 3 → ℝ) : ⟪dual p f, comb p c⟫ = det3 (p 0) (p 1) (p 2) * dt f c := by
  simp [inner3, dual, comb, det3, cross, dt]; ring

theorem det3_dual (p : Fin 3 → ℝ³) (f g : Fin 3 → ℝ) (w : ℝ³) :
    det3 (dual p f) (dual p g) w = det3 (p 0) (p 1) (p 2) * ⟪comb p ![f 1 * g 2 - f 2 * g 1, f 2 * g 0 - f 0 * g 2, f 0 * g 1 - f 1 * g 0], w⟫ := by
  simp [inner3, dual, comb, det3, cross]; ring

/-- The inner product of `comb p c` and `comb p d`, for unit vectors `p i` with the products `g`. -/
def ht (g : ℝ) (c d : Fin 3 → ℝ) : ℝ := (1 - g) * dt c d + g * ((c 0 + c 1 + c 2) * (d 0 + d 1 + d 2))

theorem inner_comb {g : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (c d : Fin 3 → ℝ) : ⟪comb p c, comb p d⟫ = ht g c d := by
  have E := hp.edges
  have h10 : ⟪p 1, p 0⟫ = g := by rw [real_inner_comm]; exact E.h01
  have h20 : ⟪p 2, p 0⟫ = g := by rw [real_inner_comm]; exact E.h02
  have h21 : ⟪p 2, p 1⟫ = g := by rw [real_inner_comm]; exact E.h12
  simp only [comb, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, E.h0, E.h1, E.h2, E.h01, E.h02, E.h12, h10, h20,
    h21, ht, dt]
  ring

/-! ## Edges of the solid and unimodality -/

/-- The linear function `f` has the value `κ` at the vertices in `I`, and is smaller at the others. -/
def Supp (x z : ℝ) (f : Fin 3 → ℝ) (κ : ℝ) (I : Finset (Fin 7)) : Prop :=
  ∀ j, j ∈ I ∧ dt f (cv x z j) = κ ∨ j ∉ I ∧ dt f (cv x z j) < κ

/-- The edge from `a` to `b` between two faces, with the outer normals `f` and `g`. The edge has the direction of `f × g`. -/
def IsEdge (x z : ℝ) (a b : Fin 7) (f g : Fin 3 → ℝ) : Prop :=
  (∃ l m : ℝ, 0 < l ∧ 0 < m ∧ m * (f 1 * g 2 - f 2 * g 1) = l * (cv x z b 0 - cv x z a 0) ∧
    m * (f 2 * g 0 - f 0 * g 2) = l * (cv x z b 1 - cv x z a 1) ∧ m * (f 0 * g 1 - f 1 * g 0) = l * (cv x z b 2 - cv x z a 2)) ∧
  a ≠ b ∧ ∀ j, dt f (cv x z j) ≤ dt f (cv x z a) ∧ dt g (cv x z j) ≤ dt g (cv x z a) ∧
    (dt f (cv x z j) = dt f (cv x z a) → dt g (cv x z j) = dt g (cv x z a) → j = a ∨ j = b)

theorem Supp.isEdge {x z κ κ' : ℝ} {a b : Fin 7} {f g : Fin 3 → ℝ} {I J : Finset (Fin 7)} (hf : Supp x z f κ I) (hg : Supp x z g κ' J)
    (h : a ≠ b ∧ a ∈ I ∧ a ∈ J ∧ ∀ j, j ∈ I → j ∈ J → j = a ∨ j = b)
    (hc : ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ m * (f 1 * g 2 - f 2 * g 1) = l * (cv x z b 0 - cv x z a 0) ∧
      m * (f 2 * g 0 - f 0 * g 2) = l * (cv x z b 1 - cv x z a 1) ∧ m * (f 0 * g 1 - f 1 * g 0) = l * (cv x z b 2 - cv x z a 2)) :
    IsEdge x z a b f g := by
  obtain ⟨hab, hI, hJ, hu⟩ := h
  have e1 : dt f (cv x z a) = κ := ((hf a).resolve_right fun h => h.1 hI).2
  have e2 : dt g (cv x z a) = κ' := ((hg a).resolve_right fun h => h.1 hJ).2
  refine ⟨hc, hab, fun j => ?_⟩
  rw [e1, e2]
  refine ⟨(hf j).elim (fun h => h.2.le) fun h => h.2.le, (hg j).elim (fun h => h.2.le) fun h => h.2.le, fun h1 h2 => ?_⟩
  exact hu j ((hf j).resolve_right fun h => h.2.ne h1).1 ((hg j).resolve_right fun h => h.2.ne h2).1

/-- At the view `u`, tilted a little toward `v`, the face with the normal `f` is visible and that with the normal `g` is hidden. -/
def Rim (u v f g : Fin 3 → ℝ) : Prop :=
  (0 < dt f u ∨ dt f u = 0 ∧ 0 < dt f v) ∧ (dt g u < 0 ∨ dt g u = 0 ∧ dt g v < 0)

/-- `unimodalOutlineNextToAViewIsLocallyRupert` in coordinates, for a basis of positive orientation. Only the neighbors `r 0`, `r 1` may be peaks. -/
theorem unimodal_outline {a : ℝ³} {s x z g : ℝ} {p : Fin 3 → ℝ³} (hs : 0 < s) (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2))
    (hcv : Function.Injective (cv x z)) (u v : Fin 3 → ℝ)
    {k : ℕ} (hk : 4 ≤ k) (r : ZMod k → Fin 7) (hinj : Function.Injective r) (F G : ZMod k → Fin 3 → ℝ)
    (hE : ∀ i, IsEdge x z (r i) (r (i + 1)) (F i) (G i)) (hR : ∀ i, Rim u v (F i) (G i)) (hu : ∃ i j, ht g (cv x z i) u < ht g (cv x z j) u)
    (hh : ∀ i, i ≠ 0 → i ≠ 1 → ht g (cv x z (r i)) u < ht g (cv x z (r (i - 1))) u ∨ ht g (cv x z (r i)) u < ht g (cv x z (r (i + 1))) u) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have e : ∀ f i j, ⟪dual p f, a + s • cap x z p i - (a + s • cap x z p j)⟫ =
      s * det3 (p 0) (p 1) (p 2) * (dt f (cv x z i) - dt f (cv x z j)) := by
    intro f i j
    rw [add_sub_add_left_eq_sub, ← smul_sub, real_inner_smul_right, inner_sub_right, cap_eq_comb, cap_eq_comb, inner_dual_comb,
      inner_dual_comb]
    ring
  have hsD : 0 < s * det3 (p 0) (p 1) (p 2) := mul_pos hs hD
  have cinj : ∀ i j, a + s • cap x z p i = a + s • cap x z p j → cv x z i = cv x z j := by
    intro i j h
    have h0 : ∀ f, dt f (cv x z i) = dt f (cv x z j) := fun f => by
      have := e f i j
      rw [h, sub_self, inner_zero_right] at this
      have := (mul_eq_zero.1 this.symm).resolve_left hsD.ne'
      linarith
    have h1 := h0 ![1, 0, 0]
    have h2 := h0 ![0, 1, 0]
    have h3 := h0 ![0, 0, 1]
    simp [dt] at h1 h2 h3
    ext m; fin_cases m <;> assumption
  have hv : ∀ i, ⟪a + s • cap x z p i, comb p u⟫ = ⟪a, comb p u⟫ + s * ht g (cv x z i) u := by
    intro i; rw [inner_add_left, real_inner_smul_left, cap_eq_comb, inner_comb hp]
  have hle : ∀ i j, ⟪a + s • cap x z p i, comb p u⟫ ≤ ⟪a + s • cap x z p j, comb p u⟫ → ht g (cv x z i) u ≤ ht g (cv x z j) u := by
    intro i j h
    rw [hv i, hv j] at h
    exact le_of_mul_le_mul_left (by linarith) hs
  have peak : ∀ i, ⟪a + s • cap x z p (r (i - 1)), comb p u⟫ ≤ ⟪a + s • cap x z p (r i), comb p u⟫ →
      ⟪a + s • cap x z p (r (i + 1)), comb p u⟫ ≤ ⟪a + s • cap x z p (r i), comb p u⟫ → i = 0 ∨ i = 1 := by
    intro i h1 h2
    by_contra! h
    rcases hh i h.1 h.2 with h3 | h3
    · exact absurd (hle _ _ h1) (not_le.2 h3)
    · exact absurd (hle _ _ h2) (not_le.2 h3)
  refine unimodalOutlineNextToAViewIsLocallyRupert _ (comb p u) (comb p v) k (fun i => a + s • cap x z p (r i)) (fun i => dual p (F i))
    (fun i => dual p (G i)) ?_ hk ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    obtain ⟨i, j, h1⟩ := hu
    rw [← inner_comb hp, ← inner_comb hp, h, inner_zero_right, inner_zero_right] at h1
    exact lt_irrefl _ h1
  · exact fun i j h => hinj (hcv (cinj _ _ h))
  · intro i
    obtain ⟨⟨l, m, hl, hm, c0, c1, c2⟩, hab, -⟩ := hE i
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_, ?_⟩
    · have : l * (dt (F i) (cv x z (r (i + 1))) - dt (F i) (cv x z (r i))) = 0 := by
        simp only [dt]; linear_combination -(F i 0) * c0 - F i 1 * c1 - F i 2 * c2
      rw [e, (mul_eq_zero.1 this).resolve_left hl.ne', mul_zero]
    · have : l * (dt (G i) (cv x z (r (i + 1))) - dt (G i) (cv x z (r i))) = 0 := by
        simp only [dt]; linear_combination -(G i 0) * c0 - G i 1 * c1 - G i 2 * c2
      rw [e, (mul_eq_zero.1 this).resolve_left hl.ne', mul_zero]
    · have hne : a + s • cap x z p (r (i + 1)) - (a + s • cap x z p (r i)) ≠ 0 := fun h =>
        hab (hcv (cinj _ _ (sub_eq_zero.1 h))).symm
      have h1 := real_inner_self_pos.2 hne
      set w := a + s • cap x z p (r (i + 1)) - (a + s • cap x z p (r i)) with hw
      have h2 : (s * m) • comb p ![F i 1 * G i 2 - F i 2 * G i 1, F i 2 * G i 0 - F i 0 * G i 2, F i 0 * G i 1 - F i 1 * G i 0] = l • w := by
        rw [hw, add_sub_add_left_eq_sub, ← smul_sub, cap_eq_comb, cap_eq_comb]
        have : ∀ c d : Fin 3 → ℝ, comb p c - comb p d = (c 0 - d 0) • p 0 + (c 1 - d 1) • p 1 + (c 2 - d 2) • p 2 := by
          intro c d; simp only [comb]; module
        rw [this, smul_comm l s, smul_add l, smul_add l, smul_smul l, smul_smul l, smul_smul l, ← c0, ← c1, ← c2]
        change (s * m) • ((F i 1 * G i 2 - F i 2 * G i 1) • p 0 + (F i 2 * G i 0 - F i 0 * G i 2) • p 1 +
          (F i 0 * G i 1 - F i 1 * G i 0) • p 2) = _
        module
      have h3 := congrArg (fun y => ⟪y, w⟫) h2
      simp only [real_inner_smul_left] at h3
      have h4 : 0 < s * m * ⟪comb p ![F i 1 * G i 2 - F i 2 * G i 1, F i 2 * G i 0 - F i 0 * G i 2, F i 0 * G i 1 - F i 1 * G i 0], w⟫ :=
        h3 ▸ mul_pos hl h1
      rw [det3_dual]
      exact mul_pos hD (pos_of_mul_pos_right h4 (mul_pos hs hm).le)
  · intro i w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨-, -, h⟩ := hE i
    obtain ⟨h1, h2, h3⟩ := h j
    rw [e, e]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos hsD.le (sub_nonpos.2 h1), mul_nonpos_of_nonneg_of_nonpos hsD.le (sub_nonpos.2 h2), fun h4 h5 => ?_⟩
    rcases h3 (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hsD.ne')) (sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hsD.ne')) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro i
    rw [inner_dual_comb, inner_dual_comb]
    exact (hR i).1.imp (mul_pos hD) fun h => ⟨by rw [h.1, mul_zero], mul_pos hD h.2⟩
  · intro i
    rw [inner_dual_comb, inner_dual_comb]
    exact (hR i).2.imp (mul_neg_of_pos_of_neg hD) fun h => ⟨by rw [h.1, mul_zero], mul_neg_of_pos_of_neg hD h.2⟩
  · intro i j h1 h2 h3 a1 a2 a3 a4
    rcases peak i a1 a2 with rfl | rfl <;> rcases peak j a3 a4 with rfl | rfl
    · exact h1 rfl
    · exact h2 (zero_add 1).symm
    · exact h3 (zero_add 1).symm
    · exact h1 rfl

/-! ## The faces -/

section Faces

variable {x z : ℝ}

theorem cv_injective (hz : 0 < z) (hzx : z < x) : Function.Injective (cv x z) := by
  have key : ∀ i j, cv x z i = cv x z j → i = j := by
    refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
      first
      | rfl
      | (exfalso
         have h0 := congrFun h 0
         have h1 := congrFun h 1
         have h2 := congrFun h 2
         simp only [cv0, cv1, cv2, cv3, cv4, cv5, cv6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
         linarith)
  exact fun i j => key i j

/-- Solves the seven cases of `Supp`. -/
local macro "supp" : tactic => `(tactic|
  (refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [cv0, cv1, cv2, cv3, cv4, cv5, cv6, dt_mk] <;>
    first
    | exact Or.inl ⟨by decide, by ring⟩
    | exact Or.inr ⟨by decide, by nlinarith⟩))

/-- The face `0, p 1, p 2`. -/
theorem suppA0 (hz : 0 < z) (hx : 0 < x) : Supp x z ![-1, 0, 0] 0 {0, 2, 3} := by supp
/-- The face `0, p 0, p 2`. -/
theorem suppA1 (hz : 0 < z) (hx : 0 < x) : Supp x z ![0, -1, 0] 0 {0, 1, 3} := by supp
/-- The face `0, p 0, p 1`. -/
theorem suppA2 (hz : 0 < z) (hx : 0 < x) : Supp x z ![0, 0, -1] 0 {0, 1, 2} := by supp
/-- The face `p 1, p 2, w 0`. -/
theorem suppT0 (hz : 0 < z) (hn : 0 < 2 * x + z - 1) (hm : 0 < (x - z) * (2 * x + z - 1)) : Supp x z ![1 - 2 * x, z, z] z {2, 3, 4} := by supp
/-- The face `p 0, p 2, w 1`. -/
theorem suppT1 (hz : 0 < z) (hn : 0 < 2 * x + z - 1) (hm : 0 < (x - z) * (2 * x + z - 1)) : Supp x z ![z, 1 - 2 * x, z] z {1, 3, 5} := by supp
/-- The face `p 0, p 1, w 2`. -/
theorem suppT2 (hz : 0 < z) (hn : 0 < 2 * x + z - 1) (hm : 0 < (x - z) * (2 * x + z - 1)) : Supp x z ![z, z, 1 - 2 * x] z {1, 2, 6} := by supp
/-- The face `p 0, w 1, w 2`. -/
theorem suppS0 (hz : 0 < z) (hx : 0 < x) (hn : 0 < 2 * x + z - 1) (hm : 0 < (x - z) * (2 * x + z - 1)) :
    Supp x z ![x + z, 1 - x, 1 - x] (x + z) {1, 5, 6} := by supp
/-- The face `p 1, w 0, w 2`. -/
theorem suppS1 (hz : 0 < z) (hx : 0 < x) (hn : 0 < 2 * x + z - 1) (hm : 0 < (x - z) * (2 * x + z - 1)) :
    Supp x z ![1 - x, x + z, 1 - x] (x + z) {2, 4, 6} := by supp
/-- The face `p 2, w 0, w 1`. -/
theorem suppS2 (hz : 0 < z) (hx : 0 < x) (hn : 0 < 2 * x + z - 1) (hm : 0 < (x - z) * (2 * x + z - 1)) :
    Supp x z ![1 - x, 1 - x, x + z] (x + z) {3, 4, 5} := by supp
/-- The face `w 0, w 1, w 2`. -/
theorem suppW (hz : 0 < z) (hx : 0 < x) (hn : 0 < 2 * x + z - 1) : Supp x z ![1, 1, 1] (2 * x + z) {4, 5, 6} := by supp

/-- The faces of the solid, as one hypothesis for the lemmas on edges. -/
structure Shape (x z : ℝ) : Prop where
  hz : 0 < z
  hzx : z < x
  hn : 0 < 2 * x + z - 1

namespace Shape

variable (H : Shape x z)
include H

theorem hx : 0 < x := H.hz.trans H.hzx
theorem hm : 0 < (x - z) * (2 * x + z - 1) := mul_pos (sub_pos.2 H.hzx) H.hn

/-- Checks that the edge has the direction of the cross product: the factors are given. -/
local macro "dir" l:term "," m:term "," h:term : tactic => `(tactic|
  (refine ⟨$l, $m, $h, ?_, ?_, ?_, ?_⟩
   · first | exact one_pos | exact sub_pos.2 (Shape.hzx (by assumption))
   all_goals
     simp only [cv0, cv1, cv2, cv3, cv4, cv5, cv6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
     ring))

theorem e62 : IsEdge x z 6 2 ![1 - x, x + z, 1 - x] ![z, z, 1 - 2 * x] :=
  (suppS1 H.hz H.hx H.hn H.hm).isEdge (suppT2 H.hz H.hn H.hm) (by decide) (by dir 2 * x + z - 1, 1, H.hn)
theorem e20 : IsEdge x z 2 0 ![-1, 0, 0] ![0, 0, -1] :=
  (suppA0 H.hz H.hx).isEdge (suppA2 H.hz H.hx) (by decide) (by dir 1, 1, one_pos)
theorem e03 : IsEdge x z 0 3 ![-1, 0, 0] ![0, -1, 0] :=
  (suppA0 H.hz H.hx).isEdge (suppA1 H.hz H.hx) (by decide) (by dir 1, 1, one_pos)
theorem e35 : IsEdge x z 3 5 ![1 - x, 1 - x, x + z] ![z, 1 - 2 * x, z] :=
  (suppS2 H.hz H.hx H.hn H.hm).isEdge (suppT1 H.hz H.hn H.hm) (by decide) (by dir 2 * x + z - 1, 1, H.hn)
theorem e56 : IsEdge x z 5 6 ![1, 1, 1] ![x + z, 1 - x, 1 - x] :=
  (suppW H.hz H.hx H.hn).isEdge (suppS0 H.hz H.hx H.hn H.hm) (by decide) (by dir 2 * x + z - 1, x - z, H.hn)
theorem e23 : IsEdge x z 2 3 ![1 - 2 * x, z, z] ![-1, 0, 0] :=
  (suppT0 H.hz H.hn H.hm).isEdge (suppA0 H.hz H.hx) (by decide) (by dir z, 1, H.hz)
theorem e12 : IsEdge x z 1 2 ![z, z, 1 - 2 * x] ![0, 0, -1] :=
  (suppT2 H.hz H.hn H.hm).isEdge (suppA2 H.hz H.hx) (by decide) (by dir z, 1, H.hz)
theorem e24 : IsEdge x z 2 4 ![1 - x, x + z, 1 - x] ![1 - 2 * x, z, z] :=
  (suppS1 H.hz H.hx H.hn H.hm).isEdge (suppT0 H.hz H.hn H.hm) (by decide) (by dir 2 * x + z - 1, 1, H.hn)
theorem e45 : IsEdge x z 4 5 ![1, 1, 1] ![1 - x, 1 - x, x + z] :=
  (suppW H.hz H.hx H.hn).isEdge (suppS2 H.hz H.hx H.hn H.hm) (by decide) (by dir 2 * x + z - 1, x - z, H.hn)
theorem e51 : IsEdge x z 5 1 ![x + z, 1 - x, 1 - x] ![z, 1 - 2 * x, z] :=
  (suppS0 H.hz H.hx H.hn H.hm).isEdge (suppT1 H.hz H.hn H.hm) (by decide) (by dir 2 * x + z - 1, 1, H.hn)
theorem e16 : IsEdge x z 1 6 ![x + z, 1 - x, 1 - x] ![z, z, 1 - 2 * x] :=
  (suppS0 H.hz H.hx H.hn H.hm).isEdge (suppT2 H.hz H.hn H.hm) (by decide) (by dir 2 * x + z - 1, 1, H.hn)

end Shape

end Faces

/-! ## The outlines next to the edge -/

section Outlines

variable {a : ℝ³} {s x z g : ℝ} {p : Fin 3 → ℝ³}

/-- `unimodal_outline` for an outline with four corners. -/
theorem unimodal_outline4 (hs : 0 < s) (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2)) (H : Shape x z) (u v : Fin 3 → ℝ)
    (r : Fin 4 → Fin 7) (hr : Function.Injective r) {f0 g0 f1 g1 f2 g2 f3 g3 : Fin 3 → ℝ}
    (e0 : IsEdge x z (r 0) (r 1) f0 g0) (e1 : IsEdge x z (r 1) (r 2) f1 g1) (e2 : IsEdge x z (r 2) (r 3) f2 g2)
    (e3 : IsEdge x z (r 3) (r 0) f3 g3) (r0 : Rim u v f0 g0) (r1 : Rim u v f1 g1) (r2 : Rim u v f2 g2) (r3 : Rim u v f3 g3)
    (h2 : ht g (cv x z (r 2)) u < ht g (cv x z (r 1)) u)
    (h3 : ht g (cv x z (r 3)) u < ht g (cv x z (r 2)) u ∨ ht g (cv x z (r 3)) u < ht g (cv x z (r 0)) u) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  refine unimodal_outline (k := 4) hs hp hD (cv_injective H.hz H.hzx) u v le_rfl r hr (![f0, f1, f2, f3] : Fin 4 → _) (![g0, g1, g2, g3] : Fin 4 → _)
    ?_ ?_ ⟨_, _, h2⟩ ?_
  · intro i; fin_cases i
    exacts [e0, e1, e2, e3]
  · intro i; fin_cases i
    exacts [r0, r1, r2, r3]
  · intro i i0 i1; fin_cases i
    exacts [absurd rfl i0, absurd rfl i1, Or.inl h2, h3]

/-- `unimodal_outline` for an outline with five corners. -/
theorem unimodal_outline5 (hs : 0 < s) (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2)) (H : Shape x z) (u v : Fin 3 → ℝ)
    (r : Fin 5 → Fin 7) (hr : Function.Injective r) {f0 g0 f1 g1 f2 g2 f3 g3 f4 g4 : Fin 3 → ℝ}
    (e0 : IsEdge x z (r 0) (r 1) f0 g0) (e1 : IsEdge x z (r 1) (r 2) f1 g1) (e2 : IsEdge x z (r 2) (r 3) f2 g2)
    (e3 : IsEdge x z (r 3) (r 4) f3 g3) (e4 : IsEdge x z (r 4) (r 0) f4 g4)
    (r0 : Rim u v f0 g0) (r1 : Rim u v f1 g1) (r2 : Rim u v f2 g2) (r3 : Rim u v f3 g3) (r4 : Rim u v f4 g4)
    (h2 : ht g (cv x z (r 2)) u < ht g (cv x z (r 1)) u)
    (h3 : ht g (cv x z (r 3)) u < ht g (cv x z (r 2)) u ∨ ht g (cv x z (r 3)) u < ht g (cv x z (r 4)) u)
    (h4 : ht g (cv x z (r 4)) u < ht g (cv x z (r 0)) u) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  refine unimodal_outline (k := 5) hs hp hD (cv_injective H.hz H.hzx) u v (by norm_num) r hr (![f0, f1, f2, f3, f4] : Fin 5 → _)
    (![g0, g1, g2, g3, g4] : Fin 5 → _) ?_ ?_ ⟨_, _, h2⟩ ?_
  · intro i; fin_cases i
    exacts [e0, e1, e2, e3, e4]
  · intro i; fin_cases i
    exacts [r0, r1, r2, r3, r4]
  · intro i i0 i1; fin_cases i
    exacts [absurd rfl i0, absurd rfl i1, Or.inl h2, h3, Or.inr h4]

/-- One sign of `Rim`: at `u`, or at `u` zero and at `v`. The bounds are products that are positive. -/
local macro "sgn" : tactic => `(tactic|
  (simp only [dt_mk]
   first
   | exact Or.inl (by nlinarith)
   | exact Or.inr ⟨by ring, by nlinarith⟩))

/-- Compares two heights. -/
local macro "hts" : tactic => `(tactic|
  simp only [ht, cv0, cv1, cv2, cv3, cv4, cv5, cv6, dt_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

/-- The opposite edge rises: the outline `w 2, p 1, 0, p 2, w 1`, where `p 0` is hidden behind `w 2`. -/
theorem of_rise (hs : 0 < s) (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2)) (H : Shape x z) (hg : g < 1) (hg' : 0 < 1 + 2 * g) (hx1 : x ≤ 1)
    (hE : 0 < (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have hz := H.hz
  have hx := H.hx
  have hn := H.hn
  have hm := H.hm
  have hd := sub_pos.2 H.hzx
  have hk : 0 < (z - x + 1) * (2 * x + z - 1) := mul_pos (by linarith) hn
  refine unimodal_outline5 hs hp hD H ![x - 1, x, z] ![-1, 0, 0] ![6, 2, 0, 3, 5] (by decide) H.e62 H.e20 H.e03 H.e35 H.e56
    ⟨by sgn, by sgn⟩ ⟨?_, by sgn⟩ ⟨?_, by sgn⟩ ⟨by sgn, by sgn⟩ ⟨by sgn, by sgn⟩ ?_ (Or.inr ?_) ?_
  · rcases hx1.lt_or_eq with h | rfl <;> sgn
  · rcases hx1.lt_or_eq with h | rfl <;> sgn
  · change ht g (cv x z 0) _ < ht g (cv x z 2) _
    hts
    -- linear in `g`, and positive at both ends of the interval
    linarith only [mul_pos hg' hn, mul_pos (sub_pos.2 hg) (by linarith : 0 < x - z + 1)]
  · change ht g (cv x z 3) _ < ht g (cv x z 5) _
    hts
    linarith only [hE]
  · change ht g (cv x z 5) _ < ht g (cv x z 6) _
    hts
    linarith only [mul_pos (sub_pos.2 hg) (mul_pos hd hd)]

/-- `1 < x ≤ z + 1`: the outline `w 2, p 1, p 2, w 1`, where `p 0` is hidden behind `w 2`. -/
theorem of_long (hs : 0 < s) (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2)) (H : Shape x z) (hg : g < 1) (hx1 : 1 < x) (h : x ≤ z + 1) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have hz := H.hz
  have hx := H.hx
  have hn := H.hn
  have hm := H.hm
  have hd := sub_pos.2 H.hzx
  refine unimodal_outline4 hs hp hD H ![x - 1, x, z] ![-1, 0, 0] ![6, 2, 3, 5] (by decide) H.e62 H.e23 H.e35 H.e56
    ⟨by sgn, by sgn⟩ ⟨?_, by sgn⟩ ⟨?_, by sgn⟩ ⟨by sgn, by sgn⟩ ?_ (Or.inr ?_)
  · rcases h.lt_or_eq with h | rfl
    · have hk : 0 < (z - x + 1) * (2 * x + z - 1) := mul_pos (by linarith) hn
      sgn
    · sgn
  · rcases h.lt_or_eq with h | rfl
    · have hk : 0 < (z - x + 1) * (2 * x + z - 1) := mul_pos (by linarith) hn
      sgn
    · sgn
  · change ht g (cv x z 3) _ < ht g (cv x z 2) _
    hts
    linarith only [mul_pos (sub_pos.2 hg) hd]
  · change ht g (cv x z 5) _ < ht g (cv x z 6) _
    hts
    linarith only [mul_pos (sub_pos.2 hg) (mul_pos hd hd)]

/-- `z + 1 < x`: the outline `p 1, w 0, w 1, p 0`, where `w 2` is hidden behind `p 0`. -/
theorem of_longer (hs : 0 < s) (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2)) (H : Shape x z) (hg : g < 1) (h : z + 1 < x) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have hz := H.hz
  have hx := H.hx
  have hn := H.hn
  have hm := H.hm
  have hd := sub_pos.2 H.hzx
  have hk : 0 < (x - z - 1) * (2 * x + z - 1) := mul_pos (by linarith) hn
  refine unimodal_outline4 hs hp hD H ![x - 1, x, z] ![1, 0, 0] ![2, 4, 5, 1] (by decide) H.e24 H.e45 H.e51 H.e12
    ⟨by sgn, by sgn⟩ ⟨by sgn, by sgn⟩ ⟨by sgn, by sgn⟩ ⟨by sgn, by sgn⟩ ?_ (Or.inr ?_)
  · change ht g (cv x z 5) _ < ht g (cv x z 4) _
    hts
    linarith only [mul_pos (sub_pos.2 hg) hd]
  · change ht g (cv x z 1) _ < ht g (cv x z 2) _
    hts
    linarith only [hg]

/-- `x = 1` and the opposite edge does not rise: the outline `w 2, p 1, p 2, w 1, p 0` of a view that is tilted away from `u`. The tilt makes the
opposite edge fall, also if it is level at `u`. -/
theorem of_one (hs : 0 < s) (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2)) (H : Shape 1 z) (hg' : 0 < 1 + 2 * g)
    (hE : (1 - g) * z + g * (1 + z) ^ 2 ≤ 0) : IsLocallyRupert (Finset.univ.image fun i => a + s • cap 1 z p i) := by
  have hz := H.hz
  have hz1 : 0 < 1 - z := sub_pos.2 H.hzx
  have hg0 : 0 < -g := by
    by_contra! h
    have h1 : 0 ≤ g := by linarith
    linarith only [hE, hz, mul_nonneg h1 (by positivity : 0 ≤ 1 + z + z ^ 2)]
  obtain ⟨d, hd⟩ : ∃ d, d = (1 - z) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨t, ht'⟩ : ∃ t, t = -g * z * d := ⟨_, rfl⟩
  have hzd := mul_pos hz hd0
  have ht0 : 0 < t := by rw [ht']; positivity
  have ht1 : 2 * t < z * d := by rw [ht']; nlinarith only [hg', hzd]
  have ht2 : 2 * t < z := by nlinarith only [hg', hz, hd, ht', ht0, ht1]
  have ht3 : z * t < t := by nlinarith only [hz1, ht0]
  have hzz := mul_pos hz hz1
  have hzd' : z * d < d := by nlinarith only [hz, hz1, hd]
  refine unimodal_outline5 hs hp hD H ![t, 1, z + d] 0 ![6, 2, 3, 5, 1] (by decide) H.e62 H.e23 H.e35 H.e51 H.e16
    ⟨Or.inl ?_, Or.inl ?_⟩ ⟨Or.inl ?_, Or.inl ?_⟩ ⟨Or.inl ?_, Or.inl ?_⟩ ⟨Or.inl ?_, Or.inl ?_⟩ ⟨Or.inl ?_, Or.inl ?_⟩ ?_ (Or.inl ?_) ?_
  any_goals
    simp only [dt_mk]
    nlinarith
  · change ht g (cv 1 z 3) _ < ht g (cv 1 z 2) _
    hts
    nlinarith only [hg', hE, hz, hz1, hd, ht', ht0, ht1, ht3]
  · change ht g (cv 1 z 5) _ < ht g (cv 1 z 3) _
    hts
    have h1 : t * (1 + g * z) + g * (1 + z) * d < 0 := by
      have : t * (1 + g * z) < t := by linarith only [mul_pos ht0 (mul_pos hg0 hz)]
      have : t < -g * d := by rw [ht']; nlinarith only [hE, hz, ht', ht3, hzd']
      nlinarith [mul_pos hg0 hzd]
    linarith only [hE, h1]
  · change ht g (cv 1 z 1) _ < ht g (cv 1 z 6) _
    hts
    have h1 : 0 ≤ (1 + 2 * g) * (z + (z + d)) := mul_nonneg hg'.le (by linarith)
    have h2 : 0 < (1 + 2 * g) * ((1 + z) * t) := mul_pos hg' (mul_pos (by linarith) ht0)
    linarith only [hd, ht0, ht1, ht3, hzd', h1, h2, mul_pos hz hz]

/-- The theorem below for a basis of positive orientation. -/
theorem of_pos (hs : 0 < s) (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2)) (H : Shape x z) (hg : g < 1) (hg' : 0 < 1 + 2 * g)
    (h : 1 ≤ x ∨ 0 < (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  rcases lt_or_ge 1 x with hx | hx
  · rcases le_or_gt x (z + 1) with h1 | h1
    · exact of_long hs hp hD H hg hx h1
    · exact of_longer hs hp hD H hg h1
  by_cases hE : 0 < (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2
  · exact of_rise hs hp hD H hg hg' hx hE
  · obtain rfl : x = 1 := le_antisymm hx (h.resolve_right hE)
    exact of_one hs hp hD H hg' (by linarith only [hE])

end Outlines

theorem det3_ne_zero_of_sym {g : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (hg : g < 1) (hg' : 0 < 1 + 2 * g) : det3 (p 0) (p 1) (p 2) ≠ 0 := by
  have E := hp.edges
  have h3 := sq_det3 (p 0) (p 1) (p 2)
  simp only [E.h0, E.h1, E.h2, E.h01, E.h02, E.h12] at h3
  have h4 : 0 < (1 - g) ^ 2 * (1 + 2 * g) := mul_pos (pow_pos (by linarith) 2) hg'
  have e : det3 (p 0) (p 1) (p 2) = Minimality.det3 (p 0) (p 1) (p 2) := by
    simp only [MinimalityExtra.det3, Minimality.det3_expand]
  rw [e]
  intro h0; rw [h0] at h3; linarith only [h3, h4]

end ThreefoldEdge

namespace ThreefoldNear

open ThreefoldEdge MinimalityExtra

/-- **The view along an edge between the two triangles.** If `1 ≤ x`, or if the edge from `p 2` to `w 1` rises along the edge from `p 0` to `w 2`,
then the solid is locally Rupert. The second number is `⟪w 1 - p 2, w 2 - p 0⟫`. The angles at the apex are arbitrary. -/
theorem isLocallyRupert_cap_edge {a : ℝ³} {s x z g : ℝ} {p : Fin 3 → ℝ³} (hs : 0 < s) (hp : Sym g p) (hg : g < 1) (hg' : 0 < 1 + 2 * g)
    (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z)
    (h : 1 ≤ x ∨ 0 < (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have H : Shape x z := ⟨hz, hzx, by linarith⟩
  rcases (det3_ne_zero_of_sym hp hg hg').lt_or_gt with hD | hD
  · -- exchange two of the edges
    have hD' : 0 < det3 ((p ∘ Equiv.swap (0 : Fin 3) 1) 0) ((p ∘ Equiv.swap (0 : Fin 3) 1) 1) ((p ∘ Equiv.swap (0 : Fin 3) 1) 2) := by
      change 0 < det3 (p 1) (p 0) (p 2)
      simp only [MinimalityExtra.det3] at hD ⊢
      linarith
    have := of_pos (a := a) hs (hp.perm (Equiv.swap (0 : Fin 3) 1)) hD' H hg hg' h
    convert this using 1
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := cap_perm' x z p (Equiv.swap (0 : Fin 3) 1) i
      exact ⟨j, by rw [hj]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := cap_perm x z p (Equiv.swap (0 : Fin 3) 1) i
      exact ⟨j, by rw [hj]⟩
  · exact of_pos hs hp hD H hg hg' h

end ThreefoldNear
