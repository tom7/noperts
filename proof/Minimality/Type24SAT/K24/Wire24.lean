module

public import Minimality.Octahedron
public import Minimality.Type24SAT.K24.ParOffOB1
public import Minimality.Type29SAT.Mir

@[expose] public section

/-!
# Type 24: the class brackets

A type 24 configuration (facets `s0x_S24`) is sorted by the signs of the five class brackets `[1234] [1245] [1356] [1456]
[2456]` (`b1234 … b2456`), read in the orientation where the chirality bracket `[0126] = chi24 x` is negative (the mirror
image reverses all six signs: `cls24`, and `clsz24` with zeros allowed).  Here: the brackets, `chi24_ne` (the chirality
bracket never vanishes), two excluded sign pairs (`exclw_R1`, `exclw_RB`), the forced brackets `fne24`, and `mkFac24` (the
facet witnesses of the skeleton as an `S0xFac`).  Which classes are left after the SAT core is in `Wire24Res`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24
open Minimality Minimality.H21 Minimality.T24.SAT
open Minimality.H29.SAT (mir mir_sub mir_det3 mirFac)

/-- The chirality bracket `[0126]` (negative in the reference orientation of the classes). -/
noncomputable def chi24 (x : Fin 7 → ℝ³) : ℝ := det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0)
/-- Class bracket `[1234]`. -/
noncomputable def b1234 (x : Fin 7 → ℝ³) : ℝ := det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 1)
/-- Class bracket `[1245]`. -/
noncomputable def b1245 (x : Fin 7 → ℝ³) : ℝ := det3 (x 2 - x 1) (x 4 - x 1) (x 5 - x 1)
/-- Class bracket `[1356]`. -/
noncomputable def b1356 (x : Fin 7 → ℝ³) : ℝ := det3 (x 3 - x 1) (x 5 - x 1) (x 6 - x 1)
/-- Class bracket `[1456]`. -/
noncomputable def b1456 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)
/-- Class bracket `[2456]`. -/
noncomputable def b2456 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 2) (x 5 - x 2) (x 6 - x 2)

/-- `sg true r` is `0 < r` (letter `p`), `sg false r` is `r < 0` (letter `m`). -/
def sg : Bool → ℝ → Prop
  | true, r => 0 < r
  | false, r => r < 0

/-- The bracket class with letters `s0 … s4` (`true` = `p`): the reference orientation (`[0126] < 0`) with these signs,
or the mirror orientation with all six signs reversed. -/
def cls24 (x : Fin 7 → ℝ³) (s0 s1 s2 s3 s4 : Bool) : Prop :=
  (chi24 x < 0 ∧ sg s0 (b1234 x) ∧ sg s1 (b1245 x) ∧ sg s2 (b1356 x) ∧ sg s3 (b1456 x) ∧ sg s4 (b2456 x)) ∨
    (0 < chi24 x ∧ sg (!s0) (b1234 x) ∧ sg (!s1) (b1245 x) ∧ sg (!s2) (b1356 x) ∧ sg (!s3) (b1456 x) ∧
      sg (!s4) (b2456 x))

/-! ### Forced brackets, chirality and two sign relations -/

/-- A forced bracket: a facet's reference triple and a vertex off the facet, in the orientation `[0126] < 0`. -/
theorem forced24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hc : chi24 x < 0) (t : Fin 9) (v i j k : Fin 7) (s : ℝ)
    (hv : v ∉ s0x_S24 t) (hi : fA t = i) (hj : fB t = j) (hk : fC t = k) (hs : ((sig t.val : Int) : ℝ) = s) :
    0 < -s * det3 (x j - x i) (x k - x i) (x v - x i) := by
  subst hi hj hk hs; rw [← cv_ext]; exact cv_pos24 F hc t v hv

private theorem det3_mul_det3' (N₀ N₁ N₂ e₀ e₁ e₂ : ℝ³) :
    det3 N₀ N₁ N₂ * det3 e₀ e₁ e₂ =
      ⟪N₀, e₀⟫ * (⟪N₁, e₁⟫ * ⟪N₂, e₂⟫ - ⟪N₁, e₂⟫ * ⟪N₂, e₁⟫) -
      ⟪N₀, e₁⟫ * (⟪N₁, e₀⟫ * ⟪N₂, e₂⟫ - ⟪N₁, e₂⟫ * ⟪N₂, e₀⟫) +
      ⟪N₀, e₂⟫ * (⟪N₁, e₀⟫ * ⟪N₂, e₁⟫ - ⟪N₁, e₁⟫ * ⟪N₂, e₀⟫) := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The chirality bracket does not vanish: `x 6` is off the facet `012`, `x 2` off `016`, `x 1` off `025`. -/
theorem chi24_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : chi24 x ≠ 0 := by
  intro h0
  have key := det3_mul_det3' (F.N 0) (F.N 1) (F.N 2) (x 1 - x 0) (x 2 - x 0) (x 6 - x 0)
  have z : ∀ (t : Fin 9) (a b : Fin 7), a ∈ s0x_S24 t → b ∈ s0x_S24 t → ⟪F.N t, x a - x b⟫ = 0 := by
    intro t a b ha hb; rw [F.inner_sub, F.zero t a ha, F.zero t b hb, sub_zero]
  have n : ∀ (t : Fin 9) (a b : Fin 7), a ∉ s0x_S24 t → b ∈ s0x_S24 t → ⟪F.N t, x a - x b⟫ < 0 := by
    intro t a b ha hb; rw [F.inner_sub, F.zero t b hb, sub_zero]; exact F.neg t a ha
  have ha := n 0 6 0 (by decide) (by decide)
  have hb := n 1 2 0 (by decide) (by decide)
  have hc := n 2 1 0 (by decide) (by decide)
  rw [show det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0) = 0 from h0, mul_zero, z 0 1 0 (by decide) (by decide),
    z 0 2 0 (by decide) (by decide), z 1 1 0 (by decide) (by decide), z 1 6 0 (by decide) (by decide),
    z 2 2 0 (by decide) (by decide)] at key
  have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha hb) hc
  linarith

/-- A bracket of the mirror image is minus the bracket. -/
theorem mdet24 (a b c d : ℝ³) :
    det3 (mir b - mir a) (mir c - mir a) (mir d - mir a) = - det3 (b - a) (c - a) (d - a) := by
  rw [← mir_sub, ← mir_sub, ← mir_sub, mir_det3]

/-! ### Two excluded sign pairs

Three-term Grassmann-Plücker relations `[abcd][abef] - [abce][abdf] + [abcf][abde] = 0` whose brackets are class brackets or
brackets of a facet triple and a vertex off the facet (sign forced by convexity, `cv_pos24`).  One term is strictly signed by
the facets, so the class brackets may vanish. -/

/-- In the orientation `[0126] < 0`, not both `[1245] ≤ 0` and `[1234] ≤ 0`. -/
theorem exclw_R1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hc : chi24 x < 0) (h1 : b1245 x ≤ 0) (h0 : b1234 x ≤ 0) : False := by
  have aF0_3 : 0 < -1 * (det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0)) := by
    have h := forced24 F hc 0 3 0 1 2 (1) (by decide) (by decide) (by decide) (by decide) (by norm_num [sig, sigs])
    linarith
  have ab1245 : 0 ≤ -1 * (b1245 x) := by linarith
  have aF0_4 : 0 < -1 * (det3 (x 1 - x 0) (x 2 - x 0) (x 4 - x 0)) := by
    have h := forced24 F hc 0 4 0 1 2 (1) (by decide) (by decide) (by decide) (by decide) (by norm_num [sig, sigs])
    linarith
  have aF6_1 : 0 < -1 * (det3 (x 3 - x 2) (x 5 - x 2) (x 1 - x 2)) := by
    have h := forced24 F hc 6 1 2 3 5 (1) (by decide) (by decide) (by decide) (by decide) (by norm_num [sig, sigs])
    linarith
  have aF0_5 : 0 < -1 * (det3 (x 1 - x 0) (x 2 - x 0) (x 5 - x 0)) := by
    have h := forced24 F hc 0 5 0 1 2 (1) (by decide) (by decide) (by decide) (by decide) (by norm_num [sig, sigs])
    linarith
  have ab1234 : 0 ≤ -1 * (b1234 x) := by linarith
  have gp : (1) * (det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0)) * (b1245 x) + (1) * (det3 (x 1 - x 0) (x 2 - x 0) (x 4 - x 0)) * (det3 (x 3 - x 2) (x 5 - x 2) (x 1 - x 2)) + (1) * (det3 (x 1 - x 0) (x 2 - x 0) (x 5 - x 0)) * (b1234 x) = 0 := by
    simp only [b1234, b1245, det3_expand, PiLp.sub_apply]; ring
  linarith [mul_nonneg aF0_3.le ab1245, mul_pos aF0_4 aF6_1, mul_nonneg aF0_5.le ab1234]

/-- In the orientation `[0126] < 0`, not both `[1456] ≤ 0` and `0 ≤ [1356]`. -/
theorem exclw_RB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hc : chi24 x < 0) (h3 : b1456 x ≤ 0) (h2 : 0 ≤ b1356 x) : False := by
  have aF1_3 : 0 < 1 * (det3 (x 1 - x 0) (x 6 - x 0) (x 3 - x 0)) := by
    have h := forced24 F hc 1 3 0 1 6 (-1) (by decide) (by decide) (by decide) (by decide) (by norm_num [sig, sigs])
    linarith
  have ab1456 : 0 ≤ -1 * (b1456 x) := by linarith
  have aF1_4 : 0 < 1 * (det3 (x 1 - x 0) (x 6 - x 0) (x 4 - x 0)) := by
    have h := forced24 F hc 1 4 0 1 6 (-1) (by decide) (by decide) (by decide) (by decide) (by norm_num [sig, sigs])
    linarith
  have ab1356 : 0 ≤ 1 * (b1356 x) := by linarith
  have aF1_5 : 0 < 1 * (det3 (x 1 - x 0) (x 6 - x 0) (x 5 - x 0)) := by
    have h := forced24 F hc 1 5 0 1 6 (-1) (by decide) (by decide) (by decide) (by decide) (by norm_num [sig, sigs])
    linarith
  have aF8_1 : 0 < 1 * (det3 (x 4 - x 3) (x 6 - x 3) (x 1 - x 3)) := by
    have h := forced24 F hc 8 1 3 4 6 (-1) (by decide) (by decide) (by decide) (by decide) (by norm_num [sig, sigs])
    linarith
  have gp : (1) * (det3 (x 1 - x 0) (x 6 - x 0) (x 3 - x 0)) * (b1456 x) + (-1) * (det3 (x 1 - x 0) (x 6 - x 0) (x 4 - x 0)) * (b1356 x) + (-1) * (det3 (x 1 - x 0) (x 6 - x 0) (x 5 - x 0)) * (det3 (x 4 - x 3) (x 6 - x 3) (x 1 - x 3)) = 0 := by
    simp only [b1356, b1456, det3_expand, PiLp.sub_apply]; ring
  linarith [mul_nonneg aF1_3.le ab1456, mul_nonneg aF1_4.le ab1356, mul_pos aF1_5 aF8_1]

/-- The mirror image of `exclw_R1`. -/
theorem exclw_R1' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hc : 0 < chi24 x) (h1 : 0 ≤ b1245 x)
    (h0 : 0 ≤ b1234 x) : False :=
  exclw_R1 (mirFac F) (by show det3 _ _ _ < 0; rw [mdet24]; exact neg_neg_of_pos hc)
    (by show det3 _ _ _ ≤ 0; rw [mdet24]; exact neg_nonpos.mpr h1)
    (by show det3 _ _ _ ≤ 0; rw [mdet24]; exact neg_nonpos.mpr h0)

/-- The mirror image of `exclw_RB`. -/
theorem exclw_RB' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hc : 0 < chi24 x) (h3 : 0 ≤ b1456 x)
    (h2 : b1356 x ≤ 0) : False :=
  exclw_RB (mirFac F) (by show det3 _ _ _ < 0; rw [mdet24]; exact neg_neg_of_pos hc)
    (by show det3 _ _ _ ≤ 0; rw [mdet24]; exact neg_nonpos.mpr h3)
    (by show 0 ≤ det3 _ _ _; rw [mdet24]; exact neg_nonneg.mpr h2)

/-- Letter of a bracket in a class with possible zeros: `some true` = `p`, `some false` = `m`, `none` = `z` (the
bracket is `0`). -/
def sgz : Option Bool → ℝ → Prop
  | some b, r => sg b r
  | none, r => r = 0

/-- Reversing the orientation reverses `p`/`m` and keeps `z`. -/
def flipz : Option Bool → Option Bool
  | some b => some (!b)
  | none => none

/-- The class with letters `s0 … s4` (`z` allowed) in the reference orientation `[0126] < 0`, or its mirror. -/
def clsz24 (x : Fin 7 → ℝ³) (s0 s1 s2 s3 s4 : Option Bool) : Prop :=
  (chi24 x < 0 ∧ sgz s0 (b1234 x) ∧ sgz s1 (b1245 x) ∧ sgz s2 (b1356 x) ∧ sgz s3 (b1456 x) ∧ sgz s4 (b2456 x)) ∨
    (0 < chi24 x ∧ sgz (flipz s0) (b1234 x) ∧ sgz (flipz s1) (b1245 x) ∧ sgz (flipz s2) (b1356 x) ∧
      sgz (flipz s3) (b1456 x) ∧ sgz (flipz s4) (b2456 x))

/-- The bracket of four vertices, `[a b c d]`. -/
@[reducible] noncomputable def Bk (x : Fin 7 → ℝ³) (a b c d : Fin 7) : ℝ := det3 (x b - x a) (x c - x a) (x d - x a)

/-- A forced bracket (a facet's reference triple and a vertex off it) is nonzero, in either orientation. -/
theorem fne24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v i j k : Fin 7)
    (hv : v ∉ s0x_S24 t) (hi : fA t = i) (hj : fB t = j) (hk : fC t = k) : Bk x i j k v ≠ 0 := by
  intro h
  rcases lt_or_gt_of_ne (chi24_ne F) with hc | hc
  · have := forced24 F hc t v i j k _ hv hi hj hk rfl
    rw [show det3 (x j - x i) (x k - x i) (x v - x i) = 0 from h, mul_zero] at this
    exact lt_irrefl _ this
  · have := forced24 (mirFac F) (by show det3 _ _ _ < 0; rw [mdet24]; exact neg_neg_of_pos hc) t v i j k _ hv hi hj hk rfl
    have h' : det3 (mir (x j) - mir (x i)) (mir (x k) - mir (x i)) (mir (x v) - mir (x i)) = 0 := by
      rw [mdet24]; rw [show det3 (x j - x i) (x k - x i) (x v - x i) = 0 from h, neg_zero]
    rw [show det3 ((fun i => mir (x i)) j - (fun i => mir (x i)) i) ((fun i => mir (x i)) k - (fun i => mir (x i)) i)
      ((fun i => mir (x i)) v - (fun i => mir (x i)) i) = 0 from h', mul_zero] at this
    exact lt_irrefl _ this

/-- The nine facets of type 24 as an `S0xFac` from affine witnesses. -/
noncomputable def mkFac24 {x : Fin 7 → ℝ³} (fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ)
    (h : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)) :
    S0xFac 9 s0x_S24 x where
  f t := fs t
  N t := Classical.choose (exists_normal_of_affine (fs t))
  hN t := Classical.choose_spec (exists_normal_of_affine (fs t))
  zero t i hi := (h t i).1 hi
  neg t i hi := (h t i).2 hi

end Minimality.T24
