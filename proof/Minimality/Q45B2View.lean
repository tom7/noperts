module

public import Minimality.Q45J0Tilt
public import Minimality.Sym24Transport
public import Minimality.EdgeViewLink

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.LexCell Minimality.T24.SAT

/-!
# The B2 / C2 corner-tie view: in the face plane of `0345`, across edge `3 4` (job OSPEC6)

nopert229 notes/OPENSPECIAL-STRATEGY.md.  On the corner tie `T-B2` (`K+`, `1 < s`, `h6hi`, not `HlexB2`, so
`z2 = z5 = z6` at `e34 = x 3 - x 4`) the corner cell `B2` (view `-e34 - ε e5`) fails.  The view turned by 90 degrees
inside the face plane does not: `bB2 F = ⟪N8, N3⟫ N3 - |N3|² N8` is orthogonal to `N3` and to `e34` (both `N3` and
`N8` are), so it lies in the face plane, perpendicular to the edge `3 4`, pointing into the face (`⟪x 0 - x 3, bB2⟫ =
-|N3|² f8(x 0) > 0`); it is `-M34` of ospec5 cscan up to a positive factor.  The 3-level lex view `(bB2, +N3, -e4)`
tilts the face `0345` up (`b2_up3`), keeps the facet `346` down (`b2_dn8`: `⟪N8, bB2⟫ = -|bB2|² / |N3|²`), and its
rim is `0 1 6 3 4` (facets `5`, `7` up) or `0 1 2 3 4` (facets `5`, `7` down, `6` up): `B2ViewOK` asks for the
remaining facet signs and `RobUniLex` of that rim; `lexAny_of_b2View` turns it into a lex cell.  No hypothesis of the
B2 branch is used.  The mirror `π = (2 6)(4 5)` (`Sym24Transport.lean`) maps the corner tie `T-C2` onto `T-B2`;
`lexAny_of_b2View_sym` is the C2 form.

Image-plane form (`b2ViewOK_of_image`, every facet sign derived): projecting along `bB2` is projecting onto the
plane of `e34` and `N3`, image coordinates `y = ⟪·, e34⟫` and `f3` (`image_det_pair`, `b2_image`: the sign of `det3
a v bB2 * det3 a v' bB2` is that of the 2D cross products `imI`). Two facets through an edge have equal signs at a
view if their third vertices project to opposite sides of the projected edge, opposite signs if to the same side
(`facet_pair_sign`, generic `S0xFac`). From the known facets `3` (up) and `346` (down): `046` down if `y0 < y4`
(face angle at `4` obtuse, `b2_dn4_of_obtuse`), `235` up if `y5 < y3` (`b2_up6_of_acute`), `016` down if `1`, `4`
lie on opposite sides of the image line `0 6` (`b2_dn1`), `012` up if `2`, `6` lie on one side of the image line `0
1` (`b2_up0`); on the tie `y2 = y5 = y6`, `236` up if `f3(x 6) < f3(x 2)` (down if `>`) (`b2_sign7`) and `126` has
the sign of `236` if `y1 < y6` (`b2_flip57`). So the two facet patterns are the two signs of the S3 function `f3(x
2) - f3(x 6)` and `B2ImageOK` asks for image-plane positions plus `RobUniLex` of the selected rim. The depth is `⟪x,
bB2⟫ = ⟪N8, N3⟫ f3 - |N3|² f8` (+ const): on the face the edge `3 4` is lowest (`b2_face_low`).
-/

namespace Minimality.T24.Q45

variable {x : Fin 7 → ℝ³}

/-- The B2 view: in the face plane of `0345`, perpendicular to the edge `3 4`, pointing into the face. -/
noncomputable def bB2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  ⟪F.N 8, F.N 3⟫ • F.N 3 - ⟪F.N 3, F.N 3⟫ • F.N 8

/-- Rim `0 1 6 3 4` (facets `0 3 5 7` up, `1 4 8` down). -/
def rimB2A : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 4]
def UB2A : Finset (Fin 9) := {0, 3, 5, 7}
def DnB2A : Finset (Fin 9) := {1, 4, 8}
/-- Rim `0 1 2 3 4` (facets `0 3 6` up, `1 4 5 7 8` down). -/
def rimB2B : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def UB2B : Finset (Fin 9) := {0, 3, 6}
def DnB2B : Finset (Fin 9) := {1, 4, 5, 7, 8}

private theorem rimB2A_cyc : S0xCycUD s0x_S24 rimB2A UB2A DnB2A := by decide
theorem rimB2B_cyc : S0xCycUD s0x_S24 rimB2B UB2B DnB2B := by decide
private theorem rimB2A_inj : Function.Injective rimB2A := by decide
theorem rimB2B_inj : Function.Injective rimB2B := by decide

/-- Facet `t` is up in the lex view `(bB2, N3, -e4)`. -/
def B2Up {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : Prop :=
  LexPos3 ⟪F.N t, bB2 F⟫ ⟪F.N t, F.N 3⟫ ⟪F.N t, -(x 4 - x 0)⟫
/-- Facet `t` is down in the lex view `(bB2, N3, -e4)`. -/
def B2Dn {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : Prop :=
  LexPos3 (-⟪F.N t, bB2 F⟫) (-⟪F.N t, F.N 3⟫) (-⟪F.N t, -(x 4 - x 0)⟫)

/-- Lex depth triples of a rim in the view `(bB2, N3, -e4)`. -/
noncomputable def b2Z {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (c : ZMod 5 → Fin 7) : ZMod 5 → ℝ × ℝ × ℝ :=
  fun i => (⟪x (c i), bB2 F⟫, ⟪x (c i), F.N 3⟫, ⟪x (c i), -(x 4 - x 0)⟫)

/-- **The B2 view condition**: rim `0 1 6 3 4` with facets `0 5 7` up, `1 4` down, or rim `0 1 2 3 4` with facets
`0 6` up, `1 4 5 7` down, and the rim `RobUniLex` in the lex order `(bB2, N3, -e4)` (facets `3`, `8`: automatic). -/
def B2ViewOK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (B2Up F 0 ∧ B2Dn F 1 ∧ B2Dn F 4 ∧ B2Up F 5 ∧ B2Up F 7 ∧ RobUniLex (b2Z F rimB2A)) ∨
    (B2Up F 0 ∧ B2Dn F 1 ∧ B2Dn F 4 ∧ B2Dn F 5 ∧ B2Up F 6 ∧ B2Dn F 7 ∧ RobUniLex (b2Z F rimB2B))

theorem inner_N3_bB2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, bB2 F⟫ = 0 := by
  simp only [bB2, inner_sub_right, real_inner_smul_right]; rw [real_inner_comm (F.N 3) (F.N 8)]; ring

/-- `bB2` points into the face from the edge `3 4`: `⟪x 0 - x 3, bB2⟫ = -|N3|² f8(x 0) > 0`. -/
private theorem inner_x03_bB2 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 0 - x 3, bB2 F⟫ := by
  have h3 : ⟪F.N 3, x 0 - x 3⟫ = 0 := by
    rw [F.inner_sub 3 0 3, F.zero 3 0 (by decide), F.zero 3 3 (by decide)]; ring
  have h8 : ⟪F.N 8, x 0 - x 3⟫ = F.f 8 (x 0) := by
    rw [F.inner_sub 8 0 3, F.zero 8 3 (by decide)]; ring
  have hf8 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have hNN : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (n3_ne_zero F)
  have h3' : ⟪x 0 - x 3, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact h3
  have h8' : ⟪x 0 - x 3, F.N 8⟫ = F.f 8 (x 0) := by rw [real_inner_comm]; exact h8
  simp only [bB2, inner_sub_right, real_inner_smul_right]
  rw [h3', h8']
  nlinarith

theorem bB2_ne_zero (F : S0xFac 9 s0x_S24 x) : bB2 F ≠ 0 := by
  intro h; have := inner_x03_bB2 F; rw [h, inner_zero_right] at this; exact lt_irrefl _ this

/-- The face `0345` is up in the lex view (decided by `d1 = N3`). -/
private theorem b2_up3 (F : S0xFac 9 s0x_S24 x) : B2Up F 3 :=
  Or.inr ⟨inner_N3_bB2 F, Or.inl (real_inner_self_pos.mpr (n3_ne_zero F))⟩

/-- The facet `346` is down: `|N3|² ⟪N8, bB2⟫ = -|bB2|²`. -/
private theorem b2_dn8 (F : S0xFac 9 s0x_S24 x) : B2Dn F 8 := by
  have hNN : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (n3_ne_zero F)
  have hbb : 0 < ⟪bB2 F, bB2 F⟫ := real_inner_self_pos.mpr (bB2_ne_zero F)
  have e := inner_sub_left (𝕜 := ℝ) (⟪F.N 8, F.N 3⟫ • F.N 3) (⟪F.N 3, F.N 3⟫ • F.N 8) (bB2 F)
  rw [real_inner_smul_left, real_inner_smul_left, inner_N3_bB2 F] at e
  change ⟪bB2 F, bB2 F⟫ = _ at e
  left
  nlinarith

/-- Gram decomposition of `⟪N, w⟫` along `u`, `v`, `u × v` (a polynomial identity in `ℝ³`). -/
theorem gram_decomp (u v w N : ℝ³) :
    (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) * ⟪N, w⟫ =
      (⟪v, v⟫ * ⟪w, u⟫ - ⟪u, v⟫ * ⟪w, v⟫) * ⟪N, u⟫ + (⟪u, u⟫ * ⟪w, v⟫ - ⟪u, v⟫ * ⟪w, u⟫) * ⟪N, v⟫ +
        det3 u v w * det3 u v N := by
  have e : ∀ a b : ℝ³, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  simp only [e, det3_expand]; ring

/-- **In-plane sign of a side facet.**  `w`, `u`, `v` coplanar, `N ⊥ u`, `w ⊥ v`: the sign of `⟪N, w⟫` is that of
`-⟪u, v⟫ ⟪w, u⟫ ⟪N, v⟫` (in the plane, `w` lies on the side of the line `u` given by the angle between `u` and
`v`). -/
theorem sign_side (u v w N : ℝ³) (hNu : ⟪N, u⟫ = 0) (hwv : ⟪w, v⟫ = 0) (hdet : det3 u v w = 0) :
    (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) * ⟪N, w⟫ = -(⟪u, v⟫ * ⟪w, u⟫ * ⟪N, v⟫) := by
  rw [gram_decomp, hNu, hwv, hdet]; ring

private theorem gram_nonneg (u v : ℝ³) : 0 ≤ ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  have := real_inner_mul_inner_self_le u v; nlinarith

/-- `bB2` is in the face plane: coplanar with any two face-plane vectors. -/
private theorem det_bB2 (F : S0xFac 9 s0x_S24 x) {u v : ℝ³} (hu : ⟪F.N 3, u⟫ = 0) (hv : ⟪F.N 3, v⟫ = 0) :
    det3 u v (bB2 F) = 0 := by
  have h := det_perp' u v (bB2 F) (F.N 3) hu hv
  rw [inner_N3_bB2, mul_zero] at h
  have hNN : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (n3_ne_zero F)
  exact (mul_eq_zero.mp h).resolve_right hNN.ne'

theorem inner_bB2_face (F : S0xFac 9 s0x_S24 x) (p q : Fin 7) (hp : p ∈ s0x_S24 3) (hq : q ∈ s0x_S24 3) :
    ⟪bB2 F, x p - x q⟫ = -(⟪F.N 3, F.N 3⟫ * (F.f 8 (x p) - F.f 8 (x q))) := by
  have h3 : ⟪x p - x q, F.N 3⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 3 p q, F.zero 3 p hp, F.zero 3 q hq]; ring
  have h8 : ⟪x p - x q, F.N 8⟫ = F.f 8 (x p) - F.f 8 (x q) := by rw [real_inner_comm, F.inner_sub 8 p q]
  rw [real_inner_comm]; simp only [bB2, inner_sub_right, real_inner_smul_right]; rw [h3, h8]; ring

theorem n3_perp_face (F : S0xFac 9 s0x_S24 x) (p q : Fin 7) (hp : p ∈ s0x_S24 3) (hq : q ∈ s0x_S24 3) :
    ⟪F.N 3, x p - x q⟫ = 0 := by
  rw [F.inner_sub 3 p q, F.zero 3 p hp, F.zero 3 q hq]; ring

/-- **Facet `046` is down at `bB2` if the face angle of `0345` at `4` is obtuse.** -/
theorem b2_dn4_of_obtuse (F : S0xFac 9 s0x_S24 x) (h : ⟪x 0 - x 4, x 3 - x 4⟫ < 0) : ⟪F.N 4, bB2 F⟫ < 0 := by
  have hNu : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub 4 0 4, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  have hNv : ⟪F.N 4, x 3 - x 4⟫ = F.f 4 (x 3) := by rw [F.inner_sub 4 3 4, F.zero 4 4 (by decide)]; ring
  have hf : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have hwv : ⟪bB2 F, x 3 - x 4⟫ = 0 := by
    rw [inner_bB2_face F 3 4 (by decide) (by decide), F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
  have hwu : 0 < ⟪bB2 F, x 0 - x 4⟫ := by
    rw [inner_bB2_face F 0 4 (by decide) (by decide), F.zero 8 4 (by decide)]
    have := F.neg 8 0 (by decide); have hNN : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (n3_ne_zero F)
    nlinarith
  have hd := det_bB2 F (n3_perp_face F 0 4 (by decide) (by decide)) (n3_perp_face F 3 4 (by decide) (by decide))
  have key := sign_side _ _ _ _ hNu hwv hd
  have hG := gram_nonneg (x 0 - x 4) (x 3 - x 4)
  rw [hNv] at key
  by_contra hc
  have : 0 ≤ (⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ - ⟪x 0 - x 4, x 3 - x 4⟫ ^ 2) * ⟪F.N 4, bB2 F⟫ :=
    mul_nonneg hG (not_lt.mp hc)
  have h2 : 0 < ⟪x 0 - x 4, x 3 - x 4⟫ * ⟪bB2 F, x 0 - x 4⟫ * F.f 4 (x 3) :=
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h hwu) hf
  linarith

/-- Gram positivity: `u ≠ 0`, `N ⊥ u`, `⟪N, v⟫ ≠ 0` (so `u`, `v` are independent). -/
theorem gram_pos (u v N : ℝ³) (hu : u ≠ 0) (hNu : ⟪N, u⟫ = 0) (hNv : ⟪N, v⟫ ≠ 0) :
    0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  have h := gram_decomp u v N N
  rw [hNu] at h
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu
  have hvv : 0 < ⟪N, v⟫ ^ 2 := by positivity
  have hG := gram_nonneg u v
  rcases hG.lt_or_eq with hG | hG
  · exact hG
  · exfalso
    rw [← hG, zero_mul] at h
    nlinarith [sq_nonneg (det3 u v N), mul_pos huu hvv]

/-- **The B2 view is a lex cell** (no hypothesis of the B2 branch). -/
theorem lexAny_of_b2View (F : S0xFac 9 s0x_S24 x) (h : B2ViewOK F) : Gen.LexAny F := by
  rcases h with ⟨h0, h1, h4, h5, h7, hR⟩ | ⟨h0, h1, h4, h5, h6, h7, hR⟩
  · refine ⟨5, inferInstance, rimB2A, UB2A, DnB2A, bB2 F, F.N 3, -(x 4 - x 0), by norm_num, rimB2A_inj,
      rimB2A_cyc, ?_, ?_, hR⟩
    · intro t ht
      simp only [UB2A, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [h0, b2_up3 F, h5, h7]
    · intro t ht
      simp only [DnB2A, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [h1, h4, b2_dn8 F]
  · refine ⟨5, inferInstance, rimB2B, UB2B, DnB2B, bB2 F, F.N 3, -(x 4 - x 0), by norm_num, rimB2B_inj,
      rimB2B_cyc, ?_, ?_, hR⟩
    · intro t ht
      simp only [UB2B, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [h0, b2_up3 F, h6]
    · intro t ht
      simp only [DnB2B, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [h1, h4, h5, h7, b2_dn8 F]

/-- **The C2 form** (mirror `π = (2 6)(4 5)`): the B2 view of the mirrored solid is a lex cell of `x`. -/
theorem lexAny_of_b2View_sym (F : S0xFac 9 s0x_S24 x) (h : B2ViewOK (Sym.sym24 F)) : Gen.LexAny F :=
  Sym.lexAny_sym F (lexAny_of_b2View (Sym.sym24 F) h)

end Minimality.T24.Q45
