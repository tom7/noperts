module

public import MathlibSubset
public import Minimality.Type24OffOB1J0II2GL

/-!
# Type24OffOB1J0V53

J0 II2 S1b sliver CLOSED: view V53 = (x5 - x3, x6 - x5, N3), rim 0 5 2 6 4 (a135_V53); facets 0, 1, 4 by t <N_k, x5 - x3> = (t-1)(-f_k(x3)) + s(-f_k(x4)); facet 5 by D0 (-E) = (1-ga)(m + (t-1)(s-1)) Fa + (G m + al(t-1)) H5 (v53_fac5, Cramer bridge); rim from hV, hD, htb (x1-free).  Leaf j0close_S1bv needs no hB1, no not-OB1.  RISK-OFFOB1-1201 J0 REGIME II2 CLOSURE, PART 7.  TODO lint: two unused simp args in v53_rim.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

def v53L : Fin 3 → Lev := ![Lev.pair 5 3, Lev.pair 6 5, Lev.nrm 3 true]
def v53Rim : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]

private theorem v53_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) (h : ⟪x v, x 5 - x 3⟫ < ⟪x w, x 5 - x 3⟫) :
    LexLt3 (lexZ F v53L (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F v53L (![0, 0, 0] : Fin 3 → ℝ³) w) :=
  Or.inl (sub_pos.2 h)


/-- Facets through `x 0` (facets 0, 1, 4): `<N_k, x5 - x3> = ((t-1) (-f(x3)) + s (-f(x4))) / t > 0` (hd, metric-free). -/
private theorem v53_fac0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht1 : 1 < t) (k : Fin 9)
    (h0 : F.f k (x 0) = 0) (h3 : F.f k (x 3) < 0) (h4 : F.f k (x 4) ≤ 0) :
    0 < ⟪F.N k, x 5 - x 3⟫ := by
  have ht0 : 0 < t := by linarith
  have h' : t • (x 5 - x 0) = (x 3 - x 0) - s • (x 4 - x 0) := by rw [hd]; abel
  have h5 : x 5 - x 0 = (1 / t) • ((x 3 - x 0) - s • (x 4 - x 0)) := by
    rw [← h', smul_smul, one_div, inv_mul_cancel₀ ht0.ne', one_smul]
  have e : x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) := by abel
  have i3 : ⟪F.N k, x 3 - x 0⟫ = F.f k (x 3) := by rw [F.inner_sub, h0]; ring
  have i4 : ⟪F.N k, x 4 - x 0⟫ = F.f k (x 4) := by rw [F.inner_sub, h0]; ring
  rw [e, h5, inner_sub_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right, i3, i4]
  have : (1 / t) * (F.f k (x 3) - s * F.f k (x 4)) - F.f k (x 3) =
      ((t - 1) * (-F.f k (x 3)) + s * (-F.f k (x 4))) / t := by field_simp; ring
  rw [this]
  apply div_pos _ ht0
  linarith only [mul_pos (sub_pos.2 ht1) (neg_pos.2 h3), mul_nonneg hs.le (neg_nonneg.2 h4), ht1,
    h3, hs, h4]


/-- Facet 5 (`{1,2,6}`), pure real form: with `u = 1 - r`, `G = be + ga - 1`, `D0 = al - (s-1) G > 0` the identity
`D0 * (u (m be + (t-1) al) - (1-ga)(m q + (t-1) p)) = (1-ga)(m + (t-1)(s-1)) Fa + (G m + al (t-1)) H5`
(`Fa = G p - al (q + r - 1)` = facet 7 at x1, `H5 = (al - (s-1) be) u + (1-ga)((s-1) q - p)` = the `a5 >= 1` form). -/
private theorem v53_L5_real {p q r al be ga s t : ℝ} (hs1 : 1 < s) (ht1 : 1 < t) (hga : ga ≤ 1) (hbg : 1 < be + ga)
    (hD : (s + t - 1) * be < al)
    (hFa : 0 < (be + ga - 1) * p - al * (q + r - 1))
    (hH5 : 0 ≤ (al - (s - 1) * be) * (1 - r) + (1 - ga) * ((s - 1) * q - p)) :
    0 ≤ (1 - r) * ((s + t - 1) * be + (t - 1) * al) - (1 - ga) * ((s + t - 1) * q + (t - 1) * p) := by
  have hG : 0 < be + ga - 1 := by linarith
  have hD0 : 0 < al - (s - 1) * (be + ga - 1) := by nlinarith only [hga, hbg, hD, hs1, ht1]
  have key : (al - (s - 1) * (be + ga - 1)) *
      ((1 - r) * ((s + t - 1) * be + (t - 1) * al) - (1 - ga) * ((s + t - 1) * q + (t - 1) * p)) =
      (1 - ga) * ((s + t - 1) + (t - 1) * (s - 1)) * ((be + ga - 1) * p - al * (q + r - 1)) +
        ((be + ga - 1) * (s + t - 1) + al * (t - 1)) * ((al - (s - 1) * be) * (1 - r) + (1 - ga) * ((s - 1) * q - p)) := by
    ring
  have h1 : 0 ≤ (1 - ga) * ((s + t - 1) + (t - 1) * (s - 1)) * ((be + ga - 1) * p - al * (q + r - 1)) := by
    have : 0 ≤ 1 - ga := by linarith
    exact mul_nonneg (mul_nonneg this (by nlinarith only [hs1, ht1])) hFa.le
  have h2 : 0 ≤ ((be + ga - 1) * (s + t - 1) + al * (t - 1)) * ((al - (s - 1) * be) * (1 - r) + (1 - ga) * ((s - 1) * q - p)) := by
    apply mul_nonneg _ hH5
    have : 0 < al := by nlinarith only [hD0, hs1, hbg]
    nlinarith only [hbg, hs1, ht1, this]
  by_contra hc
  push Not at hc
  linarith only [mul_neg_of_pos_of_neg hD0 hc, h1, h2, hD0, hc]

/-- Rim of the view `(x5 - x3, x6 - x5, ...)`: `Z4 = Z6 < Z0 < Z5 < Z2` at level 1 (shape and metric only, no `x1`), `Z6 > Z4` at level 2.
From `hS : (t-1) B < (s+t-1)(s-1) A` (the S1 valley), `hD`, `htb`, `s, t > 1`. -/
private theorem v53_rim (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (ht1 : 1 < t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 < t * vmBe x)
    (hS : (t - 1) * vmB x < (s + t - 1) * (s - 1) * vmA x) :
    ⟪x 4, x 5 - x 3⟫ < ⟪x 0, x 5 - x 3⟫ ∧ ⟪x 0, x 5 - x 3⟫ < ⟪x 5, x 5 - x 3⟫ ∧
    ⟪x 5, x 5 - x 3⟫ < ⟪x 2, x 5 - x 3⟫ ∧ ⟪x 6, x 5 - x 3⟫ < ⟪x 2, x 5 - x 3⟫ ∧
    ⟪x 4, x 5 - x 3⟫ = ⟪x 6, x 5 - x 3⟫ ∧ ⟪x 4, x 6 - x 5⟫ < ⟪x 6, x 6 - x 5⟫ := by
  have ht0 : 0 < t := by linarith
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  have hba : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hbc
  have hw : x 5 - x 3 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t - 1) • (x 3 - x 4) := by
    have := jc_x5 (x := x) ht0 hd
    linear_combination (norm := module) this
  have h5 := jc_x5 (x := x) ht0 hd
  have h2 := jc_x2 F hRA hd
  have hAA : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hCC : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have d := fun (v : Fin 7) (w : ℝ³) => a133_D23p_dif (x := x) v 4 w
  have i0 : ⟪x 0 - x 4, x 5 - x 3⟫ = (s + t - 1) / t * vmA x := by
    rw [hw]; simp only [inner_add_right, real_inner_smul_right, hAA, hab]; ring
  have i5 : ⟪x 5 - x 4, x 5 - x 3⟫ = (s + t - 1) / t * ((s + t - 1) / t * vmA x) + 1 / t * ((1 / t - 1) * vmB x) := by
    rw [hw, h5]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hAA, hBB, hab, hba]; ring
  have i2 : ⟪x 2 - x 4, x 5 - x 3⟫ = vmAl x * ((s + t - 1) / t * vmA x) + vmBe x * ((1 / t - 1) * vmB x) := by
    rw [hw, h2]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hAA, hBB, hab, hba, hca, hcb]; ring
  have i6 : ⟪x 6 - x 4, x 5 - x 3⟫ = 0 := by
    rw [hw]; simp only [inner_add_right, real_inner_smul_right, hca, hcb]; ring
  have j6 : ⟪x 6 - x 4, x 6 - x 5⟫ = vmC x := by
    have : x 6 - x 5 = (x 6 - x 4) - (x 5 - x 4) := by abel
    rw [this, h5]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hCC, hca, hcb]; ring
  have hm : 0 < s + t - 1 := by linarith
  have z05 : 0 < ⟪x 5 - x 4, x 5 - x 3⟫ - ⟪x 0 - x 4, x 5 - x 3⟫ := by
    rw [i5, i0]
    have e : (s + t - 1) / t * ((s + t - 1) / t * vmA x) + 1 / t * ((1 / t - 1) * vmB x) - (s + t - 1) / t * vmA x =
        ((s + t - 1) * (s - 1) * vmA x - (t - 1) * vmB x) / t ^ 2 := by field_simp; ring
    rw [e]; apply div_pos (by linarith only [hS]) (by positivity)
  have z52 : 0 < ⟪x 2 - x 4, x 5 - x 3⟫ - ⟪x 5 - x 4, x 5 - x 3⟫ := by
    rw [i2, i5]
    have e : vmAl x * ((s + t - 1) / t * vmA x) + vmBe x * ((1 / t - 1) * vmB x) -
        ((s + t - 1) / t * ((s + t - 1) / t * vmA x) + 1 / t * ((1 / t - 1) * vmB x)) =
        ((s + t - 1) * (t * vmAl x - (s + t - 1)) * vmA x - (t - 1) * (t * vmBe x - 1) * vmB x) / t ^ 2 := by field_simp; ring
    rw [e]; apply div_pos _ (by positivity)
    have hk : 0 < vmAl x - (s - 1) * vmBe x - 1 := by linarith only [hD, htb]
    have hid : (s + t - 1) * (t * vmAl x - (s + t - 1)) * vmA x - (t - 1) * (t * vmBe x - 1) * vmB x =
        (s + t - 1) * vmA x * (t * (vmAl x - (s - 1) * vmBe x - 1)) +
          (t * vmBe x - 1) * ((s + t - 1) * (s - 1) * vmA x - (t - 1) * vmB x) := by ring
    rw [hid]
    have h1 : 0 < (s + t - 1) * vmA x * (t * (vmAl x - (s - 1) * vmBe x - 1)) := by positivity
    have h2 : 0 < (t * vmBe x - 1) * ((s + t - 1) * (s - 1) * vmA x - (t - 1) * vmB x) :=
      mul_pos (by linarith only [htb, hS]) (by linarith only [htb, hS])
    linarith
  have p0 : 0 < ⟪x 0 - x 4, x 5 - x 3⟫ := by rw [i0]; positivity
  have e4 : ⟪x 4 - x 4, x 5 - x 3⟫ = 0 := by simp
  have D0 := a133_D23p_dif (x := x) 0 4 (x 5 - x 3)
  have D5 := a133_D23p_dif (x := x) 5 4 (x 5 - x 3)
  have D2 := a133_D23p_dif (x := x) 2 4 (x 5 - x 3)
  have D6 := a133_D23p_dif (x := x) 6 4 (x 5 - x 3)
  have D6' := a133_D23p_dif (x := x) 6 4 (x 6 - x 5)
  have e4' : ⟪x 4 - x 4, x 6 - x 5⟫ = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith only [i6, e4, D6]
  · have : 0 < vmC x := hC
    linarith

private theorem a135_V53 (F : S0xFac 9 s0x_S24 x)
    (hf0 : 0 < ⟪F.N 0, x 5 - x 3⟫) (hf1 : 0 < ⟪F.N 1, x 5 - x 3⟫)
    (hf4 : 0 < ⟪F.N 4, x 5 - x 3⟫) (hf5 : 0 ≤ ⟪F.N 5, x 5 - x 3⟫)
    (r40 : ⟪x 4, x 5 - x 3⟫ < ⟪x 0, x 5 - x 3⟫) (r05 : ⟪x 0, x 5 - x 3⟫ < ⟪x 5, x 5 - x 3⟫)
    (r52 : ⟪x 5, x 5 - x 3⟫ < ⟪x 2, x 5 - x 3⟫) (r62 : ⟪x 6, x 5 - x 3⟫ < ⟪x 2, x 5 - x 3⟫)
    (r46 : ⟪x 4, x 5 - x 3⟫ = ⟪x 6, x 5 - x 3⟫) (r46' : ⟪x 4, x 6 - x 5⟫ < ⟪x 6, x 6 - x 5⟫) :
    Gen.LexAny F := by
  have g0 : SgnRel SignType.pos ⟪F.N 0, (v53L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ := by
    simpa [v53L, Lev.vec, SgnRel] using hf0
  have g1 : SgnRel SignType.pos ⟪F.N 1, (v53L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ := by
    simpa [v53L, Lev.vec, SgnRel] using hf1
  have g4 : SgnRel SignType.pos ⟪F.N 4, (v53L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ := by
    simpa [v53L, Lev.vec, SgnRel] using hf4
  have h65 : 0 < ⟪F.N 5, x 6 - x 5⟫ := by
    have h6 : F.f 5 (x 6) = 0 := F.zero 5 6 (by decide)
    have h5 : F.f 5 (x 5) < 0 := F.neg 5 5 (by decide)
    rw [F.inner_sub, h6]; linarith
  have lex5 : FacLex F v53L (![0, 0, 0] : Fin 3 → ℝ³) 5 true := by
    rcases hf5.lt_or_eq with h | h
    · exact Or.inl (by simpa [v53L, Lev.vec] using h)
    · exact Or.inr ⟨by simpa [v53L, Lev.vec] using h.symm, Or.inl (by simpa [v53L, Lev.vec] using h65)⟩
  have hff : FacFacts F v53L (![0, 0, 0] : Fin 3 → ℝ³)
      [(0, 0, SignType.pos), (1, 0, SignType.pos), (4, 0, SignType.pos)] :=
    ⟨g0, g1, g4⟩
  have e := v53_lt F (x := x)
  have c46 : LexLt3 (lexZ F v53L (![0, 0, 0] : Fin 3 → ℝ³) 4) (lexZ F v53L (![0, 0, 0] : Fin 3 → ℝ³) 6) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · simp [lexZ, v53L, Lev.vec]; linarith
    · simp [lexZ, v53L, Lev.vec]; linarith
  exact lexAny_of_view F v53L (![0, 0, 0] : Fin 3 → ℝ³) v53Rim
    ({0, 1, 2, 4, 5} : Finset (Fin 9)) ({3, 6, 7, 8} : Finset (Fin 9))
    [(0, 0, SignType.pos), (1, 0, SignType.pos), (4, 0, SignType.pos)] hff [] trivial [(5, true)] lex5 [[(4, 0)], [(0, 5)], [(5, 2)], [(4, 6)], [(6, 2)]]
    ⟨e 4 0 r40, e 0 5 r05, e 5 2 r52, c46, e 6 2 r62⟩ (by decide)

/-- The S1 valley `hV` in the frame (copied from `j0close_S1a`). -/
private theorem v53_hS (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hV : ¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)) :
    (t - 1) * vmB x < (s + t - 1) * (s - 1) * vmA x := by
  have h := (jg_coords F hRA hd ht0).2.2.1
  have h2 : ⟪x 3 - x 5, x 5 - x 0⟫ < 0 := by
    rw [inner_sub_left]; push Not at hV; linarith
  rw [h] at h2
  have ht2 : 0 < t ^ 2 := by positivity
  have := (div_neg_iff.1 h2)
  rcases this with ⟨_, h3⟩ | ⟨h3, _⟩
  · exact absurd h3 (not_lt.2 ht2.le)
  · linarith

/-- Facets 0, 1, 4 (all contain `x 0`): `<N_k, x5 - x3> > 0` from facet validity only (membership by `decide`). -/
private theorem v53_fac014 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht1 : 1 < t) :
    0 < ⟪F.N 0, x 5 - x 3⟫ ∧ 0 < ⟪F.N 1, x 5 - x 3⟫ ∧ 0 < ⟪F.N 4, x 5 - x 3⟫ := by
  refine ⟨v53_fac0 F hd hs ht1 0 (F.zero 0 0 (by decide)) (F.neg 0 3 (by decide)) (F.neg 0 4 (by decide)).le,
    v53_fac0 F hd hs ht1 1 (F.zero 1 0 (by decide)) (F.neg 1 3 (by decide)) (F.neg 1 4 (by decide)).le,
    v53_fac0 F hd hs ht1 4 (F.zero 4 0 (by decide)) (F.neg 4 3 (by decide)) (F.zero 4 4 (by decide)).le⟩

/-- Facet 5 bridge (OPEN in Lean, frame identity proved by hand in the note): `<N5, x5 - x3> >= 0` from facet 7 at `x 1`
(`F.neg 7 1`), `h5 : 1 <= oblX0 x 5`, `ga <= 1`, `1 < be + ga`, `hD`, `s, t > 1`.  Real form: `v53_L5_real`;
what is missing is the translation `t <N5, x5-x3> = (1-r)(m be + (t-1) al) - (1-ga)(m q + (t-1) p)` (up to the sign fixed by facet 5 at x3),
`Fa = G p - al(q+r-1) > 0` (= -al f7(x1)) and `H5 >= 0` (= the `a5 >= 1` form) in the coordinates `x1 = (p,q,r)`. -/
private theorem v53_fac5 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (ht1 : 1 < t)
    (h5 : 1 ≤ oblX0 x 5) (hD : (s + t - 1) * vmBe x < vmAl x) (hga : vmGa x ≤ 1)
    (hbg : 1 < vmBe x + vmGa x) : 0 ≤ ⟪F.N 5, x 5 - x 3⟫ := by
  have ht0 : 0 < t := by linarith
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  have hal0 : 0 < vmAl x := vm_alpha_pos F hc hRA' hd
  have hw : x 5 - x 3 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t - 1) • (x 3 - x 4) := by
    have := jc_x5 (x := x) ht0 hd
    linear_combination (norm := module) this
  have hw0 : x 5 - x 0 = ((s - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) := by
    have := jc_x5 (x := x) ht0 hd
    have hh : (s - 1) / t = (s + t - 1) / t - 1 := by field_simp; ring
    rw [hh]
    linear_combination (norm := module) this
  have e51 := vm_expand F hc hRA' hd 5 1
  have e71 := vm_expand F hc hRA' hd 7 1
  have e52 : F.f 5 (x 2) - F.f 5 (x 4) = vmAl x * (F.f 5 (x 0) - F.f 5 (x 4)) +
      vmBe x * (F.f 5 (x 3) - F.f 5 (x 4)) + vmGa x * (F.f 5 (x 6) - F.f 5 (x 4)) :=
    vm_expand F hc hRA' hd 5 2
  have e72 : F.f 7 (x 2) - F.f 7 (x 4) = vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) +
      vmBe x * (F.f 7 (x 3) - F.f 7 (x 4)) + vmGa x * (F.f 7 (x 6) - F.f 7 (x 4)) :=
    vm_expand F hc hRA' hd 7 2
  generalize ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x = p at e51 e71
  generalize ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x = q at e51 e71
  generalize ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x = r at e51 e71
  rw [F.zero 5 1 (by decide), F.zero 5 6 (by decide)] at e51
  rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e52
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e71
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e72
  have f4 : F.f 5 (x 4) < 0 := F.neg 5 4 (by decide)
  have a3 : F.f 5 (x 3) < 0 := F.neg 5 3 (by decide)
  have a0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have g4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have g1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have n5 : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
    have e5 := fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
    rw [F.inner_sub, e5]; ring
  have hn5 : ⟪F.N 5, x 5 - x 0⟫ ≤ 0 := by
    rw [n5]; linarith only [mul_nonneg (sub_nonneg.2 h5) (neg_nonneg.2 a0.le), h5, a0]
  set al := vmAl x with hal
  set be := vmBe x with hbe
  set ga := vmGa x with hga'
  set P0 := F.f 5 (x 0) - F.f 5 (x 4) with hP0
  set P3 := F.f 5 (x 3) - F.f 5 (x 4) with hP3
  have hP6 : 0 < -F.f 5 (x 4) := by linarith
  set P6 := -F.f 5 (x 4) with hP6d
  -- Cramer
  have cP0 : (p * be - q * al) * P0 = P6 * ((1 - r) * be - (1 - ga) * q) := by
    linear_combination (-be) * e51 + q * e52
  have cP3 : (p * be - q * al) * P3 = P6 * (p * (1 - ga) - al * (1 - r)) := by
    linear_combination (-p) * e52 + al * e51
  have hFa : 0 < (be + ga - 1) * p - al * (q + r - 1) := by
    have key : (-F.f 7 (x 4)) * ((be + ga - 1) * p - al * (q + r - 1)) = -al * F.f 7 (x 1) := by
      linear_combination al * e71 - p * e72
    have : 0 < (-F.f 7 (x 4)) * ((be + ga - 1) * p - al * (q + r - 1)) := by
      rw [key]; nlinarith only [g1, hal0]
    exact (mul_pos_iff_of_pos_left (by linarith)).1 this
  have hDel : 0 < p * be - q * al := by
    have key : (p * be - q * al) * (P6 - P3) = P6 * ((be + ga - 1) * p - al * (q + r - 1)) := by
      linear_combination (-1 : ℝ) * cP3
    have e3 : P6 - P3 = -F.f 5 (x 3) := by rw [hP3, hP6d]; ring
    have : 0 < P6 * ((be + ga - 1) * p - al * (q + r - 1)) := mul_pos hP6 hFa
    rw [← key, e3] at this
    exact (mul_pos_iff_of_pos_right (by linarith)).1 this
  have hHs : (s - 1) * P0 + P3 ≤ 0 := by
    have : ⟪F.N 5, x 5 - x 0⟫ = ((s - 1) / t) * P0 + (1 / t) * P3 := by
      rw [hw0, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 5 0 4,
        F.inner_sub 5 3 4]
    rw [this] at hn5
    have e : ((s - 1) / t) * P0 + (1 / t) * P3 = ((s - 1) * P0 + P3) / t := by field_simp
    rw [e] at hn5
    exact (div_nonpos_iff.1 hn5).elim (fun h => by linarith [h.1, h.2]) (fun h => h.1)
  have hH5 : 0 ≤ (al - (s - 1) * be) * (1 - r) + (1 - ga) * ((s - 1) * q - p) := by
    have key : (p * be - q * al) * ((s - 1) * P0 + P3) =
        -P6 * ((al - (s - 1) * be) * (1 - r) + (1 - ga) * ((s - 1) * q - p)) := by
      linear_combination (s - 1) * cP0 + cP3
    have h1 : (p * be - q * al) * ((s - 1) * P0 + P3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hDel.le hHs
    rw [key] at h1
    by_contra hn; push Not at hn
    linarith only [mul_pos hP6 (neg_pos.2 hn), h1, hP6, hn]
  have L5 := v53_L5_real hs1 ht1 hga hbg hD hFa hH5
  have hX : 0 ≤ (s + t - 1) * P0 + (1 - t) * P3 := by
    have key : (p * be - q * al) * ((s + t - 1) * P0 + (1 - t) * P3) =
        P6 * ((1 - r) * ((s + t - 1) * be + (t - 1) * al) - (1 - ga) * ((s + t - 1) * q + (t - 1) * p)) := by
      linear_combination (s + t - 1) * cP0 + (1 - t) * cP3
    have : 0 ≤ (p * be - q * al) * ((s + t - 1) * P0 + (1 - t) * P3) := by
      rw [key]; exact mul_nonneg hP6.le L5
    exact (mul_nonneg_iff_of_pos_left hDel).1 this
  rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 5 0 4,
    F.inner_sub 5 3 4]
  have e : (s + t - 1) / t * P0 + (1 / t - 1) * P3 = ((s + t - 1) * P0 + (1 - t) * P3) / t := by
    field_simp
  rw [e]; positivity

/-- **S1 sliver by the view V53** (replaces `j0close_S1b` / `j0close_S1bq`): needs only `F, hRA, hd, s, t > 1, h5, hD, htb, hga, hbg, hV`
(no `hB1`, no `not OB1`, no `hR`, no `hcase`, no `hC`, no `h4`, no `hcor`). -/
theorem j0close_S1bv (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : 1 ≤ oblX0 x 5) (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : 1 < s) (ht1 : 1 < t) (htb : 1 < t * vmBe x)
    (hga : vmGa x ≤ 1) (hbg : 1 < vmBe x + vmGa x)
    (hV : ¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)) : Gen.LexAny F := by
  have ht0 : 0 < t := by linarith
  obtain ⟨f0, f1, f4⟩ := v53_fac014 F hd (by linarith) ht1
  obtain ⟨r40, r05, r52, r62, r46, r46'⟩ := v53_rim F hRA hd hs1 ht1 hD htb (v53_hS F hRA hd ht0 hV)
  exact a135_V53 F f0 f1 f4 (v53_fac5 F hRA hd hs1 ht1 h5 hD hga hbg) r40 r05 r52 r62 r46 r46'

end Minimality.T24.OSpec
