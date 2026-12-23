module

public import MathlibSubset
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1SpineA1
public import Minimality.Type24OffOB1SpineA5q

/-!
# Type24OffOB1J0LetA

Letters for the J0 right-angle pieces in the chord-64 frame (Carbon A131, exact-checked and corrected in nopert229 notes/RISK-OFFOB1-1201.md A131 CHECK: corrected a3 = 1 + s (a4 - 1) + t (a5 - 1), D15 with z2 > z0 or z2 > z6, strict D05): a131_EA a131_EB a131_D20 a131_LAC. (workflow lean-batch: haiku PARTIAL -> sonnet PROVED; verified and landed by hand.)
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

/-- `alpha_1`, `beta_1`, `gamma_1`: coordinates of `x1 - x4` in the orthogonal frame `e_A, e_B, e_C`. -/
noncomputable def a131Al1 (x : Fin 7 → ℝ³) : ℝ := ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x
noncomputable def a131Be1 (x : Fin 7 → ℝ³) : ℝ := ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x
noncomputable def a131Ga1 (x : Fin 7 → ℝ³) : ℝ := ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x
/-- `n_{C,2} = 1 - alpha_2 + (s-1) beta_2`, `n_{C,6} = m (1 - beta_2) + (1-t) alpha_2` (`m = s + t - 1`). -/
noncomputable def a131nC2 (x : Fin 7 → ℝ³) (s : ℝ) : ℝ := 1 - vmAl x + (s - 1) * vmBe x
noncomputable def a131nC6 (x : Fin 7 → ℝ³) (s t : ℝ) : ℝ := (s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x
/-- Level vectors of `D20 = lex(x2 - x0, +e_A, +e_B)`. -/
def a131D20L : Fin 3 → Lev := ![Lev.pair 2 0, Lev.pair 0 4, Lev.pair 3 4]
/-- The 5-cycle `0, 1, 6, 3, 5` of `D20`. -/
def a131D20Rim : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

theorem a131_D20 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hal : 1 ≤ vmAl x)
    (h01 : ⟪x 0, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫) (h16 : ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫)
    (h05 : ⟪x 0, x 2 - x 0⟫ < ⟪x 5, x 2 - x 0⟫) (h53 : ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have e8 := vm_expand F hc hRA.2.2 hd 8 2
  have z4 : F.f 8 (x 4) = 0 := F.zero 8 4 (by decide)
  have z3 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  have z6 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  have hal' : vmAl x = ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x := rfl
  have e8' : F.f 8 (x 2) = vmAl x * F.f 8 (x 0) := by
    rw [z4, z3, z6] at e8
    rw [hal']
    linear_combination e8
  have n0 : ⟪F.N 8, x 2 - x 0⟫ = (vmAl x - 1) * F.f 8 (x 0) := by
    rw [F.inner_sub 8 2 0]
    linear_combination e8'
  have n1 : ⟪F.N 8, x 0 - x 4⟫ = F.f 8 (x 0) := by
    rw [F.inner_sub 8 0 4, z4]
    ring
  have n2 : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
    rw [F.inner_sub 8 3 4, z3, z4]
    ring
  have P8 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have hlf8 : LexPos3 (-⟪F.N 8, x 2 - x 0⟫) (-⟪F.N 8, x 0 - x 4⟫) (-⟪F.N 8, x 3 - x 4⟫) := by
    rw [n0, n1, n2]
    rcases eq_or_lt_of_le hal with h | h
    · right
      refine ⟨?_, Or.inl ?_⟩
      · linear_combination (F.f 8 (x 0)) * h
      · linarith
    · left
      nlinarith only [mul_pos (sub_pos.2 h) (neg_pos.2 P8)]
  exact lexAny_of_view F a131D20L (![0, 0, 0] : Fin 3 → ℝ³) a131D20Rim
    ({0, 2, 5, 6, 7} : Finset (Fin 9)) ({1, 3, 4, 8} : Finset (Fin 9)) [] trivial
    [[(0, 1, 0, SignType.neg)], [(1, 6, 0, SignType.neg)], [(0, 5, 0, SignType.neg)], [(5, 3, 0, SignType.neg)]]
    ⟨h01, h16, h05, h53⟩ [(8, false)] hlf8 [] trivial (by decide)



/-! ### Frame data -/

structure JIp (x : Fin 7 → ℝ³) (s t : ℝ) : Prop where
  ip0A : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x
  ip0B : ⟪x 0 - x 4, x 3 - x 4⟫ = 0
  ip0C : ⟪x 0 - x 4, x 6 - x 4⟫ = 0
  ip2A : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x
  ip2B : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x
  ip2C : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x
  ip3A : ⟪x 3 - x 4, x 0 - x 4⟫ = 0
  ip3B : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x
  ip3C : ⟪x 3 - x 4, x 6 - x 4⟫ = 0
  ip4A : ⟪x 4 - x 4, x 0 - x 4⟫ = 0
  ip4B : ⟪x 4 - x 4, x 3 - x 4⟫ = 0
  ip4C : ⟪x 4 - x 4, x 6 - x 4⟫ = 0
  ip5A : ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) / t * vmA x
  ip5B : ⟪x 5 - x 4, x 3 - x 4⟫ = 1 / t * vmB x
  ip5C : ⟪x 5 - x 4, x 6 - x 4⟫ = 0
  ip6A : ⟪x 6 - x 4, x 0 - x 4⟫ = 0
  ip6B : ⟪x 6 - x 4, x 3 - x 4⟫ = 0
  ip6C : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x

theorem j0la_ip (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) : JIp x s t := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have v5 := v4063_vec1 (x := x) hd
  have p5 : ∀ y : ℝ³, ⟪x 3 - x 4, y⟫ = (1 - s - t) * ⟪x 0 - x 4, y⟫ + t * ⟪x 5 - x 4, y⟫ := by
    intro y; rw [v5, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have q5A := p5 (x 0 - x 4)
  have q5B := p5 (x 3 - x 4)
  have q5C := p5 (x 6 - x 4)
  have e0 : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have e3 : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  rw [e0, hBA] at q5A
  rw [e3, hRA] at q5B
  rw [hBC, hAC] at q5C
  refine ⟨rfl, hRA, hAC, ?_, ?_, ?_, hBA, rfl, hBC, by simp, by simp, by simp, ?_, ?_, ?_, hCA, hCB, rfl⟩
  · unfold vmAl; field_simp
  · unfold vmBe; field_simp
  · unfold vmGa; field_simp
  · field_simp; linarith
  · field_simp; linarith
  · have : t * ⟪x 5 - x 4, x 6 - x 4⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht0.ne'
    · exact h

local macro "ips " I:term : tactic => `(tactic| simp only [JIp.ip0A $I, JIp.ip0B $I, JIp.ip0C $I, JIp.ip2A $I,
  JIp.ip2B $I, JIp.ip2C $I, JIp.ip3A $I, JIp.ip3B $I, JIp.ip3C $I, JIp.ip4A $I, JIp.ip4B $I, JIp.ip4C $I,
  JIp.ip5A $I, JIp.ip5B $I, JIp.ip5C $I, JIp.ip6A $I, JIp.ip6B $I, JIp.ip6C $I])

theorem j0la_lexLt (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) (v w : Fin 7) :
    LexLt3 (lexZ F L fr v) (lexZ F L fr w) ↔
      LexPos3 (⟪x w - x 4, lvec F L fr 0⟫ - ⟪x v - x 4, lvec F L fr 0⟫)
        (⟪x w - x 4, lvec F L fr 1⟫ - ⟪x v - x 4, lvec F L fr 1⟫)
        (⟪x w - x 4, lvec F L fr 2⟫ - ⟪x v - x 4, lvec F L fr 2⟫) := by
  have h : ∀ y : ℝ³, ⟪x w, y⟫ - ⟪x v, y⟫ = ⟪x w - x 4, y⟫ - ⟪x v - x 4, y⟫ := by
    intro y; rw [inner_sub_left, inner_sub_left]; ring
  unfold LexLt3 lexZ lvec
  dsimp only
  rw [h, h, h]

theorem j0la_R5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (k : Fin 9) :
    F.f k (x 3) - F.f k (x 4) = (1 - s - t) * (F.f k (x 0) - F.f k (x 4)) + t * (F.f k (x 5) - F.f k (x 4)) := by
  have h := congrArg (fun w => ⟪F.N k, w⟫) (v4063_vec1 (x := x) hd)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  linarith

theorem j0la_f5v (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
  have e := fac_eval F 5 v
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  simp only [sub_self, mul_zero, add_zero, zero_add, sub_zero] at e
  exact e

theorem j0la_n6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = (t - 1) * (-F.f 6 (x 4)) := by
  have e := j0la_R5 F hd 6
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
  linear_combination e

theorem j0la_n7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) = (-F.f 7 (x 4)) * (1 - vmBe x - vmGa x) := by
  have e : F.f 7 (x 2) - F.f 7 (x 4) = vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) +
      vmBe x * (F.f 7 (x 3) - F.f 7 (x 4)) + vmGa x * (F.f 7 (x 6) - F.f 7 (x 4)) := vm_expand F hc hRA hd 7 2
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e
  linear_combination -e

theorem j0la_beta_pos (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vmBe x := by
  have e : F.f 4 (x 2) - F.f 4 (x 4) = vmAl x * (F.f 4 (x 0) - F.f 4 (x 4)) +
      vmBe x * (F.f 4 (x 3) - F.f 4 (x 4)) + vmGa x * (F.f 4 (x 6) - F.f 4 (x 4)) := vm_expand F hc hRA hd 4 2
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have f2 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  by_contra hn
  nlinarith only [e, f2, mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 f3.le)]

private theorem j0la_f5pos (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) :
    0 ≤ ⟪F.N 5, x 0 - x 4⟫ := by
  rw [F.inner_sub, j0la_f5v F 4]
  nlinarith only [F.neg 5 0 (by decide), mul_nonneg (sub_nonneg.2 h4) (neg_nonneg.2 (F.neg 5 0 (by decide)).le)]

theorem j0la_fC5 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 5, x 6 - x 4⟫ := by
  rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]

private theorem j0la_fC7 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 6 - x 4⟫ := by
  rw [F.inner_sub, F.zero 7 6 (by decide)]; linarith [F.neg 7 4 (by decide)]

/-! ### E_A -/

def eaL : Fin 3 → Lev := ![Lev.pair 0 4, Lev.pair 6 4, Lev.pair 3 4]
def eaRim4 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
def eaRim5 : ZMod 5 → Fin 7 := ![0, 5, 2, 3, 6]
def eaRimB : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem ea_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) w) ↔
      LexPos3 (⟪x w - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 0 - x 4⟫)
        (⟪x w - x 4, x 6 - x 4⟫ - ⟪x v - x 4, x 6 - x 4⟫)
        (⟪x w - x 4, x 3 - x 4⟫ - ⟪x v - x 4, x 3 - x 4⟫) :=
  j0la_lexLt F eaL _ v w

theorem ea_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x)
    (hC : 0 < vmC x) (hal : 0 < vmAl x) (ht0 : 0 < t) (hm : 0 < s + t - 1) :
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 0) ∧
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 2) ∧
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 6) ∧
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 2) ∧
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 5) := by
  have hmt : 0 < (s + t - 1) / t := div_pos hm ht0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ea_lt]; ips I; left; linarith
  · rw [ea_lt]; ips I; left; nlinarith only [mul_pos hal hA]
  · rw [ea_lt]; ips I; exact Or.inr ⟨by ring, Or.inl (by linarith)⟩
  · rw [ea_lt]; ips I; left; nlinarith only [mul_pos hal hA]
  · rw [ea_lt]; ips I; left; nlinarith only [mul_pos hmt hA]

private theorem ea_clause (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x) (hB : 0 < vmB x)
    (ht0 : 0 < t)
    (hcl : 1 ≤ s ∨ vmAl x * t < s + t - 1) :
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 5) ∨
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 5) := by
  rcases hcl with h | h
  · left
    rw [ea_lt]; ips I
    rcases eq_or_lt_of_le h with h | h
    · right
      refine ⟨?_, Or.inr ⟨by ring, ?_⟩⟩
      · rw [← h]; field_simp; ring
      · have : 0 < 1 / t * vmB x := by positivity
        linarith
    · left
      have : 1 < (s + t - 1) / t := by rw [lt_div_iff₀ ht0]; linarith
      nlinarith only [hA, this]
  · right
    rw [ea_lt]; ips I
    left
    have : vmAl x < (s + t - 1) / t := by rw [lt_div_iff₀ ht0]; linarith
    nlinarith only [hA, this]

/-- facet 6 at level A -/
private theorem ea_f6neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hm : 0 < s + t - 1) (ht1 : t < 1) : ⟪F.N 6, x 0 - x 4⟫ < 0 := by
  have e := j0la_n6 F hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  rw [F.inner_sub]
  by_contra hn
  nlinarith only [e, mul_nonneg hm.le (not_lt.1 hn), mul_pos (sub_pos.2 ht1) (neg_pos.2 f4)]

private theorem ea_f6pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hm : 0 < s + t - 1) (ht1 : 1 < t) : 0 < ⟪F.N 6, x 0 - x 4⟫ := by
  have e := j0la_n6 F hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  rw [F.inner_sub]
  by_contra hn
  nlinarith only [e, mul_nonneg hm.le (neg_nonneg.2 (not_lt.1 hn)), mul_pos (sub_pos.2 ht1) (neg_pos.2 f4)]

theorem ea_f7neg (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hal : 0 < vmAl x) (h7 : 1 < vmBe x + vmGa x) : ⟪F.N 7, x 0 - x 4⟫ < 0 := by
  have e := j0la_n7 F hc hRA hd
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rw [F.inner_sub]
  by_contra hn
  nlinarith only [e, mul_nonneg hal.le (not_lt.1 hn), mul_pos (sub_pos.2 h7) (neg_pos.2 f4)]

theorem ea_f7lex (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hal : 0 < vmAl x) (h7 : vmBe x + vmGa x ≤ 1) :
    LexPos3 ⟪F.N 7, x 0 - x 4⟫ ⟪F.N 7, x 6 - x 4⟫ ⟪F.N 7, x 3 - x 4⟫ := by
  have e := j0la_n7 F hc hRA hd
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have hn : 0 ≤ ⟪F.N 7, x 0 - x 4⟫ := by
    rw [F.inner_sub]
    by_contra hn
    nlinarith only [e, mul_pos hal (neg_pos.2 (not_le.1 hn)), mul_nonneg (sub_nonneg.2 h7) (neg_pos.2 f4).le]
  rcases eq_or_lt_of_le hn with h | h
  · exact Or.inr ⟨h.symm, Or.inl (j0la_fC7 F)⟩
  · exact Or.inl h

theorem ea_f5lex (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) :
    LexPos3 ⟪F.N 5, x 0 - x 4⟫ ⟪F.N 5, x 6 - x 4⟫ ⟪F.N 5, x 3 - x 4⟫ := by
  rcases eq_or_lt_of_le (j0la_f5pos F h4) with h | h
  · exact Or.inr ⟨h.symm, Or.inl (j0la_fC5 F)⟩
  · exact Or.inl h

theorem a131_EA (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4)
    (hr : (t < 1 ∧ (1 ≤ s ∨ vmAl x * t < s + t - 1)) ∨ (1 < t ∧ vmBe x + vmGa x ≤ 1)) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA' hd
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  have hf5 := ea_f5lex F h4
  obtain ⟨l60, l62, l36, l32, l35⟩ := ea_lex F I hA hC hal ht0 hm
  rcases hr with ⟨ht1, hcl⟩ | ⟨ht1, hb⟩
  · have f6 := ea_f6neg F hd hm ht1
    have cl := ea_clause F I hA hB ht0 hcl
    by_cases h7 : 1 < vmBe x + vmGa x
    · exact lexAny_of_view F eaL (![0, 0, 0] : Fin 3 → ℝ³) eaRim4
        ({0, 1, 2, 5} : Finset (Fin 9)) ({3, 4, 6, 7, 8} : Finset (Fin 9))
        [(6, 0, SignType.neg), (7, 0, SignType.neg)] ⟨f6, ea_f7neg F hc hRA' hd hal h7⟩ [] trivial
        [(5, true)] hf5 [[(6, 0)], [(6, 2)], [(0, 5), (2, 5)]] ⟨l60, l62, cl⟩ (by decide)
    · exact lexAny_of_view F eaL (![0, 0, 0] : Fin 3 → ℝ³) eaRim5
        ({0, 1, 2, 5, 7} : Finset (Fin 9)) ({3, 4, 6, 8} : Finset (Fin 9))
        [(6, 0, SignType.neg)] f6 [] trivial
        [(5, true), (7, true)] ⟨hf5, ea_f7lex F hc hRA' hd hal (not_lt.1 h7)⟩
        [[(3, 6)], [(6, 0)], [(3, 2)], [(0, 5), (2, 5)]] ⟨l36, l60, l32, cl⟩ (by decide)
  · have f6 := ea_f6pos F hd hm ht1
    exact lexAny_of_view F eaL (![0, 0, 0] : Fin 3 → ℝ³) eaRimB
      ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) ({3, 4, 8} : Finset (Fin 9))
      [(6, 0, SignType.pos)] f6 [] trivial
      [(5, true), (7, true)] ⟨hf5, ea_f7lex F hc hRA' hd hal hb⟩
      [[(3, 6)], [(3, 5)], [(6, 0)]] ⟨l36, l35, l60⟩ (by decide)

/-! ### E_B -/

def ebL : Fin 3 → Lev := ![Lev.pair 3 4, Lev.pair 0 4, Lev.pair 6 4]
def ebRim : ZMod 4 → Fin 7 := ![5, 2, 6, 3]

private theorem eb_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    LexLt3 (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) w) ↔
      LexPos3 (⟪x w - x 4, x 3 - x 4⟫ - ⟪x v - x 4, x 3 - x 4⟫)
        (⟪x w - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 0 - x 4⟫)
        (⟪x w - x 4, x 6 - x 4⟫ - ⟪x v - x 4, x 6 - x 4⟫) :=
  j0la_lexLt F ebL _ v w

private theorem eb_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x) (hB : 0 < vmB x)
    (hbe : 0 < vmBe x) (ht0 : 0 < t) (hm : 0 < s + t - 1)
    (hr : t ≤ 1 ∨ t * vmBe x < 1) :
    LexLt3 (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) 2) ∧
    LexLt3 (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) 3) ∧
    (LexLt3 (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) 5) ∨
    LexLt3 (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F ebL (![0, 0, 0] : Fin 3 → ℝ³) 5)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eb_lt]; ips I; left; nlinarith only [mul_pos hbe hB]
  · rw [eb_lt]; ips I; left; linarith
  · rcases hr with h | h
    · left
      rw [eb_lt]; ips I
      rcases eq_or_lt_of_le h with h | h
      · right
        refine ⟨?_, Or.inl ?_⟩
        · rw [h]; field_simp; ring
        · have : 0 < (s + t - 1) / t * vmA x := by positivity
          linarith
      · left
        have : 1 < 1 / t := by rw [lt_div_iff₀ ht0]; linarith
        nlinarith only [hB, this]
    · right
      rw [eb_lt]; ips I
      left
      have : vmBe x < 1 / t := by rw [lt_div_iff₀ ht0]; linarith
      nlinarith only [hB, this]

private theorem eb_neg0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hs1 : 1 < s) (k : Fin 9) (h0 : F.f k (x 0) = 0) (h4 : F.f k (x 4) < 0)
    (h5 : F.f k (x 5) ≤ 0) : ⟪F.N k, x 3 - x 4⟫ < 0 := by
  have e := j0la_R5 F hd k
  rw [F.inner_sub, e, h0]
  nlinarith only [mul_pos (sub_pos.2 hs1) (neg_pos.2 h4), mul_nonneg ht0.le (neg_nonneg.2 h5)]

private theorem eb_f5neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hs1 : 1 < s) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) : ⟪F.N 5, x 3 - x 4⟫ < 0 := by
  have e := j0la_R5 F hd 5
  have g0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  rw [F.inner_sub, e, j0la_f5v F 4, j0la_f5v F 5]
  have hb : 0 < (s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    rcases hcor with h | h
    · nlinarith only [mul_pos (sub_pos.2 hs1) (sub_pos.2 h), mul_nonneg ht0.le (sub_nonneg.2 h5)]
    · nlinarith only [mul_nonneg (sub_pos.2 hs1).le (sub_nonneg.2 h4), mul_pos ht0 (sub_pos.2 h)]
  nlinarith only [mul_pos hb (neg_pos.2 g0)]

theorem a131_EB (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hs1 : 1 < s) (hr : t ≤ 1 ∨ t * vmBe x < 1) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hbe := j0la_beta_pos F hc hRA' hd
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨l62, l63, cl⟩ := eb_lex F I hA hB hbe ht0 hm hr
  have f0 := eb_neg0 F hd ht0 hs1 0 (F.zero 0 0 (by decide)) (F.neg 0 4 (by decide)) (F.neg 0 5 (by decide)).le
  have f1 := eb_neg0 F hd ht0 hs1 1 (F.zero 1 0 (by decide)) (F.neg 1 4 (by decide)) (F.neg 1 5 (by decide)).le
  have f2 := eb_neg0 F hd ht0 hs1 2 (F.zero 2 0 (by decide)) (F.neg 2 4 (by decide)) (F.zero 2 5 (by decide)).le
  have f5 := eb_f5neg F hd ht0 hs1 h4 h5 hcor
  exact lexAny_of_view F ebL (![0, 0, 0] : Fin 3 → ℝ³) ebRim
    ({6, 7} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9))
    [(0, 0, SignType.neg), (1, 0, SignType.neg), (2, 0, SignType.neg), (5, 0, SignType.neg)]
    ⟨f0, f1, f2, f5⟩ [] trivial [] trivial
    [[(6, 2)], [(6, 3)], [(3, 5), (2, 5)]] ⟨l62, l63, cl⟩ (by decide)


/-! ### L_AC -/

def lacL : Fin 3 → Lev := ![Lev.free, Lev.pair 3 4, Lev.pair 0 4]
noncomputable def lacU (x : Fin 7 → ℝ³) : ℝ³ :=
  (1 / vmA x) • (x 0 - x 4) + (1 / vmC x) • (x 6 - x 4)
noncomputable def lacFr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![lacU x, 0, 0]
def lacR1 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 6]
def lacR2 : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 6]
def lacR3 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
def lacR4 : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 6]
def lacR5 : ZMod 5 → Fin 7 := ![0, 5, 2, 3, 6]
def lacR6 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem lac_ipu (v : Fin 7) :
    ⟪x v - x 4, lacU x⟫ = ⟪x v - x 4, x 0 - x 4⟫ / vmA x + ⟪x v - x 4, x 6 - x 4⟫ / vmC x := by
  unfold lacU
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

theorem lac_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    LexLt3 (lexZ F lacL (lacFr x) v) (lexZ F lacL (lacFr x) w) ↔
      LexPos3 (⟪x w - x 4, lacU x⟫ - ⟪x v - x 4, lacU x⟫)
        (⟪x w - x 4, x 3 - x 4⟫ - ⟪x v - x 4, x 3 - x 4⟫)
        (⟪x w - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 0 - x 4⟫) :=
  j0la_lexLt F lacL _ v w

theorem lac_z {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x) (hC : 0 < vmC x) (ht0 : 0 < t) :
    ⟪x 0 - x 4, lacU x⟫ = 1 ∧ ⟪x 3 - x 4, lacU x⟫ = 0 ∧ ⟪x 4 - x 4, lacU x⟫ = 0 ∧
    ⟪x 5 - x 4, lacU x⟫ = (s + t - 1) / t ∧ ⟪x 6 - x 4, lacU x⟫ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lac_ipu]; ips I; field_simp; ring
  · rw [lac_ipu]; ips I; field_simp; ring
  · rw [lac_ipu]; ips I; field_simp; ring
  · rw [lac_ipu]; ips I; field_simp; ring
  · rw [lac_ipu]; ips I; field_simp; ring

theorem lac_z2 : ⟪x 2 - x 4, lacU x⟫ = vmAl x + vmGa x := lac_ipu 2

private theorem lac_pair (F : S0xFac 9 s0x_S24 x) (N : ℝ³) :
    ⟪N, lacU x⟫ * (vmA x * vmC x) = vmC x * ⟪N, x 0 - x 4⟫ + vmA x * ⟪N, x 6 - x 4⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  unfold lacU
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  field_simp

private theorem lac_pos (F : S0xFac 9 s0x_S24 x) {N : ℝ³} (h : 0 < vmC x * ⟪N, x 0 - x 4⟫ + vmA x * ⟪N, x 6 - x 4⟫) :
    0 < ⟪N, lacU x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := lac_pair F N
  by_contra hn
  nlinarith only [e, h, mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (mul_pos hA hC).le]

theorem lac_neg (F : S0xFac 9 s0x_S24 x) {N : ℝ³} (h : vmC x * ⟪N, x 0 - x 4⟫ + vmA x * ⟪N, x 6 - x 4⟫ < 0) :
    ⟪N, lacU x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := lac_pair F N
  by_contra hn
  nlinarith only [e, h, mul_nonneg (not_lt.1 hn) (mul_pos hA hC).le]

theorem lac_zero (F : S0xFac 9 s0x_S24 x) {N : ℝ³} (h : vmC x * ⟪N, x 0 - x 4⟫ + vmA x * ⟪N, x 6 - x 4⟫ = 0) :
    ⟪N, lacU x⟫ = 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := lac_pair F N
  rw [h] at e
  rcases mul_eq_zero.1 e with h | h
  · exact h
  · exact absurd h (mul_pos hA hC).ne'

theorem lac_g0 (F : S0xFac 9 s0x_S24 x) : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
  have e := fac_eval F 0 4
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e
  simp only [sub_self, mul_zero, add_zero, zero_add, sub_zero] at e
  linarith

theorem lac_c4pos (F : S0xFac 9 s0x_S24 x) : 0 < oblX6 x 4 := by
  have e := lac_g0 F
  have g4 : F.f 0 (x 4) < 0 := F.neg 0 4 (by decide)
  have g6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  by_contra hn
  nlinarith only [e, g4, mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 g6.le)]

/-- `n_{B,k}` for a facet through `x0`, with `x4, x5` off it, `s >= 1`. -/
private theorem lac_nB (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hs1 : 1 ≤ s) (k : Fin 9) (h0 : F.f k (x 0) = 0) (h4 : F.f k (x 4) < 0)
    (h5 : F.f k (x 5) < 0) : F.f k (x 3) - F.f k (x 4) < 0 := by
  have e := j0la_R5 F hd k
  rw [h0] at e
  nlinarith only [e, mul_nonneg (sub_nonneg.2 hs1) (neg_pos.2 h4).le, mul_pos ht0 (neg_pos.2 h5)]

private theorem lac_nC2neg (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hc4 : oblX6 x 4 < 1) : a131nC2 x s < 0 := by
  have e : F.f 0 (x 2) - F.f 0 (x 4) = vmAl x * (F.f 0 (x 0) - F.f 0 (x 4)) +
      vmBe x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmGa x * (F.f 0 (x 6) - F.f 0 (x 4)) := vm_expand F hc hRA hd 0 2
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at e
  have r5 := j0la_R5 F hd 0
  rw [F.zero 0 0 (by decide)] at r5
  have g4 : F.f 0 (x 4) < 0 := F.neg 0 4 (by decide)
  have g5 : F.f 0 (x 5) < 0 := F.neg 0 5 (by decide)
  have g6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hb := j0la_beta_pos F hc hRA hd
  have hga := vm_gamma_pos F hc hRA hd
  have hl := lac_g0 F
  have n0C : F.f 0 (x 6) - F.f 0 (x 4) < 0 := by
    rw [hl]; nlinarith only [mul_pos (sub_pos.2 hc4) (neg_pos.2 g6)]
  have key : (-F.f 0 (x 4)) * a131nC2 x s = vmBe x * t * F.f 0 (x 5) + vmGa x * (F.f 0 (x 6) - F.f 0 (x 4)) := by
    unfold a131nC2; linear_combination e + vmBe x * r5
  by_contra hn
  nlinarith only [key, mul_nonneg (neg_pos.2 g4).le (not_lt.1 hn), mul_pos (mul_pos hb ht0) (neg_pos.2 g5),
    mul_pos hga (neg_pos.2 n0C)]

/-- `V0 <= 0` forces `V2 < 0`. -/
private theorem lac_K1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t)
    (hband : ¬ (a131nC2 x s < 0 ∧ 0 < oblX6 x 4 ∧ oblX6 x 4 < 1 ∧ -a131nC2 x s * vmA x ≤ vmGa x * vmC x ∧
      oblX6 x 4 * vmC x ≤ (1 - oblX6 x 4) * vmA x))
    (hS0 : oblX6 x 4 * (vmA x + vmC x) - vmA x ≤ 0) :
    vmGa x * vmC x + vmA x * a131nC2 x s < 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hc4 := lac_c4pos F
  have hc41 : oblX6 x 4 < 1 := by nlinarith only [hA, hC, hS0]
  have hn := lac_nC2neg F hc hRA hd ht0 hc41
  by_contra h
  exact hband ⟨hn, hc4, hc41, by nlinarith, by nlinarith only [hS0]⟩

theorem lac_phi0 (F : S0xFac 9 s0x_S24 x) :
    vmC x * ⟪F.N 0, x 0 - x 4⟫ + vmA x * ⟪F.N 0, x 6 - x 4⟫ =
      (-F.f 0 (x 6)) * (oblX6 x 4 * (vmA x + vmC x) - vmA x) := by
  rw [F.inner_sub, F.inner_sub, F.zero 0 0 (by decide), lac_g0 F]
  ring

private theorem lac_phi2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    vmGa x * (vmC x * ⟪F.N 2, x 0 - x 4⟫ + vmA x * ⟪F.N 2, x 6 - x 4⟫) =
      (-F.f 2 (x 4)) * (vmGa x * vmC x + vmA x * a131nC2 x s) := by
  have e : F.f 2 (x 2) - F.f 2 (x 4) = vmAl x * (F.f 2 (x 0) - F.f 2 (x 4)) +
      vmBe x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) := vm_expand F hc hRA hd 2 2
  have r5 := j0la_R5 F hd 2
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at r5
  rw [F.inner_sub, F.inner_sub, F.zero 2 0 (by decide)]
  unfold a131nC2
  linear_combination (-vmA x) * e + (-(vmA x * vmBe x)) * r5

private theorem lac_phi6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    (s + t - 1) * vmGa x * (vmC x * ⟪F.N 6, x 0 - x 4⟫ + vmA x * ⟪F.N 6, x 6 - x 4⟫) =
      (-F.f 6 (x 4)) * ((t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t) := by
  have e : F.f 6 (x 2) - F.f 6 (x 4) = vmAl x * (F.f 6 (x 0) - F.f 6 (x 4)) +
      vmBe x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) := vm_expand F hc hRA hd 6 2
  have n6 := j0la_n6 F hd
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e
  rw [F.inner_sub, F.inner_sub]
  unfold a131nC6
  linear_combination (-(s + t - 1) * vmA x) * e + (vmGa x * vmC x - vmA x * vmAl x) * n6

private theorem lac_nA2 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 2, x 0 - x 4⟫ := by
  rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]

private theorem lac_nB2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 2, x 3 - x 4⟫ = (s - 1) * F.f 2 (x 4) := by
  have r5 := j0la_R5 F hd 2
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at r5
  rw [F.inner_sub, r5]; ring

private theorem lac_nB6 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, x 3 - x 4⟫ := by
  rw [F.inner_sub, F.zero 6 3 (by decide)]; linarith [F.neg 6 4 (by decide)]

/-! #### facet lex letters -/

private theorem lac_lf0D (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hs1 : 1 ≤ s) (h : oblX6 x 4 * (vmA x + vmC x) - vmA x ≤ 0) :
    LexPos3 (-⟪F.N 0, lacU x⟫) (-⟪F.N 0, x 3 - x 4⟫) (-⟪F.N 0, x 0 - x 4⟫) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have g6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hnB : ⟪F.N 0, x 3 - x 4⟫ < 0 := by
    rw [F.inner_sub]
    exact lac_nB F hd ht0 hs1 0 (F.zero 0 0 (by decide)) (F.neg 0 4 (by decide)) (F.neg 0 5 (by decide))
  have hphi := lac_phi0 F
  rcases eq_or_lt_of_le h with h | h
  · refine Or.inr ⟨?_, Or.inl (by linarith)⟩
    rw [lac_zero F (by rw [hphi, h]; ring)]; ring
  · left
    have := lac_neg F (N := F.N 0) (by rw [hphi]; nlinarith only [g6, h])
    linarith

theorem lac_lf0U (F : S0xFac 9 s0x_S24 x) (h : 0 < oblX6 x 4 * (vmA x + vmC x) - vmA x) :
    LexPos3 ⟪F.N 0, lacU x⟫ ⟪F.N 0, x 3 - x 4⟫ ⟪F.N 0, x 0 - x 4⟫ := by
  have g6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  left
  exact lac_pos F (by rw [lac_phi0 F]; nlinarith only [g6, h])

private theorem lac_lf2U (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : 1 ≤ s)
    (h : 0 < vmGa x * vmC x + vmA x * a131nC2 x s ∨ (vmGa x * vmC x + vmA x * a131nC2 x s = 0 ∧ s = 1)) :
    LexPos3 ⟪F.N 2, lacU x⟫ ⟪F.N 2, x 3 - x 4⟫ ⟪F.N 2, x 0 - x 4⟫ := by
  have hga := vm_gamma_pos F hc hRA hd
  have g4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hphi := lac_phi2 F hc hRA hd
  rcases h with h | ⟨h, rfl⟩
  · left
    refine lac_pos F ?_
    by_contra hn
    nlinarith only [hphi, mul_pos (neg_pos.2 g4) h, mul_nonneg hga.le (neg_nonneg.2 (not_lt.1 hn))]
  · refine Or.inr ⟨?_, Or.inr ⟨?_, lac_nA2 F⟩⟩
    · refine lac_zero F ?_
      have : vmGa x * (vmC x * ⟪F.N 2, x 0 - x 4⟫ + vmA x * ⟪F.N 2, x 6 - x 4⟫) = 0 := by
        rw [hphi, h]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hga.ne'
      · exact h
    · rw [lac_nB2 F hd]; ring

theorem lac_lf2D (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : vmGa x * vmC x + vmA x * a131nC2 x s < 0 ∨ (vmGa x * vmC x + vmA x * a131nC2 x s = 0 ∧ 1 < s)) :
    LexPos3 (-⟪F.N 2, lacU x⟫) (-⟪F.N 2, x 3 - x 4⟫) (-⟪F.N 2, x 0 - x 4⟫) := by
  have hga := vm_gamma_pos F hc hRA hd
  have g4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hphi := lac_phi2 F hc hRA hd
  rcases h with h | ⟨h, hs⟩
  · left
    have : ⟪F.N 2, lacU x⟫ < 0 := by
      refine lac_neg F ?_
      by_contra hn
      nlinarith only [hphi, mul_pos (neg_pos.2 g4) (neg_pos.2 h), mul_nonneg hga.le (not_lt.1 hn)]
    linarith
  · refine Or.inr ⟨?_, Or.inl ?_⟩
    · have : vmGa x * (vmC x * ⟪F.N 2, x 0 - x 4⟫ + vmA x * ⟪F.N 2, x 6 - x 4⟫) = 0 := by
        rw [hphi, h]; ring
      have h0 : vmC x * ⟪F.N 2, x 0 - x 4⟫ + vmA x * ⟪F.N 2, x 6 - x 4⟫ = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hga.ne'
        · exact h
      rw [lac_zero F h0]; ring
    · rw [lac_nB2 F hd]; nlinarith only [mul_pos (sub_pos.2 hs) (neg_pos.2 g4)]

theorem lac_lf6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hm : 0 < s + t - 1) :
    (0 ≤ (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t →
      LexPos3 ⟪F.N 6, lacU x⟫ ⟪F.N 6, x 3 - x 4⟫ ⟪F.N 6, x 0 - x 4⟫) ∧
    ((t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t < 0 →
      LexPos3 (-⟪F.N 6, lacU x⟫) (-⟪F.N 6, x 3 - x 4⟫) (-⟪F.N 6, x 0 - x 4⟫)) := by
  have hga := vm_gamma_pos F hc hRA hd
  have g4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have hphi := lac_phi6 F hc hRA hd
  have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · refine Or.inr ⟨?_, Or.inl (lac_nB6 F)⟩
      refine lac_zero F ?_
      have : (s + t - 1) * vmGa x * (vmC x * ⟪F.N 6, x 0 - x 4⟫ + vmA x * ⟪F.N 6, x 6 - x 4⟫) = 0 := by
        rw [hphi, ← h]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hmg.ne'
      · exact h
    · left
      refine lac_pos F ?_
      by_contra hn
      nlinarith only [hphi, mul_pos (neg_pos.2 g4) h, mul_nonneg hmg.le (neg_nonneg.2 (not_lt.1 hn))]
  · intro h
    left
    have : ⟪F.N 6, lacU x⟫ < 0 := by
      refine lac_neg F ?_
      by_contra hn
      nlinarith only [hphi, mul_pos (neg_pos.2 g4) (neg_pos.2 h), mul_nonneg hmg.le (not_lt.1 hn)]
    linarith

/-! #### facets with a fixed sign -/

theorem lac_f1 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 1, lacU x⟫ := by
  refine lac_pos F ?_
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have g4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  rw [F.inner_sub, F.inner_sub, F.zero 1 0 (by decide), F.zero 1 6 (by decide)]
  nlinarith only [mul_pos hC (neg_pos.2 g4), mul_pos hA (neg_pos.2 g4)]

theorem lac_f3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, lacU x⟫ < 0 := by
  refine lac_neg F ?_
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have g6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [F.inner_sub, F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]
  nlinarith only [mul_pos hA (neg_pos.2 g6)]

theorem lac_f4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, lacU x⟫ = 0 := by
  refine lac_zero F ?_
  rw [F.inner_sub, F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
  ring

theorem lac_f5 (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) : 0 < ⟪F.N 5, lacU x⟫ := by
  refine lac_pos F ?_
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  nlinarith only [mul_nonneg hC.le (j0la_f5pos F h4), mul_pos hA (j0la_fC5 F)]

theorem lac_f8 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, lacU x⟫ < 0 := by
  refine lac_neg F ?_
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have g0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  rw [F.inner_sub, F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
  nlinarith only [mul_pos hC (neg_pos.2 g0)]

theorem lac_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hx7 : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x) : 0 < ⟪F.N 7, lacU x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA hd
  have e := j0la_n7 F hc hRA hd
  have g4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have nC : ⟪F.N 7, x 6 - x 4⟫ = -F.f 7 (x 4) := by
    rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  refine lac_pos F ?_
  rw [nC, F.inner_sub]
  by_contra hn
  nlinarith only [e, hC, mul_pos (neg_pos.2 g4) (sub_pos.2 hx7), mul_nonneg hal.le (neg_nonneg.2 (not_lt.1 hn))]

/-! #### depths -/

theorem lac_b1pos (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < a131Be1 x := by
  have e : F.f 4 (x 1) - F.f 4 (x 4) = a131Al1 x * (F.f 4 (x 0) - F.f 4 (x 4)) +
      a131Be1 x * (F.f 4 (x 3) - F.f 4 (x 4)) + a131Ga1 x * (F.f 4 (x 6) - F.f 4 (x 4)) :=
    vm_expand F hc hRA hd 4 1
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have f1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  by_contra hn
  nlinarith only [e, f1, mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 f3.le)]

private theorem lac_z1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hs1 : 1 ≤ s) : 1 < ⟪x 1 - x 4, lacU x⟫ := by
  rw [lac_ipu]
  have e : F.f 1 (x 1) - F.f 1 (x 4) = a131Al1 x * (F.f 1 (x 0) - F.f 1 (x 4)) +
      a131Be1 x * (F.f 1 (x 3) - F.f 1 (x 4)) + a131Ga1 x * (F.f 1 (x 6) - F.f 1 (x 4)) :=
    vm_expand F hc hRA hd 1 1
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  have nB := lac_nB F hd ht0 hs1 1 (F.zero 1 0 (by decide)) (F.neg 1 4 (by decide)) (F.neg 1 5 (by decide))
  have hb := lac_b1pos F hc hRA hd
  have g4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  have : a131Al1 x + a131Ga1 x > 1 := by
    by_contra hn
    nlinarith only [e, mul_pos hb (neg_pos.2 nB), mul_nonneg (neg_pos.2 g4).le (sub_nonneg.2 (not_lt.1 hn))]
  exact this

private theorem lac_b21 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4 : 1 ≤ oblX0 x 4) : a131Be1 x < vmBe x := by
  have ex : ∀ v : Fin 7, F.f 4 (x v) = (⟪x v - x 4, x 3 - x 4⟫ / vmB x) * F.f 4 (x 3) := by
    intro v
    have e := vm_expand F hc hRA hd 4 v
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
    simp only [sub_zero, mul_zero, add_zero] at e
    linarith
  have e1 : F.f 4 (x 1) = a131Be1 x * F.f 4 (x 3) := ex 1
  have e2 : F.f 4 (x 2) = vmBe x * F.f 4 (x 3) := ex 2
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  -- obl relation
  have q4 := fac_eval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at q4
  have b4pos : 0 < oblX2 x 4 := by
    have q := fac_eval F 1 4
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at q
    simp only [sub_self, mul_zero, add_zero, zero_add, sub_zero] at q
    have g4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
    have g2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    by_contra hn
    nlinarith only [g4, q, mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 g2.le)]
  have c4 := lac_c4pos F
  have f1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  simp only [zero_sub] at q4
  have hlt : F.f 4 (x 2) < F.f 4 (x 1) := by
    by_contra hn
    nlinarith only [q4, mul_nonneg b4pos.le (sub_nonneg.2 (not_lt.1 hn)), mul_pos (neg_pos.2 f1) (by linarith : 0 < oblX0 x 4 + oblX6 x 4 - 1)]
  rw [e1, e2] at hlt
  by_contra hn
  nlinarith only [hlt, mul_nonneg (neg_nonneg.2 f3.le) (sub_nonneg.2 (not_lt.1 hn))]

private theorem lac_z21 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hs1 : 1 ≤ s) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    ⟪x 1 - x 4, lacU x⟫ < vmAl x + vmGa x := by
  rw [lac_ipu]
  have hb21 := lac_b21 F hc hRA hd h4
  have ex : ∀ k : Fin 9, F.f k (x 2) - F.f k (x 1) =
      (vmAl x - a131Al1 x) * (F.f k (x 0) - F.f k (x 4)) + (vmBe x - a131Be1 x) * (F.f k (x 3) - F.f k (x 4)) +
      (vmGa x - a131Ga1 x) * (F.f k (x 6) - F.f k (x 4)) := by
    intro k
    have e2 : F.f k (x 2) - F.f k (x 4) = vmAl x * (F.f k (x 0) - F.f k (x 4)) +
      vmBe x * (F.f k (x 3) - F.f k (x 4)) + vmGa x * (F.f k (x 6) - F.f k (x 4)) := vm_expand F hc hRA hd k 2
    have e1 : F.f k (x 1) - F.f k (x 4) = a131Al1 x * (F.f k (x 0) - F.f k (x 4)) +
      a131Be1 x * (F.f k (x 3) - F.f k (x 4)) + a131Ga1 x * (F.f k (x 6) - F.f k (x 4)) := vm_expand F hc hRA hd k 1
    linear_combination e2 - e1
  have E1 := ex 5
  have E2 := ex 0
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at E1
  rw [F.zero 0 1 (by decide), F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at E2
  have g50 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have g06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have g04v := lac_g0 F
  have g54v := j0la_f5v F 4
  have g53v := j0la_f5v F 3
  have g55v := j0la_f5v F 5
  have c4 := lac_c4pos F
  have a3 : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
      calc x 3 = x 0 + (x 3 - x 0) := by abel
        _ = _ := by rw [hd]; abel
    have ha := oblX0_comb' (v := 3) (a := 4) (b := 5) h3
    have hD : det24 x ≠ 0 := by
      intro h; norm_num [oblX0, h] at h4
    have a0 : oblX0 x 0 = 1 := by simp only [oblX0]; exact div_self hD
    rw [a0] at ha
    linarith
  -- q5 <= 0 and q0 < 0
  have q5 : F.f 5 (x 3) - F.f 5 (x 4) ≤ 0 := by
    rw [g53v, g54v, a3]
    nlinarith only [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h4), mul_nonneg ht0.le (sub_nonneg.2 h5),
      mul_nonneg (neg_pos.2 g50).le (add_nonneg (mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h4))
        (mul_nonneg ht0.le (sub_nonneg.2 h5)))]
  have q0 := lac_nB F hd ht0 hs1 0 (F.zero 0 0 (by decide)) (F.neg 0 4 (by decide)) (F.neg 0 5 (by decide))
  have Dl : (F.f 5 (x 0) - F.f 5 (x 4)) * (F.f 0 (x 6) - F.f 0 (x 4)) - F.f 5 (x 4) * F.f 0 (x 4) < 0 := by
    rw [g54v, g04v]
    have : (F.f 5 (x 0) - oblX0 x 4 * F.f 5 (x 0)) * (F.f 0 (x 6) - oblX6 x 4 * F.f 0 (x 6)) -
      oblX0 x 4 * F.f 5 (x 0) * (oblX6 x 4 * F.f 0 (x 6)) =
      (F.f 5 (x 0) * F.f 0 (x 6)) * (1 - oblX0 x 4 - oblX6 x 4) := by ring
    rw [this]
    nlinarith only [h4, mul_pos (neg_pos.2 g50) (neg_pos.2 g06), mul_pos (mul_pos (neg_pos.2 g50) (neg_pos.2 g06)) c4]
  set dA := vmAl x - a131Al1 x with hdA
  set dB := vmBe x - a131Be1 x with hdB
  set dC := vmGa x - a131Ga1 x with hdC
  have hdB0 : 0 < dB := by rw [hdB]; linarith
  have key : (dA + dC) * ((F.f 5 (x 0) - F.f 5 (x 4)) * (F.f 0 (x 6) - F.f 0 (x 4)) -
      F.f 5 (x 4) * F.f 0 (x 4)) =
      -dB * ((F.f 5 (x 3) - F.f 5 (x 4)) * F.f 0 (x 6) + (F.f 0 (x 3) - F.f 0 (x 4)) * F.f 5 (x 0)) := by
    linear_combination (-(F.f 0 (x 6))) * E1 + (-(F.f 5 (x 0))) * E2
  have hB : 0 < (F.f 5 (x 3) - F.f 5 (x 4)) * F.f 0 (x 6) + (F.f 0 (x 3) - F.f 0 (x 4)) * F.f 5 (x 0) := by
    nlinarith only [mul_nonneg (neg_nonneg.2 q5) (neg_pos.2 g06).le, mul_pos (neg_pos.2 q0) (neg_pos.2 g50)]
  have : 0 < dA + dC := by
    by_contra hn
    have p1 := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) Dl.le
    nlinarith only [mul_pos hdB0 hB, key, p1]
  have e3 : vmAl x + vmGa x - (a131Al1 x + a131Ga1 x) = dA + dC := by rw [hdA, hdC]; ring
  show a131Al1 x + a131Ga1 x < vmAl x + vmGa x
  linarith

/-! #### rim lex facts -/

private theorem lac_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x) (hB : 0 < vmB x)
    (hC : 0 < vmC x) (hal : 0 < vmAl x) (hga : 0 < vmGa x) (ht0 : 0 < t) (hm : 0 < s + t - 1)
    (hs1 : 1 ≤ s) :
    LexLt3 (lexZ F lacL (lacFr x) 6) (lexZ F lacL (lacFr x) 0) ∧
    LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 6) ∧
    LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 2) ∧
    LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 5) ∧
    LexLt3 (lexZ F lacL (lacFr x) 0) (lexZ F lacL (lacFr x) 5) := by
  obtain ⟨z0, z3, z4, z5, z6⟩ := lac_z I hA hC ht0
  have z2 := lac_z2 (x := x)
  have hmt : 0 < (s + t - 1) / t := div_pos hm ht0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lac_lt, z0, z6]; ips I; exact Or.inr ⟨by ring, Or.inr ⟨by ring, by linarith⟩⟩
  · rw [lac_lt, z3, z6]; ips I; left; linarith
  · rw [lac_lt, z3, z2]; left; linarith
  · rw [lac_lt, z3, z5]; left; linarith
  · rw [lac_lt, z0, z5]; ips I
    rcases eq_or_lt_of_le hs1 with h | h
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [← h]; field_simp; ring
      · have : 0 < 1 / t * vmB x := by positivity
        linarith
    · left
      have : 1 < (s + t - 1) / t := by rw [lt_div_iff₀ ht0]; linarith
      linarith

private theorem lac_lex01 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x) (hC : 0 < vmC x)
    (ht0 : 0 < t) (h : 1 < ⟪x 1 - x 4, lacU x⟫) :
    LexLt3 (lexZ F lacL (lacFr x) 0) (lexZ F lacL (lacFr x) 1) := by
  obtain ⟨z0, -⟩ := lac_z I hA hC ht0
  rw [lac_lt, z0]; left; linarith

private theorem lac_lex12 (F : S0xFac 9 s0x_S24 x) (h : ⟪x 1 - x 4, lacU x⟫ < vmAl x + vmGa x) :
    LexLt3 (lexZ F lacL (lacFr x) 1) (lexZ F lacL (lacFr x) 2) := by
  rw [lac_lt, lac_z2]; left; linarith

private theorem lac_lex02 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x) (hC : 0 < vmC x)
    (ht0 : 0 < t) (h : 1 < vmAl x + vmGa x) :
    LexLt3 (lexZ F lacL (lacFr x) 0) (lexZ F lacL (lacFr x) 2) := by
  obtain ⟨z0, -⟩ := lac_z I hA hC ht0
  rw [lac_lt, z0, lac_z2]; left; linarith

private theorem lac_alpha1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : 1 ≤ s) (hS2 : vmGa x * vmC x + vmA x * a131nC2 x s ≤ 0) : 1 < vmAl x + vmGa x := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hb := j0la_beta_pos F hc hRA hd
  have hga := vm_gamma_pos F hc hRA hd
  unfold a131nC2 at hS2
  nlinarith only [hA, hS2, hga, mul_nonneg (sub_nonneg.2 hs1) hb.le, mul_nonneg hA.le (mul_nonneg (sub_nonneg.2 hs1) hb.le),
    mul_pos hga hC]

theorem a131_LAC (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : 1 ≤ s) (hx7 : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x)
    (hband : ¬ (a131nC2 x s < 0 ∧ 0 < oblX6 x 4 ∧ oblX6 x 4 < 1 ∧ -a131nC2 x s * vmA x ≤ vmGa x * vmC x ∧
      oblX6 x 4 * vmC x ≤ (1 - oblX6 x 4) * vmA x))
 : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA' hd
  have hga := vm_gamma_pos F hc hRA' hd
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨l60, l36, l32, l35, l05⟩ := lac_lex F I hA hB hC hal hga ht0 hm hs1
  have l01 := lac_lex01 F I hA hC ht0 (lac_z1 F hc hRA' hd ht0 hs1)
  have l12 := lac_lex12 F (lac_z21 F hc hRA' hd ht0 hs1 h4 h5)
  have f1 := lac_f1 F
  have f3 := lac_f3 F
  have f4 := lac_f4 F
  have f5 := lac_f5 F h4
  have f7 := lac_f7 F hc hRA' hd hx7
  have f8 := lac_f8 F
  obtain ⟨l6U, l6D⟩ := lac_lf6 F hc hRA' hd hm
  by_cases h0U : 0 < oblX6 x 4 * (vmA x + vmC x) - vmA x
  · have l0 := lac_lf0U F h0U
    by_cases h2U : (0 < vmGa x * vmC x + vmA x * a131nC2 x s ∨
        (vmGa x * vmC x + vmA x * a131nC2 x s = 0 ∧ s = 1))
    · have l2 := lac_lf2U F hc hRA' hd hs1 h2U
      by_cases h6U : 0 ≤ (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t
      · exact lexAny_of_view F lacL (lacFr x) lacR6
          ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) ({3, 4, 8} : Finset (Fin 9))
          [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos), (7, 0, SignType.pos),
            (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨f1, f3, f5, f7, f8, f4⟩ [] trivial
          [(0, true), (2, true), (6, true)] ⟨l0, l2, l6U h6U⟩
          [[(3, 6)], [(3, 5)], [(6, 0)]] ⟨l36, l35, l60⟩ (by decide)
      · exact lexAny_of_view F lacL (lacFr x) lacR5
          ({0, 1, 2, 5, 7} : Finset (Fin 9)) ({3, 4, 6, 8} : Finset (Fin 9))
          [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos), (7, 0, SignType.pos),
            (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨f1, f3, f5, f7, f8, f4⟩ [] trivial
          [(0, true), (2, true), (6, false)] ⟨l0, l2, l6D (not_le.1 h6U)⟩
          [[(3, 6)], [(6, 0)], [(3, 2)], [(0, 5), (2, 5)]] ⟨l36, l60, l32, Or.inl l05⟩ (by decide)
    · have h2D : vmGa x * vmC x + vmA x * a131nC2 x s < 0 ∨
          (vmGa x * vmC x + vmA x * a131nC2 x s = 0 ∧ 1 < s) := by
        rcases lt_trichotomy (vmGa x * vmC x + vmA x * a131nC2 x s) 0 with h | h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          rcases eq_or_lt_of_le hs1 with h' | h'
          · exact absurd (Or.inr ⟨h, h'.symm⟩) h2U
          · exact h'
        · exact absurd (Or.inl h) h2U
      have l2 := lac_lf2D F hc hRA' hd h2D
      have l02 := lac_lex02 F I hA hC ht0 (lac_alpha1 F hc hRA' hd hs1 (by rcases h2D with h | h <;> first | exact h.le | exact h.1.le))
      by_cases h6U : 0 ≤ (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t
      · exact lexAny_of_view F lacL (lacFr x) lacR4
          ({0, 1, 5, 6, 7} : Finset (Fin 9)) ({2, 3, 4, 8} : Finset (Fin 9))
          [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos), (7, 0, SignType.pos),
            (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨f1, f3, f5, f7, f8, f4⟩ [] trivial
          [(0, true), (2, false), (6, true)] ⟨l0, l2, l6U h6U⟩
          [[(3, 5)], [(3, 6)], [(6, 0)], [(0, 2), (5, 2)]] ⟨l35, l36, l60, Or.inl l02⟩ (by decide)
      · exact lexAny_of_view F lacL (lacFr x) lacR3
          ({0, 1, 5, 7} : Finset (Fin 9)) ({2, 3, 4, 6, 8} : Finset (Fin 9))
          [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos), (7, 0, SignType.pos),
            (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨f1, f3, f5, f7, f8, f4⟩ [] trivial
          [(0, true), (2, false), (6, false)] ⟨l0, l2, l6D (not_le.1 h6U)⟩
          [[(3, 6)], [(6, 0)], [(3, 2)]] ⟨l36, l60, l32⟩ (by decide)
  · have h0D := not_lt.1 h0U
    have l0 := lac_lf0D F hd ht0 hs1 h0D
    have hS2 := lac_K1 F hc hRA' hd ht0 hband h0D
    have h2D : vmGa x * vmC x + vmA x * a131nC2 x s < 0 ∨
        (vmGa x * vmC x + vmA x * a131nC2 x s = 0 ∧ 1 < s) := Or.inl hS2
    have l2 := lac_lf2D F hc hRA' hd h2D
    have l1 := lac_lex01 F I hA hC ht0 (lac_z1 F hc hRA' hd ht0 hs1)
    by_cases h6U : 0 ≤ (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t
    · exact lexAny_of_view F lacL (lacFr x) lacR2
        ({1, 5, 6, 7} : Finset (Fin 9)) ({0, 2, 3, 4, 8} : Finset (Fin 9))
        [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos), (7, 0, SignType.pos),
          (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨f1, f3, f5, f7, f8, f4⟩ [] trivial
        [(0, false), (2, false), (6, true)] ⟨l0, l2, l6U h6U⟩
        [[(3, 5)], [(3, 6)], [(6, 0)], [(0, 1), (2, 1)], [(1, 2), (5, 2)]]
        ⟨l35, l36, l60, Or.inl l1, Or.inl l12⟩ (by decide)
    · exact lexAny_of_view F lacL (lacFr x) lacR1
        ({1, 5, 7} : Finset (Fin 9)) ({0, 2, 3, 4, 6, 8} : Finset (Fin 9))
        [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos), (7, 0, SignType.pos),
          (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨f1, f3, f5, f7, f8, f4⟩ [] trivial
        [(0, false), (2, false), (6, false)] ⟨l0, l2, l6D (not_le.1 h6U)⟩
        [[(3, 6)], [(6, 0)], [(3, 2)], [(0, 1), (2, 1)]] ⟨l36, l60, l32, Or.inl l1⟩ (by decide)

end Minimality.T24.OSpec
