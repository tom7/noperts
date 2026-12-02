module

public import Minimality.Type24OffOB1K0QDefs

/-!
# Type24OffOB1K0QC

Right-angle chord-64 residue of ResK0K, Carbon A126 items 3-4 (exact-checked: nopert229 notes/RISK-OFFOB1-1201.md A126 CHECK 2, 0 failures on 575k points): lexAny_of_Q_057, lexAny_of_Q_02567, lexAny_of_Q_0567. Used lexAny_of_view with L = qL and fr = qFr, and a 5-rim or 6-rim per cell. Facet facts: f3 and f4 are +, f7 is -, f8 is 0 at levels 0 and 1 and + at level 2. All level-1 depths come from the identities <x_v - x4, qU> = 0, -1, -1, -(beta2+gamma2), -qBG, and t<x5-x4, qU> = -1 for v = 0, 3, 6, 2, 1, 5. The rim clauses are z6<z1 (from qBG<1), z3<z6 (tie at level 1, decided at level 2 by -C), z2<z3 (from hk7), z6<z0, and z5<z0 for 02567. For 0567 they are z5<z3 (strict at level 1 if t<1; at t=1 decided at level 3 by (s+t-1)A/t > 0), z2<z3, z2<z0. Rims are (0,1,6,3,2), (0,1,6,3,5) and (0,1,6,3,5,2). The cnfRU check passed by decide. (workflow ra-q-ties-v5: haiku:PARTIAL -> sonnet:PROVED).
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



def qRim057 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 2]
def qRim02567 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def qRim0567 : ZMod 6 → Fin 7 := ![0, 1, 6, 3, 5, 2]

theorem qc_key (F : S0xFac 9 s0x_S24 x) (y : ℝ³) :
    ⟪y, qU x⟫ = -(⟪y, x 3 - x 4⟫ / vmB x) - ⟪y, x 6 - x 4⟫ / vmC x := by
  unfold qU; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring

theorem qc_vals (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, qU x⟫ = 0 ∧ ⟪x 3 - x 4, qU x⟫ = -1 ∧ ⟪x 6 - x 4, qU x⟫ = -1 ∧
      ⟪x 2 - x 4, qU x⟫ = -(vmBe x + vmGa x) ∧ ⟪x 1 - x 4, qU x⟫ = -qBG x ∧
      t * ⟪x 5 - x 4, qU x⟫ = -1 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hB' : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have v0 : ⟪x 0 - x 4, qU x⟫ = 0 := by rw [qc_key F, hRA, hAC]; simp
  have v3 : ⟪x 3 - x 4, qU x⟫ = -1 := by rw [qc_key F, hB', hBC]; field_simp; simp
  have v6 : ⟪x 6 - x 4, qU x⟫ = -1 := by rw [qc_key F, hCB, hC']; field_simp; simp
  refine ⟨v0, v3, v6, ?_, ?_, ?_⟩
  · rw [qc_key F]; unfold vmBe vmGa; ring
  · rw [qc_key F]; unfold qBG; ring
  · have e := congrArg (fun w => ⟪w, qU x⟫) (w_t5 hdec)
    simp only [inner_add_left, real_inner_smul_left] at e
    rw [v3, v0] at e; linarith

theorem qc_L1 (F : S0xFac 9 s0x_S24 x) {v w : Fin 7} (h : ⟪x v, qU x⟫ < ⟪x w, qU x⟫) :
    LexLt3 (lexZ F qL (qFr x) v) (lexZ F qL (qFr x) w) := by
  show LexLt3 (⟪x v, qU x⟫, ⟪x v, x 6 - x 4⟫, ⟪x v, x 4 - x 0⟫) (⟪x w, qU x⟫, ⟪x w, x 6 - x 4⟫, ⟪x w, x 4 - x 0⟫)
  unfold LexLt3 LexPos3; dsimp only; left; linarith

theorem qc_L2 (F : S0xFac 9 s0x_S24 x) {v w : Fin 7} (h1 : ⟪x v, qU x⟫ = ⟪x w, qU x⟫)
    (h2 : ⟪x v, x 6 - x 4⟫ < ⟪x w, x 6 - x 4⟫) :
    LexLt3 (lexZ F qL (qFr x) v) (lexZ F qL (qFr x) w) := by
  show LexLt3 (⟪x v, qU x⟫, ⟪x v, x 6 - x 4⟫, ⟪x v, x 4 - x 0⟫) (⟪x w, qU x⟫, ⟪x w, x 6 - x 4⟫, ⟪x w, x 4 - x 0⟫)
  unfold LexLt3 LexPos3; dsimp only; right
  exact ⟨by linarith, Or.inl (by linarith)⟩

theorem qc_L3 (F : S0xFac 9 s0x_S24 x) {v w : Fin 7} (h1 : ⟪x v, qU x⟫ = ⟪x w, qU x⟫)
    (h2 : ⟪x v, x 6 - x 4⟫ = ⟪x w, x 6 - x 4⟫) (h3 : ⟪x v, x 4 - x 0⟫ < ⟪x w, x 4 - x 0⟫) :
    LexLt3 (lexZ F qL (qFr x) v) (lexZ F qL (qFr x) w) := by
  show LexLt3 (⟪x v, qU x⟫, ⟪x v, x 6 - x 4⟫, ⟪x v, x 4 - x 0⟫) (⟪x w, qU x⟫, ⟪x w, x 6 - x 4⟫, ⟪x w, x 4 - x 0⟫)
  unfold LexLt3 LexPos3; dsimp only; right
  exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

theorem qc_cmp {v w : Fin 7} (h : ⟪x v - x 4, qU x⟫ < ⟪x w - x 4, qU x⟫) : ⟪x v, qU x⟫ < ⟪x w, qU x⟫ := by
  rw [inner_sub_left, inner_sub_left] at h; linarith

theorem qc_eq {v w : Fin 7} (h : ⟪x v - x 4, qU x⟫ = ⟪x w - x 4, qU x⟫) : ⟪x v, qU x⟫ = ⟪x w, qU x⟫ := by
  rw [inner_sub_left, inner_sub_left] at h; linarith

theorem qc_pair (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, qU x⟫ = -((F.f k (x 3) - F.f k (x 4)) / vmB x) - (F.f k (x 6) - F.f k (x 4)) / vmC x := by
  unfold qU
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]; ring

theorem qc_f3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, qU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [qc_pair, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  have : 0 < -(F.f 3 (x 6)) / vmC x := div_pos (neg_pos.2 f6) hC
  have e : -((0 - 0) / vmB x) - (F.f 3 (x 6) - 0) / vmC x = -(F.f 3 (x 6)) / vmC x := by ring
  rw [e]; exact this

theorem qc_f4 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, qU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [qc_pair, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
  have : 0 < -(F.f 4 (x 3)) / vmB x := div_pos (neg_pos.2 f3) hB
  have e : -((F.f 4 (x 3) - 0) / vmB x) - (0 - 0) / vmC x = -(F.f 4 (x 3)) / vmB x := by ring
  rw [e]; exact this

theorem qc_f7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, qU x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rw [qc_pair, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
  have e : -((0 - F.f 7 (x 4)) / vmB x) - (0 - F.f 7 (x 4)) / vmC x =
      F.f 7 (x 4) * (1 / vmB x + 1 / vmC x) := by ring
  rw [e]; exact mul_neg_of_neg_of_pos f4 (by positivity)

theorem qc_f8 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, qU x⟫ = 0 := by
  rw [qc_pair, F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring

theorem qc_f8b (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
  rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring

theorem qc_f8c (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

theorem qc_l60 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LexLt3 (lexZ F qL (qFr x) 6) (lexZ F qL (qFr x) 0) := by
  obtain ⟨v0, v3, v6, v2, v1, v5⟩ := qc_vals F hc hRA hdec
  exact qc_L1 F (qc_cmp (by rw [v0, v6]; norm_num))

theorem qc_l36 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LexLt3 (lexZ F qL (qFr x) 3) (lexZ F qL (qFr x) 6) := by
  obtain ⟨v0, v3, v6, v2, v1, v5⟩ := qc_vals F hc hRA hdec
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  refine qc_L2 F (qc_eq (by rw [v3, v6])) ?_
  have : ⟪x 6 - x 3, x 6 - x 4⟫ = vmC x := by
    rw [show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel, inner_sub_left, hBC]
    show vmC x - 0 = vmC x
    ring
  rw [inner_sub_left] at this; linarith

theorem qc_l23 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x) : LexLt3 (lexZ F qL (qFr x) 2) (lexZ F qL (qFr x) 3) := by
  obtain ⟨v0, v3, v6, v2, v1, v5⟩ := qc_vals F hc hRA hdec
  have hal := vm_alpha_pos F hc hRA hdec
  have hk : 0 < vmBe x + vmGa x - 1 := by
    unfold wKap7 at hk7; exact (div_pos_iff_of_pos_right hal).1 hk7
  exact qc_L1 F (qc_cmp (by rw [v2, v3]; linarith))

theorem qc_l20 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x) : LexLt3 (lexZ F qL (qFr x) 2) (lexZ F qL (qFr x) 0) := by
  obtain ⟨v0, v3, v6, v2, v1, v5⟩ := qc_vals F hc hRA hdec
  have hal := vm_alpha_pos F hc hRA hdec
  have hk : 0 < vmBe x + vmGa x - 1 := by
    unfold wKap7 at hk7; exact (div_pos_iff_of_pos_right hal).1 hk7
  exact qc_L1 F (qc_cmp (by rw [v2, v0]; linarith))

theorem qc_l61 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbg : qBG x < 1) : LexLt3 (lexZ F qL (qFr x) 6) (lexZ F qL (qFr x) 1) := by
  obtain ⟨v0, v3, v6, v2, v1, v5⟩ := qc_vals F hc hRA hdec
  exact qc_L1 F (qc_cmp (by rw [v1, v6]; linarith))

theorem qc_l50 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) : LexLt3 (lexZ F qL (qFr x) 5) (lexZ F qL (qFr x) 0) := by
  obtain ⟨v0, v3, v6, v2, v1, v5⟩ := qc_vals F hc hRA hdec
  refine qc_L1 F (qc_cmp ?_)
  rw [v0]
  by_contra hn
  nlinarith [mul_nonneg ht0.le (not_lt.1 hn)]

theorem qc_l53 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t) (ht1 : t ≤ 1) :
    LexLt3 (lexZ F qL (qFr x) 5) (lexZ F qL (qFr x) 3) := by
  obtain ⟨v0, v3, v6, v2, v1, v5⟩ := qc_vals F hc hRA hdec
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have e5 : ∀ y : ℝ³, t * ⟪x 5 - x 4, y⟫ = ⟪x 3 - x 4, y⟫ + (s + t - 1) * ⟪x 0 - x 4, y⟫ := by
    intro y
    have e := congrArg (fun w => ⟪w, y⟫) (w_t5 hdec)
    simp only [inner_add_left, real_inner_smul_left] at e
    exact e
  rcases lt_or_eq_of_le ht1 with h | h
  · refine qc_L1 F (qc_cmp ?_)
    rw [v3]
    by_contra hn
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 (not_lt.1 hn))]
  · subst h
    have l1 : ⟪x 5 - x 4, qU x⟫ = ⟪x 3 - x 4, qU x⟫ := by rw [v3]; linarith
    have e6 := e5 (x 6 - x 4)
    rw [hBC, hAC] at e6
    have l2 : ⟪x 5 - x 4, x 6 - x 4⟫ = ⟪x 3 - x 4, x 6 - x 4⟫ := by rw [hBC]; linarith
    have e4 := e5 (x 4 - x 0)
    have hn : ⟪x 0 - x 4, x 4 - x 0⟫ = -vmA x := by
      rw [show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_right, hA']
    have hb : ⟪x 3 - x 4, x 4 - x 0⟫ = 0 := by
      rw [show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_right, real_inner_comm, hRA]; simp
    rw [hn, hb] at e4
    refine qc_L3 F (qc_eq l1) ?_ ?_
    · rw [inner_sub_left, inner_sub_left] at l2; linarith
    · have : ⟪x 5 - x 4, x 4 - x 0⟫ < 0 := by nlinarith
      rw [show x 3 - x 4 = x 3 - x 4 from rfl, inner_sub_left, inner_sub_left] at *
      linarith

/-- General form of `lexAny_of_Q_057_proof`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3`. -/
theorem lexAny_of_Q_057_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : 0 < ⟪F.N 6, qU x⟫)
    (hbg : qBG x < 1)
    : Gen.LexAny F := by
  have a := qc_l61 F hc hRA hdec hbg
  have b := qc_l36 F hc hRA hdec
  have c := qc_l23 F hc hRA hdec hk7
  have d := qc_l60 F hc hRA hdec
  exact lexAny_of_view F qL (qFr x) qRim057 ({1, 2, 3, 4, 6, 8} : Finset (Fin 9)) ({0, 5, 7} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qc_f3 F, qc_f4 F, h5, h6, qc_f7 F, qc_f8 F, qc_f8b F, qc_f8c F⟩
    [] trivial [] trivial [[(6, 1)], [(3, 6)], [(2, 3)], [(6, 0)]] ⟨a, b, c, d⟩ (by decide)

theorem lexAny_of_Q_057_proof (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0) (h1 : 0 < ⟪F.N 1, qU x⟫) (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0) (h6 : 0 < ⟪F.N 6, qU x⟫)
    (hbg : qBG x < 1) : Gen.LexAny F :=
  lexAny_of_Q_057_g F hc hRA hdec hk7 h0 h1 h2 h5 h6 hbg

/-- General form of `lexAny_of_Q_02567_proof`: drops the unused hypotheses `hkJ hs hst hDK hB3 hk7`. -/
theorem lexAny_of_Q_02567_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : ⟪F.N 2, qU x⟫ < 0)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (hbg : qBG x < 1)
    : Gen.LexAny F := by
  have a := qc_l61 F hc hRA hdec hbg
  have b := qc_l36 F hc hRA hdec
  have c := qc_l50 F hc hRA hdec ht0
  have d := qc_l60 F hc hRA hdec
  exact lexAny_of_view F qL (qFr x) qRim02567 ({1, 3, 4, 8} : Finset (Fin 9)) ({0, 2, 5, 6, 7} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .pos), (2, 0, .neg), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .neg),
      (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qc_f3 F, qc_f4 F, h5, h6, qc_f7 F, qc_f8 F, qc_f8b F, qc_f8c F⟩
    [] trivial [] trivial [[(6, 1)], [(3, 6)], [(5, 0)], [(6, 0)]] ⟨a, b, c, d⟩ (by decide)

theorem lexAny_of_Q_02567_proof (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0) (h1 : 0 < ⟪F.N 1, qU x⟫) (h2 : ⟪F.N 2, qU x⟫ < 0)
    (h5 : ⟪F.N 5, qU x⟫ < 0) (h6 : ⟪F.N 6, qU x⟫ < 0)
    (hbg : qBG x < 1) : Gen.LexAny F :=
  lexAny_of_Q_02567_g F hc hRA hdec ht0 h0 h1 h2 h5 h6 hbg

/-- General form of `lexAny_of_Q_0567_proof`: drops the unused hypotheses `hkJ hDK hB3`. -/
theorem lexAny_of_Q_0567_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s)
    (ht0 : 0 < t)
    (hst : 1 < s + t)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1)
    (hbg : qBG x < 1)
    : Gen.LexAny F := by
  have a := qc_l61 F hc hRA hdec hbg
  have b := qc_l36 F hc hRA hdec
  have c := qc_l53 F hc hRA hdec hs ht0 hst ht1
  have d := qc_l60 F hc hRA hdec
  have e := qc_l23 F hc hRA hdec hk7
  have f := qc_l20 F hc hRA hdec hk7
  exact lexAny_of_view F qL (qFr x) qRim0567 ({1, 2, 3, 4, 8} : Finset (Fin 9)) ({0, 5, 6, 7} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .neg),
      (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qc_f3 F, qc_f4 F, h5, h6, qc_f7 F, qc_f8 F, qc_f8b F, qc_f8c F⟩
    [] trivial [] trivial [[(6, 1)], [(3, 6)], [(5, 3)], [(6, 0)], [(2, 3)], [(2, 0)]] ⟨a, b, c, d, e, f⟩ (by decide)


theorem lexAny_of_Q_0567_proof (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0) (h1 : 0 < ⟪F.N 1, qU x⟫) (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0) (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1) (hbg : qBG x < 1) : Gen.LexAny F :=
  lexAny_of_Q_0567_g F hc hRA hdec hs ht0 hst hk7 h0 h1 h2 h5 h6 ht1 hbg

theorem lexAny_of_Q_057 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : 0 < ⟪F.N 6, qU x⟫)
    (hbg : qBG x < 1) : Gen.LexAny F :=
  lexAny_of_Q_057_proof F hkJ hc hRA hdec hs ht0 hst hDK hB3 hk7 h0 h1 h2 h5 h6 hbg

theorem lexAny_of_Q_02567 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : ⟪F.N 2, qU x⟫ < 0)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (hbg : qBG x < 1) : Gen.LexAny F :=
  lexAny_of_Q_02567_proof F hkJ hc hRA hdec hs ht0 hst hDK hB3 hk7 h0 h1 h2 h5 h6 hbg

theorem lexAny_of_Q_0567 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1) (hbg : qBG x < 1) : Gen.LexAny F :=
  lexAny_of_Q_0567_proof F hkJ hc hRA hdec hs ht0 hst hDK hB3 hk7 h0 h1 h2 h5 h6 ht1 hbg

end Minimality.T24.OSpec
