module

public import Minimality.Type24OffOB1Res50
public import Minimality.Type24OffOB1K0G1C1L

/-!
# Type24OffOB1Res51

All51: All50 with the c1 = 1 part of the G1 residue (Nar6) closed by the sign letters L16 (F0g >= 0, mu > 1) and L63 (F0g < 0, B b2 < C); the residue K0G1Nar7 is Nar6 with (mu = 1) or (F0g < 0 and C <= B b2) or the wall branch C c1 = B b1. open24Rupert_of_split_All51 (h1 : OpenOB1) (h2 : OpenSpecialAll51).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false



open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.K0fc

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Nar6 (`c1 = 1`) together with what the letters L16 / L63 do not cover: `mu = 1` (stated frame-free as
`x 2 - x 6 = x 5 - x 4`), or `F0g < 0` with `C <= B b2`, or the wall branch `C c1 = B b1`. -/
def K0G1Nar7 (F : S0xFac 9 s0x_S24 x) : Prop :=
  K0G1Nar6 F ∧ (x 2 - x 6 = x 5 - x 4 ∨
    ∃ a1 b1 c1 a2 b2 g p q : ℝ,
      x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4) ∧
      x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4) ∧
      x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) ∧
      (((a1 - 1) * (1 + b2) + (1 - a2) * (b1 + c1) < 0 ∧ vmC x ≤ vmB x * b2) ∨
        vmC x * c1 = vmB x * b1))

/-- The three new literals of Nar7 are jointly satisfiable (sample `a1 = 1/2, b1 = 1/2, c1 = 1, a2 = 1/2,
b2 = 1, p = q = 1/2`, `A = B = C = 1`, satisfying `P01 = 0`). -/
example : ((1 / 2 : ℝ) - 1) * (1 + 1) + (1 - 1 / 2) * (1 / 2 + 1) < 0 ∧ (1 : ℝ) ≤ 1 * 1 ∧
    1 * (1 / 2 : ℝ) * (1 - 1 / 2) - 1 * (1 / 2) * (1 / 2) = 0 := by norm_num

theorem k0r51_X23 (F : S0xFac 9 s0x_S24 x) (hX : oblX2 x 3 ≤ 1) {a1 b1 mu p q : ℝ} (hb1 : 0 < b1)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4))
    (hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4)) :
    0 ≤ mu * (a1 * q - b1 * p) - a1 - b1 := by
  have n := k0nar5_wall_N1 F hX
  rw [F.inner_sub] at n
  have u1 := F.neg 1 4 (by decide)
  have e10 := k0t1b_fv F 1 0 1 0 0 k0t1b_hv0 (by decide)
  have e16 := k0t1b_fv F 1 6 0 0 1 k0t1b_hv6 (by decide)
  have e11 := k0t1b_fv F 1 1 a1 b1 1 hx1 (by decide)
  have L := k0fc_f_lin F 1 2 (mu * p) (mu * q) 1 hx2
  have f0 : F.f 1 (x 0) = 0 := by linarith only [e10]
  have f6 : F.f 1 (x 6) = 0 := by linarith only [e16]
  rw [f0, f6] at e11 L
  have key : b1 * (F.f 1 (x 3) - F.f 1 (x 2)) = (-F.f 1 (x 4)) * (mu * (a1 * q - b1 * p) - a1 - b1) := by
    linear_combination (1 - mu * q) * e11 + (-b1) * L
  by_contra h; push Not at h
  nlinarith [mul_pos (neg_pos.2 u1) (neg_pos.2 h), mul_nonneg hb1.le n]

set_option maxHeartbeats 2000000 in
theorem k0r51_c1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hX : oblX2 x 3 ≤ 1) (hN : K0G1Nar6 F) : Gen.LexAny F ∨ K0G1Nar7 F := by
  have hN' := hN
  obtain ⟨⟨hga, a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5, hlt, hP, hcw, -⟩, hc1'⟩ := hN'
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨hAp, hBp, hCp⟩ := vm_ABC_pos F
  obtain ⟨hq1, hp1, hpq⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hg1 : g = 1 := by rw [← hGa]; exact hga
  have hc1 : c1 = 1 := by
    have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
    rw [(I 1).2.2] at hc1'
    simp only [k0fc_cC, vmC] at hc1'
    simp at hc1'
    have : c1 * vmC x = 1 * vmC x := by simpa [vmC] using hc1'
    exact mul_right_cancel₀ hCp.ne' this
  have h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2, hg1]; module
  have hmu' : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2]; module
  have hDKe := k0_mu_DK F hmu'
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  obtain ⟨ha1, hb1, hc1p, hp, hq, hmu0, -, hK, hKB, hH, -⟩ := k0g1f_facts F hx1 hx5 h2
  have hPe : vmA x * p * (1 - a1) = vmB x * b1 * q := by linarith
  have ha11 : a1 < 1 := by
    by_contra h; push Not at h
    simp only [vmA, vmB] at hPe hAp hBp
    nlinarith [mul_nonneg (mul_pos hAp hp).le (sub_nonneg.2 h), mul_pos (mul_pos hBp pb1) hq]
  have ha2lt : a2 < 1 := by
    rcases hlt with h | ⟨h, -⟩
    · exact h
    · linarith
  subst hc1 hg1 ha2 hb2
  have ha2' : mu * p < 1 := ha2lt
  have hx2' := hx2
  have hX' := k0r51_X23 F hX hb1 hx1 hx2
  by_cases hF0 : 0 ≤ (a1 - 1) * (1 + mu * q) + (1 - mu * p) * (b1 + 1)
  · by_cases hm1 : mu = 1
    · right
      refine ⟨hN, Or.inl ?_⟩
      rw [show x 2 - x 6 = (x 2 - x 4) - (x 6 - x 4) by abel, h2, hm1]; simp
    rcases hcw with ⟨hT, -, -, -, -, hW06, hW06b⟩ | ⟨hW, -⟩
    · have hnW : ¬ (vmA x * (mu * p - a1) < 0 ∧ p + q ≤ mu * p + 1) := by
        rintro ⟨h1, h2'⟩
        exact hW06 ⟨by linarith, h2'⟩
      obtain ⟨hd, h35, hzc⟩ := k0c1_certs hAp ha1 hp hq hmu1 ha2' hF0 hX' hnW
      have hmugt : 1 < mu := lt_of_le_of_ne hmu1 (Ne.symm hm1)
      left
      exact k0g1_T2_L16 F hc hRA hdec hkJ hga a1 b1 1 (mu * p) (mu * q) 1 p q hx1 hx2 hx5 hP rfl
        (by linarith only [h35, show (q - 1) * (a1 + 1 - 1) = (q - 1) * a1 by ring]) hzc
        (by have := mul_pos hp (sub_pos.2 hmugt); linarith only [this]) (by linarith only [hq1, ha1])
    · right
      exact ⟨hN, Or.inr ⟨a1, b1, 1, mu * p, mu * q, 1, p, q, hx1, hx2, hx5, Or.inr hW⟩⟩
  · push Not at hF0
    by_cases hCb : vmB x * (mu * q) < vmC x
    · left
      exact k0g1_T2_L63 F hc hRA hdec hkJ hga a1 b1 1 (mu * p) (mu * q) 1 p q hx1 hx2 hx5 hF0 hCb
        (k0c1_iii hp hq hmu1 ha2')
    · right
      exact ⟨hN, Or.inr ⟨a1, b1, 1, mu * p, mu * q, 1, p, q, hx1, hx2, hx5, Or.inl ⟨hF0, not_lt.1 hCb⟩⟩⟩

theorem k0r51_g1core (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1) (hst : 1 < s + t)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) (hDK : k0DK x ≤ 0)
    (hB1 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hcorner : ¬ K0CornerOK x) (hW : vmC x * wKap7 x ≤ vmA x) (hom : 0 < omega3 x)
    (hX : oblX2 x 3 ≤ 1) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ K0G1Nar7 F := by
  rcases k0r50_g1core F hc hRA hdec hs ht ht1 hs1 hst hkJ h4 hDK hB1 hB3 hcorner hW hom with l | l | r | n
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  · exact Or.inr (Or.inr (Or.inl r))
  rcases k0r51_c1 F hc hRA hdec hs ht ht1 hs1 hkJ hDK hB3 hX n with l | n7
  · exact Or.inl l
  · exact Or.inr (Or.inr (Or.inr n7))

def K0AsmRest14 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  t < 1 ∧ s ≤ 1 ∧ oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x ∧ K0G1Nar7 F

def K0RestRA14 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ K0AsmRest14 F s t) ∨
  (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧ K0AsmRest14 (Sym.sym24 F) t s)

theorem k0OpenRAr_reduce14 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hcorner : ¬ K0CornerOK x)
    (p : K0OpenRAr F s t) : Gen.LexAny F ∨ Gen.SplitAny F ∨ Gen.AnyFaceChord F ∨ K0RestRA14 F s t ∨ IsRupert (univ.image x) := by
  obtain ⟨⟨⟨hkJ, -⟩, hDK⟩, hc, hcm⟩ := id p
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  have hom : 0 < omega3 x := h.1.1.1
  rcases k0OpenRAr_reduce7 h hO hdec hs ht hst p with l | l | r
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  rcases r with ⟨h1, h2, r'⟩ | ⟨h1, h2, r'⟩
  · rcases r' with ⟨ht1, hs1, hW, hU⟩ | ⟨ht1, hs1, -⟩
    · rcases k0r51_g1core F h1 h2 hdec hs ht ht1 hs1 hst hkJ h4 hDK b4 b3 hcorner hU hom hW with l | l | r | g
      · exact Or.inl l
      · exact Or.inr (Or.inr (Or.inl l))
      · exact Or.inr (Or.inr (Or.inr (Or.inr r)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h1, h2, ht1, hs1, hW, hU, g⟩))))
    · have h3 := k0Orth3_of_frame h1 h2 hdec
      rcases k0r48_r4core F h1 h2 hdec hs ht1 hs1 hkJ hDK b2 b3
          (fun hh => hcorner (Or.inl ⟨h3, Or.inl hh⟩)) (fun hh => hcorner (Or.inl ⟨h3, Or.inr (Or.inl hh)⟩))
          (fun hh => hcorner (Or.inl ⟨h3, Or.inr (Or.inr hh)⟩))
          hO with l | l
      · exact Or.inl l
      · exact Or.inr (Or.inr (Or.inl l))
  · obtain ⟨hkJ', hdec'⟩ := k0_sym_data hkJ hdec
    have hc' : K0Ch64 (x ∘ Sym.pi24) := by
      obtain ⟨a1, a2⟩ := h1
      simp only [K0Ch64, Function.comp_apply, Sym.pi24_6, Sym.pi24_4, Sym.pi24_5, Sym.pi24_0]
      exact ⟨by simpa using a1, by simpa using a2⟩
    have hRA' : ⟪(x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 4⟫ = 0 := by
      simpa [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4] using h2
    have hDK' : k0DK (x ∘ Sym.pi24) ≤ 0 := by rw [k0DK_comp_pi24 F hkJ]; exact hDK
    have e4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; rfl
    have e5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; rfl
    have e3 : oblX0 (x ∘ Sym.pi24) 3 = oblX0 x 3 := by rw [Sym.oblX0_comp_pi24]; rfl
    have f34 : oblX6 (x ∘ Sym.pi24) 4 = oblX2 x 5 := by rw [Sym.oblX6_comp_pi24]; rfl
    have f35 : oblX6 (x ∘ Sym.pi24) 5 = oblX2 x 4 := by rw [Sym.oblX6_comp_pi24]; rfl
    have g4 : oblX2 (x ∘ Sym.pi24) 4 = oblX6 x 5 := by rw [Sym.oblX2_comp_pi24]; rfl
    have g5 : oblX2 (x ∘ Sym.pi24) 5 = oblX6 x 4 := by rw [Sym.oblX2_comp_pi24]; rfl
    have g3 : oblX2 (x ∘ Sym.pi24) 3 = oblX6 x 3 := by rw [Sym.oblX2_comp_pi24]; rfl
    have hB1' : 0 < oblX0 (x ∘ Sym.pi24) 5 * oblX6 (x ∘ Sym.pi24) 4
        - oblX0 (x ∘ Sym.pi24) 4 * oblX6 (x ∘ Sym.pi24) 5 := by rw [e5, f34, e4, f35]; exact b3
    have hB3' : 0 < oblX0 (x ∘ Sym.pi24) 4 * oblX2 (x ∘ Sym.pi24) 5
        - oblX0 (x ∘ Sym.pi24) 5 * oblX2 (x ∘ Sym.pi24) 4 := by rw [e4, g5, e5, g4]; exact b4
    have hB2' : 0 < oblX0 (x ∘ Sym.pi24) 3 * oblX2 (x ∘ Sym.pi24) 5
        - oblX0 (x ∘ Sym.pi24) 5 * oblX2 (x ∘ Sym.pi24) 3 := by
      rw [e3, g5, e5, g3]; linarith
    have hom' : 0 < omega3 (x ∘ Sym.pi24) := by rw [Sym.omega3_comp_pi24]; exact hom
    have h3' := k0Orth3_of_frame hc' hRA' hdec'
    rcases r' with ⟨ht1, hs1, hW, hU⟩ | ⟨ht1, hs1, -⟩
    · rcases k0r51_g1core (Sym.sym24 F) hc' hRA' hdec' ht hs ht1 hs1 (by linarith) hkJ'
        (by rw [e4]; exact h5) hDK' hB1' hB3' (k0r45_corner_comp hcorner) hU hom' hW with l | l | r | g
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (isRupert_of_comp_pi24 r))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨h1, h2, ht1, hs1, hW, hU, g⟩))))
    · rcases k0r48_r4core (Sym.sym24 F) hc' hRA' hdec' ht ht1 hs1 hkJ' hDK' hB2' hB3'
          (fun hh => hcorner (Or.inr ⟨h3', Or.inl hh⟩)) (fun hh => hcorner (Or.inr ⟨h3', Or.inr (Or.inl hh)⟩))
          (fun hh => hcorner (Or.inr ⟨h3', Or.inr (Or.inr hh)⟩))
          (fun hh => hO ((ob1_comp_pi24 x).1 hh)) with l | l
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))

def Q45ResSTG51 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop := K0RestRA14 F s t ∧ ¬ K0CornerOK x

def Q45ResWG51 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG51 F s t

theorem resW_dispatch_all51 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG51 F := by
  have hF := holeFull_of_hole24 h
  have hL : ¬ Gen.LexAny F := hF.1.2.2.2.1
  have hS : ¬ Gen.SplitAny F := hF.1.2.2.2.2.1
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  have hNW := noWall_of_all28 hR
  rcases resW_dispatch_all30 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  rcases hp with p | p | p | p | p
  · rcases j0a_reduce h hO hd hs ht hst p with l | r
    · exact (hL l).elim
    rcases j0resA_to38 h hO hd r with l | r1
    · exact (hL l).elim
    rcases j0resA_to41 h hO hNW hd hs ht hst p r1 with l | r2
    · exact (hL l).elim
    exact (hL (j0resA_close42 h hO hNW hd hs ht hst p r2)).elim
  · rcases j0b_reduce h hO hd hs ht hst p with l | r
    · exact (hL l).elim
    rcases j0resB_to38 h hO hd hs ht hst p r with l | r1
    · exact (hL l).elim
    rcases j0resB_to41 h hO hNW hd hs ht hst p r1 with l | r2
    · exact (hL l).elim
    exact (hL (j0resB_close43 h hO hNW hd hs ht hst p r2)).elim
  · by_cases hc : K0CornerOK x
    · exact Or.inl (k0cornerOK_rupert hc)
    rcases k0OpenRAr_reduce14 h hO hd hs ht hst hc p with l | l | l | r | r
    · exact (hL l).elim
    · exact (hS l).elim
    · exact (hA l).elim
    · exact Or.inr ⟨s, t, hs, ht, hst, hd, r, hc⟩
    · exact Or.inl r
  · rcases j0c_reduce h hO hd hs ht hst p with l | r
    · exact (hL l).elim
    rcases j0resC_to38 h hO hd r with l | r1
    · exact (hL l).elim
    rcases j0resC_to41 h hO hNW hd hs ht hst p r1 with l | r2
    · exact (hL l).elim
    exact (hL (j0resC_close42 h hO hNW hd hs ht hst p r2)).elim
  · rcases j0d_reduce h hO hd hs ht hst p with l | r
    · exact (hL l).elim
    rcases j0resD_to39 h hO hd hs ht hst p r with l | r1
    · exact (hL l).elim
    rcases j0resD_to41 h hO hNW hd hs ht hst p r1 with l | r2
    · exact (hL l).elim
    exact (hL (j0resD_close43 h hO hNW hd hs ht hst p r2)).elim

def OpenSpecialAll51 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG51 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All51 (h1 : OpenOB1) (h2 : OpenSpecialAll51) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all51 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g




end Minimality.T24.OSpec
