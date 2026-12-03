module

public import Minimality.Type24OffOB1Res38
public import Minimality.Type24OffOB1SpineA5u
public import Minimality.Type24OffOB1IJ64G

/-!
# Type24OffOB1Res39

All39 split: open24Rupert_of_split_All39 (h1 : OpenOB1) (h2 : OpenSpecialAll39).  J0 II2 mirror (chord 52, ResJ0dF) closed: j0close_II2w needs only kOm < 0, 1 < s, not J0TiltOK, not J0DSOK from the piece; the mirror facts via tilt_mirror' and the new dsok_mirror (depthSepAt_rev4, j0DSEv_mirror, j0FarOff_mirror).  J0ResD39 = J64RA64w /\ J0AsmRestIV.  J0 regime II2 now closed on both chords.  TODO refactor: replace j0close_tbe / j0close_ga / j0close_II2 by the _w forms; move dsok_mirror next to tilt_mirror'.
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

/-! ### j0close_II2 with only the piece facts it uses

`j0close_II2` reads from `p : ResJ0bF F s` only `kOm x < 0`, `1 < s` (from `ResJ0b`), `¬ J0TiltOK F (x3-x4) (x4-x0)`
(`j0close_tbe`, rim `rimP3`) and `¬ J0DSOK F (x3-x4) (x4-x0)` (`j0close_ga`).  None of the `J0LeftT` / S4-locus /
`LociJ0` parts nor `¬ JFaceOK` is used. -/

set_option maxHeartbeats 2000000 in
/-- Piece fact 1. -/
theorem j0close_tbe_w (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (ht1 : 1 < t) (htb : 1 ≤ t * vmBe x) (hT : ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0)) :
    1 < t * vmBe x := by
  by_contra hn
  have heq : t * vmBe x = 1 := le_antisymm (not_lt.1 hn) htb
  apply hT
  right
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hbe : vmBe x = 1 / t := by field_simp; linarith
  have hm : 0 < s + t - 1 := by linarith
  have hf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h5 := jc_x5 ht0 hd
  have h2 := jc_x2 F hRA hd
  have h6 : x 6 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    module
  have h4 : x 4 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    module
  have h3 : x 3 - x 4 = (0 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    module
  have h5' : x 5 - x 4 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) +
      (0 : ℝ) • (x 6 - x 4) := by rw [h5]; module
  have hbpos : 0 < 1 / t := by positivity
  have hb1 : 1 / t < 1 := by rw [div_lt_one ht0]; exact ht1
  have hal : (s + t - 1) / t * vmBe x - 1 / t * vmAl x < 0 := by
    have : (s + t - 1) / t * vmBe x - 1 / t * vmAl x = ((s + t - 1) * vmBe x - vmAl x) / t := by
      ring
    rw [this]; exact div_neg_of_neg_of_pos (by linarith) ht0
  have hA' : 0 < vmAl x - (s + t - 1) / t := by
    rw [hbe] at hD; have : (s + t - 1) * (1 / t) = (s + t - 1) / t := by ring
    linarith
  refine jc_rank5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact jc_lt F hRA hd 4 6 0 0 0 0 0 1 h4 h6 (jc_lp3 (by ring) (by ring) (by nlinarith))
  · exact jc_lt F hRA hd 4 2 0 0 0 (vmAl x) (vmBe x) (vmGa x) h4 h2 (jc_lp1 (by
      rw [hbe]; nlinarith [mul_pos hbpos hB]))
  · exact jc_lt F hRA hd 4 5 0 0 0 ((s + t - 1) / t) (1 / t) 0 h4 h5' (jc_lp1 (by
      nlinarith [mul_pos hbpos hB]))
  · exact jc_lt F hRA hd 4 3 0 0 0 0 1 0 h4 h3 (jc_lp1 (by nlinarith))
  · exact jc_lt F hRA hd 6 2 0 0 1 (vmAl x) (vmBe x) (vmGa x) h6 h2 (jc_lp1 (by
      rw [hbe]; nlinarith [mul_pos hbpos hB]))
  · exact jc_lt F hRA hd 6 5 0 0 1 ((s + t - 1) / t) (1 / t) 0 h6 h5' (jc_lp1 (by
      nlinarith [mul_pos hbpos hB]))
  · exact jc_lt F hRA hd 6 3 0 0 1 0 1 0 h6 h3 (jc_lp1 (by nlinarith))
  · exact jc_lt F hRA hd 2 5 (vmAl x) (vmBe x) (vmGa x) ((s + t - 1) / t) (1 / t) 0 h2 h5'
      (jc_lp2 (by rw [hbe]; ring) (by nlinarith [mul_pos hA hA']))
  · exact jc_lt F hRA hd 2 3 (vmAl x) (vmBe x) (vmGa x) 0 1 0 h2 h3
      (jc_lp1 (by rw [hbe]; nlinarith [mul_pos (sub_pos.2 hb1) hB]))
  · exact jc_lt F hRA hd 5 3 ((s + t - 1) / t) (1 / t) 0 0 1 0 h5' h3
      (jc_lp1 (by nlinarith [mul_pos (sub_pos.2 hb1) hB]))

set_option maxHeartbeats 2000000 in
/-- Piece fact 2. -/
theorem j0close_ga_w (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (ht1 : 1 < t) (htb : 1 < t * vmBe x) (hDS : ¬ J0DSOK F (x 3 - x 4) (x 4 - x 0)) :
    vmGa x ≤ 1 := by
  by_contra hn
  have hga : 1 < vmGa x := not_le.1 hn
  apply hDS
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h5 := jc_x5 ht0 hd
  have h2 := jc_x2 F hRA hd
  have hbe : 1 / t < vmBe x := by rw [div_lt_iff₀ ht0]; linarith
  have hbpos : 0 < 1 / t := by positivity
  have hal : 0 < vmAl x := by nlinarith [mul_pos hm (hbpos.trans hbe)]
  refine ⟨⟨3, 2, ?_⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
  · have hD' : x 4 - x 0 = -(x 0 - x 4) := (neg_sub _ _).symm
    have key := jc_ds_core (fun i => x (quad 6 4 5 2 i)) (x 4) (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)
      (vmAl x) (vmBe x) (vmGa x) ((s + t - 1) / t) (1 / t) hab hac hbc
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (by show x 6 = _; module) (by show x 4 = _; module)
      (by show x 5 = _; rw [sub_eq_iff_eq_add'.1 h5]; module)
      (by show x 2 = _; rw [sub_eq_iff_eq_add'.1 h2]; module)
      hga (by positivity) hbpos hal hbe
    rw [hD']
    exact key
  · rw [jc_f2 F hRA hd]; nlinarith
  · refine jc_chi (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) (F.N 3) (x 5 - x 4) (x 2 - x 4) hab hac hbc
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
      (F.f 3 (x 6) / vmC x) (vmAl x) (vmBe x) (vmGa x) ((s + t - 1) / t) (1 / t)
      (jc_N3 F hRA hd) h5 h2 (div_ne_zero hf6.ne hC.ne') ?_
    have : (s + t - 1) / t * vmBe x - 1 / t * vmAl x = ((s + t - 1) * vmBe x - vmAl x) / t := by
      ring
    rw [this]; exact div_ne_zero (by linarith) ht0.ne'


/-- **J0 regime II2 chord 64, general form**: `j0close_II2` with the piece `ResJ0bF F s` replaced by the four facts used. -/
theorem j0close_II2w (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hc5 : 0 < oblX6 x 5)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hC : ¬ Z0.FacetCellF F) (hK : kOm x < 0) (hs1 : 1 < s)
    (hT : ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0)) (hDS : ¬ J0DSOK F (x 3 - x 4) (x 4 - x 0))
    (hR : J0AsmRestII2 x s t) : Gen.LexAny F := by
  have hD := j0w_delta_pos F hRA hd ht0 hK
  have hcor := j0asm_cor hd hs1 ht0 h4 h5 (lac_c4pos F) hc5 hB1
  obtain ⟨ht1, htb0, -, hbg, -⟩ := hR.1
  have htb := j0close_tbe_w F hRA hd hs ht0 hD ht1 htb0 hT
  have hga := j0close_ga_w F hRA hd hs ht0 hst hD ht1 htb hDS
  by_cases hG : J64GL F
  · rcases j0close_gl F hRA hd hs ht0 hst h4 h5 hcor hD hs1 ht1 htb hga hbg hG with hV | hD1 | hS3
    · exact j0close_S1bv F hRA hd h5 hD hs1 ht1 htb hga hbg hV
    · exact j0close_D1 F hRA hd hs ht0 hst h4 h5 hcor hD ht1.le htb hD1
    · exact j0close_S3 F hRA hd ht0 hD htb hS3
  · exact j0close_R43 F hG hC

/-! ### The `pi24` mirror of `J0DSOK` -/

/-- Reversing a 4-cycle keeps a depth-separated pair: edge `a` of the reversed cycle is edge `2 - a`, vertex `c` is `3 - c`. -/
theorem depthSepAt_rev4 {z : ZMod 4 → ℝ³} {u : ℝ³} {a c : ZMod 4}
    (h : DepthSepAt (fun i => z (3 - i)) u a c) : DepthSepAt z u (2 - a) (3 - c) := by
  obtain ⟨h1, h2⟩ := h
  have hm : ((2 - a) - (3 - c)).val = 3 - (a - c).val := by
    have h4 : (4 : ZMod 4) = 0 := by decide
    have e : (2 - a) - (3 - c) = 3 - (a - c) := by linear_combination (-1 : ZMod 4) * h4
    rw [e]; generalize a - c = y; revert y; decide
  have hm4 : (a - c).val < 4 := ZMod.val_lt _
  have hidx : ∀ s : ℕ, s ≤ 4 → (3 : ZMod 4) - (c + ((4 - s : ℕ) : ZMod 4)) = 3 - c + (s : ZMod 4) := by
    intro s hs
    rw [Nat.cast_sub hs]
    have : ((4 : ℕ) : ZMod 4) = 0 := by decide
    rw [this]; ring
  have e3 : (2 : ZMod 4) - a + 1 = 3 - a := by ring
  have e1 : (3 : ZMod 4) - (a + 1) = 2 - a := by ring
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj' : 3 - j ≠ c := fun e => hj (by rw [← e]; ring)
    have k := h1 (3 - j) hj'
    simp only [e1, sub_sub_cancel] at k
    rw [e3]
    have key : ∀ P Q R W : ℝ³, det3 (P - Q) W u * det3 (P - Q) (R - Q) u =
        det3 (Q - P) W u * det3 (Q - P) (R - P) u := by
      intro P Q R W
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [← key]; exact k
  · rw [hm]
    rcases h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · right
      refine ⟨fun s hs hsm => ?_, fun s hs1 hs4 => ?_⟩
      · have k := hB (4 - s) (by omega) (by omega)
        simp only [hidx s (by omega)] at k
        exact k
      · have k := hA (4 - s) (by omega) (by omega)
        simp only [hidx s (by omega)] at k
        exact k
    · left
      refine ⟨fun s hs hsm => ?_, fun s hs1 hs4 => ?_⟩
      · have k := hB (4 - s) (by omega) (by omega)
        simp only [hidx s (by omega)] at k
        exact k
      · have k := hA (4 - s) (by omega) (by omega)
        simp only [hidx s (by omega)] at k
        exact k

theorem j0DSEv_mirror (x : Fin 7 → ℝ³) (B D : ℝ³) (h : J0DSEv (x ∘ pi24) B D) : J0DSEv x B D := by
  obtain ⟨a, c, h⟩ := h
  have hq : ∀ i : ZMod 4, pi24 (quad (6 : Fin 7) 4 5 2 i) = quad (6 : Fin 7) 4 5 2 (3 - i) := by decide
  refine ⟨2 - a, 3 - c, h.mono fun ε hε => ?_⟩
  have e : (fun i => (x ∘ pi24) (quad (6 : Fin 7) 4 5 2 i)) =
      fun i => (fun j => x (quad (6 : Fin 7) 4 5 2 j)) (3 - i) := by
    funext i; simp only [Function.comp_apply, hq]
  rw [e] at hε
  exact depthSepAt_rev4 hε

theorem j0FarOff_mirror (F : S0xFac 9 s0x_S24 x) (h : J0FarOff (sym24 F)) : J0FarOff F := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; by_contra hn; exact pairOff_mirror F hn h
  · right; right
    refine ⟨h1, ?_⟩
    have h2' : ⟪F.N 3, cross (x 4 - x 5) (x 6 - x 5)⟫ ≠ 0 := h2
    rwa [cross_tri, inner_neg_right, neg_ne_zero] at h2'
  · right; left
    refine ⟨h1, ?_⟩
    have h2' : ⟪F.N 3, cross (x 4 - x 5) (x 2 - x 5)⟫ ≠ 0 := h2
    rwa [cross_tri, inner_neg_right, neg_ne_zero] at h2'

/-- `¬ J0DSOK` passes to the `pi24` mirror (any test vectors). -/
theorem dsok_mirror (F : S0xFac 9 s0x_S24 x) (B D : ℝ³) (h : ¬ J0DSOK F B D) : ¬ J0DSOK (sym24 F) B D :=
  fun hc => h ⟨j0DSEv_mirror x B D hc.1, j0FarOff_mirror F hc.2⟩

/-! ### The mirror II2 disjunct of `J0ResD` -/

/-- **J0 regime II2 on chord 52 (the `ResJ0dF` mirror), closed** by `j0close_II2w` at `sym24 F`. -/
theorem j0close_II2_mirror {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0dF F t) (hRA : J64RA52 x) (r : J0AsmRestII2 (x ∘ Sym.pi24) t s) : Gen.LexAny F := by
  obtain ⟨h4, h5, -, -, b2⟩ := j0w_facts h hO
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F hRA hd h4 h5 b2
  have hK' : kOm (x ∘ Sym.pi24) < 0 := by rw [sp2_kOm_pi24]; linarith [p.1.1.1.1.1]
  have hT' : ¬ J0TiltOK (sym24 F) ((x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 4) ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) :=
    tilt_mirror' F _ _ p.1.1.2
  have hDS' : ¬ J0DSOK (sym24 F) ((x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 4) ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) :=
    dsok_mirror F _ _ p.1.2
  have hC' : ¬ Z0.FacetCellF (sym24 F) := fun hc => (holeFull_of_hole24 h).1.2.1 (j64g_fc_sym F hc)
  exact Sym.lexAny_sym F (j0close_II2w (sym24 F) m1 m2 ht hs (by linarith) m3 m4 m5 m6 hC' hK'
    p.1.1.1.1.2.1 hT' hDS' r)

/-! ### All39 -/

/-- `J0ResD` without the mirror II2 disjunct. -/
def J0ResD39 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  J64RA64w x ∧ J0AsmRestIV F s t

theorem j0resD_to39 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0dF F t) (r : J0ResD F s t) : Gen.LexAny F ∨ J0ResD39 F s t := by
  rcases r with ⟨hRA, r⟩ | ⟨hRA, r⟩
  · exact Or.inr ⟨hRA, r⟩
  · exact Or.inl (j0close_II2_mirror h hO hd hs ht hst p hRA r)

def Q45ResSTG39 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (ResJ0aF F s ∧ J0ResA38 F s t) ∨ (ResJ0bF F s ∧ J0ResB38 F s t) ∨ K0RestRA6 F s t ∨
    (ResJ0cF F t ∧ J0ResC38 F s t) ∨ (ResJ0dF F t ∧ J0ResD39 F s t)

def Q45ResWG39 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG39 F s t

theorem q45ResSTG39_of_38 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (q : Q45ResSTG38 F s t) : Q45ResSTG39 F s t := by
  have hL : ¬ Gen.LexAny F := (holeFull_of_hole24 h).1.2.2.2.1
  rcases q with q | q | q | q | ⟨p, r⟩
  · exact Or.inl q
  · exact Or.inr (Or.inl q)
  · exact Or.inr (Or.inr (Or.inl q))
  · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
  · rcases j0resD_to39 h hO hd hs ht hst p r with l | r'
    exacts [(hL l).elim, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, r'⟩)))]

theorem resW_dispatch_all39 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG39 F := by
  rcases resW_dispatch_all38 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · exact Or.inr ⟨s, t, hs, ht, hst, hd, q45ResSTG39_of_38 h hO hs ht hst hd hp⟩

/-- **Open statement All39:** `OpenSpecialAll38` with the `ResJ0dF` mirror II2 disjunct of `J0ResD` closed
(`j0close_II2_mirror`). -/
def OpenSpecialAll39 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG39 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All39 (h1 : OpenOB1) (h2 : OpenSpecialAll39) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all39 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
