module

public import Minimality.TailK1aLits
public import Minimality.SeamT1Pos

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

namespace Minimality.TailK1aTies

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.TailK2Facts Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst
  Minimality.TailK1Facts Minimality.TailSplit Minimality.T24.TailCerts Minimality.T24.M4
  Minimality.SeamT1Pos Minimality.TailK1aClose Minimality.TailK1aLits
  Minimality.TailFlipFacet Minimality.RowC01234N Minimality.TailK2Wire
  Minimality.T24.TailCerts Minimality.TailK1bCert Minimality.TailK1bClosed Minimality.T24.TailCerts
open Minimality.TailK2Close (Yf Gm Gm_symm Gm_pd Delta_ne60)

theorem det3_viewG {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j k l m n : Fin 7) :
    det3 (x i - x j) (x k - x l) (x m - x n) =
      Delta x * cr34 (Yf x m - Yf x n) (Yf x i - Yf x j) (Yf x k - Yf x l) := by
  rw [Minimality.SeamRoute2.det3_frame (x := x) (Yf x) (frame_decomp209 hE) i j k l m n]
  congr 1

theorem fo_split2 {A B C : ℝ} (hA : 0 ≤ A) (hC : C < 0) (hB : A = 0 → B * C < 0) :
    A * C < 0 ∨ (A = 0 ∧ B * C < 0) := by
  rcases hA.lt_or_eq with h | h
  · exact Or.inl (mul_neg_of_pos_of_neg h hC)
  · exact Or.inr ⟨h.symm, hB h.symm⟩

theorem pp34_fo {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : ZMod 4)
    (hj : ∀ j : ZMod 4, j ≠ b →
      cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a)) (Yf x (cJ34 j) - Yf x (cJ34 b)) *
        cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a))
          (Yf x (cJ34 b) - Yf x (cJ34 a)) < 0 ∨
      (cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a)) (Yf x (cJ34 j) - Yf x (cJ34 b)) = 0 ∧
        cr34 (Yf x 1 - Yf x 4) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a)) (Yf x (cJ34 j) - Yf x (cJ34 b)) *
        cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a))
          (Yf x (cJ34 b) - Yf x (cJ34 a)) < 0)) :
    ParPairFO (fun i => x (cJ34 i)) (x 4 - x 3) (x 1 - x 4) a b := by
  intro j hj'
  have hD := Delta_ne60 hE
  have hsq : 0 < Delta x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))
  have e1 := det3_viewG hE (cJ34 (a + 1)) (cJ34 a) (cJ34 j) (cJ34 b) 4 3
  have e2 := det3_viewG hE (cJ34 (a + 1)) (cJ34 a) (cJ34 b) (cJ34 a) 4 3
  have e3 := det3_viewG hE (cJ34 (a + 1)) (cJ34 a) (cJ34 j) (cJ34 b) 1 4
  show det3 (x (cJ34 (a + 1)) - x (cJ34 a)) (x (cJ34 j) - x (cJ34 b)) (x 4 - x 3) *
      det3 (x (cJ34 (a + 1)) - x (cJ34 a)) (x (cJ34 b) - x (cJ34 a)) (x 4 - x 3) < 0 ∨
    (det3 (x (cJ34 (a + 1)) - x (cJ34 a)) (x (cJ34 j) - x (cJ34 b)) (x 4 - x 3) = 0 ∧
      det3 (x (cJ34 (a + 1)) - x (cJ34 a)) (x (cJ34 j) - x (cJ34 b)) (x 1 - x 4) *
      det3 (x (cJ34 (a + 1)) - x (cJ34 a)) (x (cJ34 b) - x (cJ34 a)) (x 4 - x 3) < 0)
  rw [e1, e2, e3]
  rcases hj j hj' with h | ⟨h0, h2⟩
  · left
    have e : ∀ P Q : ℝ, Delta x * P * (Delta x * Q) = Delta x ^ 2 * (P * Q) := fun P Q => by ring
    rw [e]; exact mul_neg_of_pos_of_neg hsq h
  · right
    refine ⟨by rw [h0]; ring, ?_⟩
    have e : ∀ P Q : ℝ, Delta x * P * (Delta x * Q) = Delta x ^ 2 * (P * Q) := fun P Q => by ring
    rw [e]; exact mul_neg_of_pos_of_neg hsq h2

section fo
variable {x : Fin 7 → ℝ³} {s t : ℝ}

theorem fo_C (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (hb : 0 < Yf x 4 1)
    (hDb : Yf x 4 1 - Yf x 3 1 < 0)
    (hdiff : 0 ≤ (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) - (Yf x 4 1 - Yf x 3 1)) :
    ParPairFO (fun i => x (cJ34 i)) (x 4 - x 3) (x 1 - x 4) 1 0 := by
  refine pp34_fo hE 1 0 ?_
  intro j hj
  rcases zc4 j with rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  · left
    show cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 1 - Yf x 0) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 0 - Yf x 1) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · left
    show cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 6 - Yf x 0) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 0 - Yf x 1) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 4 - Yf x 0) * cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 0 - Yf x 1) < 0 ∨
      (cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 4 - Yf x 0) = 0 ∧ cr34 (Yf x 1 - Yf x 4) (Yf x 6 - Yf x 1) (Yf x 4 - Yf x 0) * cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 0 - Yf x 1) < 0)
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    refine fo_split2 (A := (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) - (Yf x 4 1 - Yf x 3 1))
      (B := Yf x 4 1) (C := Yf x 4 1 - Yf x 3 1) ?_ hDb (fun _ => mul_neg_of_pos_of_neg hb hDb) |>.imp
      (fun h => by nlinarith [h]) (fun h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩)
    exact hdiff

theorem fo_E1 (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (hb : 0 < Yf x 4 1)
    (hDb : Yf x 4 1 * Yf x 3 2 - Yf x 4 2 * Yf x 3 1 < 0)
    (hdiff : 0 ≤ (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) - (Yf x 4 1 - Yf x 3 1)) :
    ParPairFO (fun i => x (cJ34 i)) (x 4 - x 3) (x 1 - x 4) 3 1 := by
  refine pp34_fo hE 3 1 ?_
  intro j hj
  rcases zc4 j with rfl | rfl | rfl | rfl
  · left
    show cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 0 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 4) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · exact absurd rfl hj
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 6 - Yf x 1) * cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 4) < 0 ∨
      (cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 6 - Yf x 1) = 0 ∧ cr34 (Yf x 1 - Yf x 4) (Yf x 0 - Yf x 4) (Yf x 6 - Yf x 1) * cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 4) < 0)
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    refine fo_split2 (A := (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) - (Yf x 4 1 - Yf x 3 1))
      (B := Yf x 4 1) (C := Yf x 4 1 * Yf x 3 2 - Yf x 4 2 * Yf x 3 1) ?_ hDb
      (fun _ => mul_neg_of_pos_of_neg hb hDb) |>.imp
      (fun h => by nlinarith [h]) (fun h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩)
    exact hdiff
  · left
    show cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 4 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 4) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]

theorem fo_XA (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (hb : 0 < Yf x 4 1)
    (hDb : Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 < 0)
    (hdiff : 0 ≤ (Yf x 4 2 - 1) * (Yf x 4 1 - Yf x 3 1) - Yf x 4 1 * (Yf x 4 2 - Yf x 3 2)) :
    ParPairFO (fun i => x (cJ34 i)) (x 4 - x 3) (x 1 - x 4) 2 1 := by
  refine pp34_fo hE 2 1 ?_
  intro j hj
  rcases zc4 j with rfl | rfl | rfl | rfl
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 0 - Yf x 1) * cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 1 - Yf x 6) < 0 ∨
      (cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 0 - Yf x 1) = 0 ∧ cr34 (Yf x 1 - Yf x 4) (Yf x 4 - Yf x 6) (Yf x 0 - Yf x 1) * cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 1 - Yf x 6) < 0)
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    refine fo_split2 (A := (Yf x 4 2 - 1) * (Yf x 4 1 - Yf x 3 1) - Yf x 4 1 * (Yf x 4 2 - Yf x 3 2))
      (B := Yf x 4 1) (C := Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) ?_ hDb
      (fun _ => mul_neg_of_pos_of_neg hb hDb) |>.imp
      (fun h => by nlinarith [h]) (fun h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩)
    exact hdiff
  · exact absurd rfl hj
  · left
    show cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 6 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 1 - Yf x 6) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · left
    show cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 4 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 1 - Yf x 6) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]

end fo

theorem closer34' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (T : Set (EdgeInst 9 7 s0x_S24)) (hT : T.Finite) (hTm : ∀ I ∈ T, ∃ a b, I = mkJ a b)
    (N0 : ⟪F.N 0, x 4 - x 3⟫ < 0) (N1 : 0 < ⟪F.N 1, x 4 - x 3⟫)
    (N2 : ⟪F.N 2, x 4 - x 3⟫ < 0) (N5 : ⟪F.N 5, x 4 - x 3⟫ < 0)
    (hpp : ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) (x 4 - x 3) (x 1 - x 4) I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, x 4 - x 3⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    IsRupert (Finset.univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have N4 : 0 < ⟪F.N 4, x 4 - x 3⟫ := face_up_of_mem F (by decide) (by decide)
  have N6 : ⟪F.N 6, x 4 - x 3⟫ < 0 := face_down_of_mem F (by decide) (by decide)
  have N7 : ⟪F.N 7, x 4 - x 3⟫ < 0 := face_down_of_mem F (by decide) (by decide)
  refine isRupert_edgeOn_closedTie' F hx (u := x 4 - x 3)
    ∅ {3, 8} ?_ ?_ (x 1 - x 4) ?_ T hT ?_ ?_ ?_ hpp hcov
  · intro t ht; simp at ht
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      (rw [F.inner_sub, F.zero _ 4 (by decide), F.zero _ 3 (by decide)]; ring)
  · refine ⟨by simp, ?_⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact face_down_of_mem F (by decide) (by decide)
  · intro I hI
    obtain ⟨a, b, rfl⟩ := hTm I hI
    exact cyc34
  · intro I hI t ht
    obtain ⟨a, b, rfl⟩ := hTm I hI
    have ht' : t ∈ ({1, 4} : Finset (Fin 9)) := ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    right
    rcases ht' with rfl | rfl
    · exact N1
    · exact N4
  · intro I hI t ht
    obtain ⟨a, b, rfl⟩ := hTm I hI
    have ht' : t ∈ ({0, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)) := ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr N0
    · exact Or.inr N2
    · exact Or.inl (by simp)
    · exact Or.inr N5
    · exact Or.inr N6
    · exact Or.inr N7
    · exact Or.inl (by simp)

theorem isRupert_tailK1a_facts' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : s < 1) (hbq : Yf x 4 1 < Yf x 3 1) (hpa : Yf x 3 0 < Yf x 4 0)
    (hrc : Yf x 3 2 < Yf x 4 2)
    (z04 : 0 < ⟪x 4 - x 0, x 4 - x 3⟫) (z16 : 0 < ⟪x 6 - x 1, x 4 - x 3⟫)
    (z06 : 0 < ⟪x 6 - x 0, x 4 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have N0 := fs0 F hrc
  have N1 := fs1 F hbq
  have N2 := fs2 F H hs1
  have N5 := fs5 F hpa
  have hp := H.p30; have hq := H.p31; have hr := H.p32
  have ha := H.p40; have hb := H.p41; have hc := H.p42
  have hD0 : Yf x 4 1 - Yf x 3 1 < 0 := by linarith
  have hD4 : Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 < 0 := by
    nlinarith [mul_pos ha (sub_pos.2 hbq), mul_pos hb (sub_pos.2 hpa)]
  have hD1 : Yf x 4 1 * Yf x 3 2 - Yf x 4 2 * Yf x 3 1 < 0 := by
    nlinarith [mul_pos (sub_pos.2 hbq) hr, mul_pos hq (sub_pos.2 hrc)]
  rcases le_or_gt (Yf x 4 1 * (1 - Yf x 3 0) - Yf x 3 1 * (1 - Yf x 4 0)) 0 with hYn | hYp <;>
    rcases lt_or_ge ((Yf x 4 2 - 1) * (Yf x 4 1 - Yf x 3 1) - Yf x 4 1 * (Yf x 4 2 - Yf x 3 2)) 0
      with hXn | hXp
  · refine closer34' F {mkJ 0 3, mkJ 1 0, mkJ 3 1} (((Set.finite_singleton _).insert _).insert _)
      ?_ N0 N1 N2 N5 ?_ ?_
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl
      · exact parPairFO_of_parPairAt (pp_XB H hE hD1 (by linarith)) _
      · exact fo_C H hE hb hD0 (by linarith)
      · exact fo_E1 H hE hb hD1 (by linarith)
    · exact fun w hw hne => by
        have := cover34_YnXB (x := x) (x 4 - x 3) z04 z16 z06 w hw hne
        simpa using this
  · refine closer34' F {mkJ 2 1, mkJ 1 0, mkJ 3 1} (((Set.finite_singleton _).insert _).insert _)
      ?_ N0 N1 N2 N5 ?_ ?_
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl
      · exact fo_XA H hE hb hD4 (by linarith)
      · exact fo_C H hE hb hD0 (by linarith)
      · exact fo_E1 H hE hb hD1 (by linarith)
    · exact fun w hw hne => by
        have := cover34_YnXA (x := x) (x 4 - x 3) z04 z16 z06 w hw hne
        simpa using this
  · refine closer34' F {mkJ 0 3, mkJ 1 3, mkJ 3 2} (((Set.finite_singleton _).insert _).insert _)
      ?_ N0 N1 N2 N5 ?_ ?_
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl
      · exact parPairFO_of_parPairAt (pp_XB H hE hD1 (by linarith)) _
      · exact parPairFO_of_parPairAt (pp_D1 H hE hD4 (by linarith)) _
      · exact parPairFO_of_parPairAt (pp_D2 H hE (by linarith) (by linarith)) _
    · exact fun w hw hne => by
        have := cover34_YpXB (x := x) (x 4 - x 3) z04 z16 z06 w hw hne
        simpa using this
  · refine closer34' F {mkJ 2 1, mkJ 1 3, mkJ 3 2} (((Set.finite_singleton _).insert _).insert _)
      ?_ N0 N1 N2 N5 ?_ ?_
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl
      · exact fo_XA H hE hb hD4 (by linarith)
      · exact parPairFO_of_parPairAt (pp_D1 H hE hD4 (by linarith)) _
      · exact parPairFO_of_parPairAt (pp_D2 H hE (by linarith) (by linarith)) _
    · exact fun w hw hne => by
        have := cover34_YpXA (x := x) (x 4 - x 3) z04 z16 z06 w hw hne
        simpa using this

/-- K1a literals without the tie exclusions. -/
structure K1aLits' (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop where
  hs1 : s < 1
  hpa : Y 3 0 < Y 4 0
  hrc : Y 3 2 < Y 4 2
  hD0 : D0f (Y 3) (Y 4) (Y 5) s t < 0
  hA1 : 0 < A1f (Y 3) (Y 4) (Y 5)
  hkW : 0 < kWf (Y 3) (Y 4)
  hLE : 0 < LEf (Y 3) (Y 4) (Y 5) s t
  hLamD : 0 ≤ Y 3 1 * a2f (Y 4) (Y 5) + (1 - Y 3 1) * a6f (Y 4) (Y 5)
  hr1 : Y 3 2 < 1
  hLam2 : 0 < Minimality.RowC01234N.Lam2_244 Y
  h2 : 0 < (Y 4 2 - 1) * Y 3 0 + Minimality.TailFlipFacet.dD Y 4
  h3 : 0 < (Y 4 2 - 1) * Minimality.TailFlipFacet.dD Y 5 +
    Minimality.TailFlipFacet.dD Y 4 * (1 - Y 5 2)
  h4 : 0 < Y 4 2 * (Minimality.TailFlipFacet.dD Y 0 - Minimality.TailFlipFacet.dD Y 5) -
    Y 5 2 * (Minimality.TailFlipFacet.dD Y 0 - Minimality.TailFlipFacet.dD Y 4)
  hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
    t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))

theorem K1aLits'_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F)
    (hA : Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 < 0) (hpa : Yf x 3 0 < Yf x 4 0)
    (hD0 : D0f (Yf x 3) (Yf x 4) (Yf x 5) s t < 0)
    (hLamD : 0 ≤ Yf x 3 1 * a2f (Yf x 4) (Yf x 5) + (1 - Yf x 3 1) * a6f (Yf x 4) (Yf x 5)) :
    K1aLits' (Yf x) s t := by
  have H : Facts (Yf x) s t := C.facts
  have hP := ptOf_eq H
  obtain ⟨e0', e4', e5'⟩ := dD_eqs H
  obtain ⟨a1', a2', a6'⟩ := aD_eqs H
  have hrc := K1a_rc H hA hpa
  have hs1 := K1a_s1 H hrc
  have hr1 : Yf x 3 2 < 1 := r_lt_one_of_classC hcl
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have hsg : 0 < (ptOf x).sg4 := by
    have := facts_b2x H
    have e : b2f (Yf x 4) = -(ptOf x).sg4 := by
      simp only [b2f, dt, e0, e2, e6, ptOf, Pt.sg4, Pt.W, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      simp; ring
    linarith
  have hd4 : 0 < d4P (ptOf x) := by rw [← e4']; exact H.d4
  have hd5 : 0 < d5P (ptOf x) := by rw [← e5']; exact H.d5
  have ha2 : 0 < a2P (ptOf x) := by rw [← a2']; exact H.a2
  have hLamD' : 0 ≤ LamDP (ptOf x) := by
    have e : Yf x 3 1 * a2f (Yf x 4) (Yf x 5) + (1 - Yf x 3 1) * a6f (Yf x 4) (Yf x 5)
        = LamDP (ptOf x) := by
      rw [a2f_eq', a6f_eq']; rfl
    rw [← e]; exact hLamD
  have hg : gd (ptOf x) < 0 := gd_eq C
  have F' : K1aFree s t (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) :=
    ⟨H.hs, H.ht, by rw [← hP]; exact H.p30, by rw [← hP]; exact H.p41,
      by rw [← hP]; exact H.p42, by rw [← hP]; exact H.p52, by rw [← hP]; exact H.p32,
      by rw [← hP]; exact C.hq1, by rw [← hP]; exact hr1, by rw [← hP]; exact hsg,
      by rw [← hP]; exact hd4, by rw [← hP]; exact hd5, by rw [← hP]; exact hg,
      by rw [← hP]; exact ha2, by rw [← hP]; exact hLamD'⟩
  have kmv2 := ka_mv2 F'
  have kh2 := ka_h2 F'
  have kh3 := ka_h3 F'
  have kh4 := ka_h4 F'
  have kqb := ka_qb F'
  rw [← hP] at kmv2 kh2 kh3 kh4
  have hbq : Yf x 4 1 < Yf x 3 1 := (tailK1_lam_pos H hLamD).1
  have hlam : 0 < lamf (Yf x 3) (Yf x 4) := (tailK1_lam_pos H hLamD).2
  have hx := facts_hxx H
  have hgP : gP (Yf x 3) (Yf x 4) < 0 := hg
  have hsgP : 0 < sgP (Yf x 4) := hsg
  -- A1 = V > 0
  have hA1 : 0 < A1f (Yf x 3) (Yf x 4) (Yf x 5) := by
    have h := id_A1 hx
    have ha2' : 0 < a2f (Yf x 4) (Yf x 5) := by rw [a2f_eq']; exact ha2
    have : 0 < t * A1f (Yf x 3) (Yf x 4) (Yf x 5) := by
      rw [h]
      nlinarith [mul_pos (mul_pos H.ht ha2') (sub_pos.2 hr1), mul_pos H.p32 hsgP,
        mul_pos H.p32 (neg_pos.2 hgP)]
    exact pos_of_mul_pos_right this H.ht.le
  have hkW : 0 < kWf (Yf x 3) (Yf x 4) := by
    rw [id_kW hx]; nlinarith [mul_pos H.p32 hsgP]
  have hPq : 0 < Pqf (Yf x 3) (Yf x 4) := by
    unfold Pqf; nlinarith [mul_pos H.p40 (sub_pos.2 hbq), mul_pos H.p41 (sub_pos.2 hpa)]
  have hH : 0 < HP (Yf x 3) (Yf x 4) := by
    rw [id_H]
    have h1 : 0 < (Yf x 3 1 - Yf x 4 1) * Yf x 3 0 * sgP (Yf x 4) :=
      mul_pos (mul_pos (sub_pos.2 hbq) H.p30) hsgP
    have h2 : 0 < Yf x 4 1 * (Yf x 4 0 - Yf x 3 0) * (Yf x 3 0 + Wf (Yf x 3)) :=
      mul_pos (mul_pos H.p41 (sub_pos.2 hpa)) (by unfold Wf; linarith [H.p30])
    linarith
  have hLE : 0 < LEf (Yf x 3) (Yf x 4) (Yf x 5) s t := by
    rcases le_total (a1f (Yf x 4) (Yf x 5)) (a6f (Yf x 4) (Yf x 5)) with h | h
    · unfold LEf
      have h1 : 0 ≤ (a6f (Yf x 4) (Yf x 5) - a1f (Yf x 4) (Yf x 5)) * (-D0f (Yf x 3) (Yf x 4) (Yf x 5) s t) :=
        mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 hD0.le)
      have h2 : 0 < lamf (Yf x 3) (Yf x 4) * Pqf (Yf x 3) (Yf x 4) * A1f (Yf x 3) (Yf x 4) (Yf x 5) :=
        mul_pos (mul_pos hlam hPq) hA1
      linarith
    · rcases h.lt_or_eq with h | h
      · rw [id_LE hx]
        have h1 := mul_pos hA1 hH
        have h2 : 0 < (a1f (Yf x 4) (Yf x 5) - a6f (Yf x 4) (Yf x 5)) * (1 - s)
            * lamf (Yf x 3) (Yf x 4) * kWf (Yf x 3) (Yf x 4) :=
          mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hlam) hkW
        linarith
      · rw [id_LE hx, h]
        simp only [sub_self, zero_mul, add_zero]
        exact mul_pos hA1 hH
  refine ⟨hs1, hpa, hrc, hD0, hA1, hkW, hLE, hLamD, hr1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Lam2_eq H]; exact kmv2
  · rw [e4']; exact kh2
  · rw [e5', e4']; exact kh3
  · rw [e0', e5', e4']; exact kh4
  · rw [hQq_id (s := s) (t := t)]; exact kqb.2

theorem isRupert_tailK1a_core' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (L : K1aLits' (Yf x) s t)
    (hid : Z16Id (Gm x) (Yf x 3) (Yf x 4) (Yf x 5) s t) : IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  obtain ⟨hbq, hlam⟩ := tailK1_lam_pos H L.hLamD
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := C.hg
  have hGs := Gm_symm x
  have hpd : 0 < ((Gm x) *ᵥ (Yf x 4 - Yf x 0)) ⬝ᵥ (Yf x 4 - Yf x 0) :=
    Gm_pd hE _ fun h => by
      have := congrFun h 1
      simp [H.hY0] at this
      linarith [H.p41]
  have hpd' : 0 < ((Gm x) *ᵥ (Yf x 4 - Yf x 3)) ⬝ᵥ (Yf x 4 - Yf x 3) :=
    Gm_pd hE _ fun h => by
      have := congrFun h 0
      simp at this
      linarith [L.hpa]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have r3a := Minimality.TailRowsC.row3a_of_not_rupert H L.hLam2 hW L.hr1 L.hkW L.h2 L.h3 L.h4
    E hEp hnotE
  have r3q := Minimality.TailLamPos.r3_of_not_rupert_of_Q H hW hgdet L.hQ E hEp hnotE
  have e1 := Minimality.TailRowsE.e1_of_not_rupert H L.hpa hbq L.hrc E hEp hnotE
  rw [hG, ← Gm_eqS] at r3a r3q e1
  have z04 := z34_Y H (Gm x) hGs L.hs1 hlam L.hA1 L.hkW L.hD0 r3a r3q e1 hpd
  have z16 := z16_Y H (Gm x) hGs hid L.hs1 hlam L.hA1 L.hkW L.hLE hbq L.hpa L.hD0 r3a r3q e1 hpd hpd'
  have z64 := z64_Y (Gm x) hGs e1
  have i04 : 0 < ⟪x 4 - x 0, x 4 - x 3⟫ := by rw [inner_G hE]; exact z04
  have i16 : 0 < ⟪x 6 - x 1, x 4 - x 3⟫ := by rw [inner_G hE]; exact z16
  have i64 : 0 ≤ ⟪x 6 - x 4, x 4 - x 3⟫ := by rw [inner_G hE]; exact z64
  have i06 : 0 < ⟪x 6 - x 0, x 4 - x 3⟫ := by
    have : x 6 - x 0 = (x 6 - x 4) + (x 4 - x 0) := by abel
    rw [this, inner_add_left]; linarith
  exact hnot (isRupert_tailK1a_facts' F C.hs C.ht C.hx3 L.hs1 hbq L.hpa L.hrc i04 i16 i06)

/-! ### Satisfiability at an exact K1a shape (`s = 3/10`, `t = 19/20`) -/

theorem isRupert_tailK1a_noTie {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F)
    (hA : Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 < 0) (hpa : Yf x 3 0 < Yf x 4 0)
    (hD0 : D0f (Yf x 3) (Yf x 4) (Yf x 5) s t < 0)
    (hLamD : 0 ≤ Yf x 3 1 * a2f (Yf x 4) (Yf x 5) + (1 - Yf x 3 1) * a6f (Yf x 4) (Yf x 5))
    (hid : Z16Id (Gm x) (Yf x 3) (Yf x 4) (Yf x 5) s t) : IsRupert (Finset.univ.image x) :=
  isRupert_tailK1a_core' C (K1aLits'_of C hcl hA hpa hD0 hLamD) hid

end Minimality.TailK1aTies
