module

public import Minimality.SeamCovers
public import Minimality.MidG0SeamS
public import Minimality.EdgeViewLink

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge

namespace Minimality.EdgeTieBridge.SeamInst

/-! ### Facing lemmas -/

/-- Forced facing: `J ∈ t`, `p ∉ t` gives `t` strictly up at `x J - x p`. -/
theorem face_up_of_mem {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    {t : Fin m} {p J : Fin n} (hJ : J ∈ S t) (hp : p ∉ S t) : 0 < ⟪F.N t, x J - x p⟫ := by
  rw [F.inner_sub, F.zero t J hJ]; linarith [F.neg t p hp]

/-- Forced facing: `p ∈ t`, `J ∉ t` gives `t` strictly down at `x J - x p`. -/
theorem face_down_of_mem {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    {t : Fin m} {p J : Fin n} (hp : p ∈ S t) (hJ : J ∉ S t) : ⟪F.N t, x J - x p⟫ < 0 := by
  rw [F.inner_sub, F.zero t p hp]; linarith [F.neg t J hJ]

theorem seam_face_core {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    {t : Fin m} {p q r v : Fin n} (hp : p ∈ S t) (hq : q ∈ S t) (hr : r ∈ S t)
    (w : ℝ³) :
    det3 (x q - x p) (x r - x p) w * det3 (x q - x p) (x r - x p) (x v - x p) * ⟪F.N t, F.N t⟫ ^ 2 =
      det3 (x q - x p) (x r - x p) (F.N t) ^ 2 * (⟪F.N t, w⟫ * ⟪F.N t, x v - x p⟫) := by
  have hu : ⟪F.N t, x q - x p⟫ = 0 := by rw [F.inner_sub, F.zero t q hq, F.zero t p hp]; ring
  have hv' : ⟪F.N t, x r - x p⟫ = 0 := by rw [F.inner_sub, F.zero t r hr, F.zero t p hp]; ring
  have e1 := det_perp' (x q - x p) (x r - x p) w (F.N t) hu hv'
  have e2 := det_perp' (x q - x p) (x r - x p) (x v - x p) (F.N t) hu hv'
  calc _ = (det3 (x q - x p) (x r - x p) w * ⟪F.N t, F.N t⟫) *
        (det3 (x q - x p) (x r - x p) (x v - x p) * ⟪F.N t, F.N t⟫) := by ring
    _ = _ := by rw [e1, e2]; ring

theorem nn_pos {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    {t : Fin m} {p v : Fin n} (hv : v ∉ S t) (hp : p ∈ S t) : 0 < ⟪F.N t, F.N t⟫ := by
  have hb : ⟪F.N t, x v - x p⟫ < 0 := face_down_of_mem F hp hv
  rcases (real_inner_self_nonneg (x := F.N t)).lt_or_eq with h | h
  · exact h
  · have : F.N t = 0 := inner_self_eq_zero.1 h.symm
    rw [this] at hb; simp at hb

/-- Literal form of a facing: `t` is strictly up at `w` iff (here: if) the orientation determinants of a
facet triple `p q r` against `w` and against an off-facet vertex `v` have opposite signs.  Metric-free. -/
theorem facing_up_of_det {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    {t : Fin m} {p q r v : Fin n} (hp : p ∈ S t) (hq : q ∈ S t) (hr : r ∈ S t) (hv : v ∉ S t)
    (w : ℝ³)
    (h : det3 (x q - x p) (x r - x p) w * det3 (x q - x p) (x r - x p) (x v - x p) < 0) :
    0 < ⟪F.N t, w⟫ := by
  have key := seam_face_core (v := v) F hp hq hr w
  have hnn := nn_pos F hv hp
  have hb : ⟪F.N t, x v - x p⟫ < 0 := face_down_of_mem F hp hv
  by_contra hw
  replace hw := not_lt.mp hw
  have h1 : 0 ≤ ⟪F.N t, w⟫ * ⟪F.N t, x v - x p⟫ := mul_nonneg_of_nonpos_of_nonpos hw hb.le
  have h2 : 0 ≤ det3 (x q - x p) (x r - x p) (F.N t) ^ 2 * (⟪F.N t, w⟫ * ⟪F.N t, x v - x p⟫) :=
    mul_nonneg (sq_nonneg _) h1
  have h3 : det3 (x q - x p) (x r - x p) w * det3 (x q - x p) (x r - x p) (x v - x p) *
      ⟪F.N t, F.N t⟫ ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
  linarith

theorem facing_down_of_det {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    {t : Fin m} {p q r v : Fin n} (hp : p ∈ S t) (hq : q ∈ S t) (hr : r ∈ S t) (hv : v ∉ S t)
    (w : ℝ³)
    (h : 0 < det3 (x q - x p) (x r - x p) w * det3 (x q - x p) (x r - x p) (x v - x p)) :
    ⟪F.N t, w⟫ < 0 := by
  have key := seam_face_core (v := v) F hp hq hr w
  have hnn := nn_pos F hv hp
  have hb : ⟪F.N t, x v - x p⟫ < 0 := face_down_of_mem F hp hv
  by_contra hw
  replace hw := not_lt.mp hw
  have h1 : ⟪F.N t, w⟫ * ⟪F.N t, x v - x p⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw hb.le
  have h2 : det3 (x q - x p) (x r - x p) (F.N t) ^ 2 * (⟪F.N t, w⟫ * ⟪F.N t, x v - x p⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1
  have h3 : 0 < det3 (x q - x p) (x r - x p) w * det3 (x q - x p) (x r - x p) (x v - x p) *
      ⟪F.N t, F.N t⟫ ^ 2 := mul_pos h (by positivity)
  linarith

/-! ### The three instances -/

def I34a : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 4, 6, 2, 5]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 1, 2, 4, 5}
  Dn := {3, 6, 7, 8}
  a := 2
  b := 4

def I34b : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 4, 6, 2, 5]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 1, 2, 4, 5}
  Dn := {3, 6, 7, 8}
  a := 4
  b := 3

def I53 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![1, 2, 3, 4, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {5, 7, 8}
  Dn := {0, 1, 2, 3, 4, 6}
  a := 1
  b := 4

theorem cyc34a : S0xCycUD s0x_S24 I34a.c I34a.U I34a.Dn := by decide +kernel
theorem cyc34b : S0xCycUD s0x_S24 I34b.c I34b.U I34b.Dn := by decide +kernel
theorem cyc53 : S0xCycUD s0x_S24 I53.c I53.U I53.Dn := by decide +kernel

theorem shape34a : InstShape I34a 5 {2} {0, 4, 6} := by
  have hv : (I34a.a - I34a.b).val = 3 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem shape34b : InstShape I34b 2 {5} {0, 4, 6} := by
  have hv : (I34b.a - I34b.b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    obtain rfl : s = 1 := by omega
    decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem shape53 : InstShape I53 6 {1, 2} {3, 4} := by
  have hv : (I53.a - I53.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

/-! ### ParPairAt literals -/

theorem det3_neg_snd (a b c : ℝ³) : det3 a (-b) c = - det3 a b c := by
  simp only [det3_expand, PiLp.neg_apply]; ring

theorem pp34a {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3))
    (h1 : det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 3) < 0)
    (h2 : det3 (x 2 - x 6) (x 4 - x 5) (x 4 - x 3) < 0) :
    ParPairAt (fun i => x (I34a.c i)) (x 4 - x 3) I34a.a I34a.b := by
  have n2 : det3 (x 2 - x 6) (x 6 - x 5) (x 4 - x 3) = - det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n3 : det3 (x 2 - x 6) (x 2 - x 5) (x 4 - x 3) = - det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · change det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 3) * det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · change det3 (x 2 - x 6) (x 4 - x 5) (x 4 - x 3) * det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos h2 h0
  · change det3 (x 2 - x 6) (x 6 - x 5) (x 4 - x 3) * det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3) < 0
    rw [n2]; nlinarith
  · change det3 (x 2 - x 6) (x 2 - x 5) (x 4 - x 3) * det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3) < 0
    rw [n3]; nlinarith
  · exact absurd rfl hj

theorem pp34b {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3))
    (h1 : det3 (x 0 - x 5) (x 4 - x 2) (x 4 - x 3) < 0)
    (h2 : det3 (x 0 - x 5) (x 6 - x 2) (x 4 - x 3) < 0) :
    ParPairAt (fun i => x (I34b.c i)) (x 4 - x 3) I34b.a I34b.b := by
  have n0 : det3 (x 0 - x 5) (x 0 - x 2) (x 4 - x 3) = - det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n4 : det3 (x 0 - x 5) (x 5 - x 2) (x 4 - x 3) = - det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · change det3 (x 0 - x 5) (x 0 - x 2) (x 4 - x 3) * det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3) < 0
    rw [n0]; nlinarith
  · change det3 (x 0 - x 5) (x 4 - x 2) (x 4 - x 3) * det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · change det3 (x 0 - x 5) (x 6 - x 2) (x 4 - x 3) * det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos h2 h0
  · exact absurd rfl hj
  · change det3 (x 0 - x 5) (x 5 - x 2) (x 4 - x 3) * det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3) < 0
    rw [n4]; nlinarith

theorem pp53 {x : Fin 7 → ℝ³}
    (h0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (h1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (h2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5)) :
    ParPairAt (fun i => x (I53.c i)) (x 3 - x 5) I53.a I53.b := by
  have n1 : det3 (x 3 - x 2) (x 2 - x 6) (x 3 - x 5) = - det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n2 : det3 (x 3 - x 2) (x 3 - x 6) (x 3 - x 5) = - det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · change det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5) * det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0
    exact mul_neg_of_pos_of_neg h1 h0
  · change det3 (x 3 - x 2) (x 2 - x 6) (x 3 - x 5) * det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0
    rw [n1]; nlinarith
  · change det3 (x 3 - x 2) (x 3 - x 6) (x 3 - x 5) * det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0
    rw [n2]; nlinarith
  · change det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5) * det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0
    exact mul_neg_of_pos_of_neg h2 h0
  · exact absurd rfl hj

/-! ### Facings and the two Rupert wirings -/

/-- View 34 (`u = x 4 - x 3`, edge `3 4 = D ∩ I`): validity of the two instances, then Rupert from the
six strict depth facts `{2,5} < {0,4,6}`.  Literals: facings A, B, C, F up (4), ParPair signs (3 + 3). -/
theorem isRupert_seam34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fA : 0 < ⟪F.N 0, x 4 - x 3⟫) (fB : 0 < ⟪F.N 1, x 4 - x 3⟫)
    (fC : 0 < ⟪F.N 2, x 4 - x 3⟫) (fF : 0 < ⟪F.N 5, x 4 - x 3⟫)
    (a0 : 0 < det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3))
    (a1 : det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 3) < 0)
    (a2 : det3 (x 2 - x 6) (x 4 - x 5) (x 4 - x 3) < 0)
    (b0 : 0 < det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3))
    (b1 : det3 (x 0 - x 5) (x 4 - x 2) (x 4 - x 3) < 0)
    (b2 : det3 (x 0 - x 5) (x 6 - x 2) (x 4 - x 3) < 0)
    (f20 : 0 < ⟪x 0 - x 2, x 4 - x 3⟫) (f24 : 0 < ⟪x 4 - x 2, x 4 - x 3⟫)
    (f26 : 0 < ⟪x 6 - x 2, x 4 - x 3⟫)
    (f50 : 0 < ⟪x 0 - x 5, x 4 - x 3⟫) (f54 : 0 < ⟪x 4 - x 5, x 4 - x 3⟫)
    (f56 : 0 < ⟪x 6 - x 5, x 4 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  have hU : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)), 0 < ⟪F.N t, x 4 - x 3⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact fA
    · exact fB
    · exact fC
    · exact face_up_of_mem F (by decide) (by decide)
    · exact fF
  have hD : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)), t ≠ 3 → t ≠ 8 → ⟪F.N t, x 4 - x 3⟫ < 0 := by
    intro t ht h3 h8
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact absurd rfl h3
    · exact face_down_of_mem F (by decide) (by decide)
    · exact face_down_of_mem F (by decide) (by decide)
    · exact absurd rfl h8
  refine isRupert_edgeView_closedTie F (EdgeViewLink.inj_of_fac24 F) (F₁ := 3) (F₂ := 8) (p := 3)
    (J := 4) (v₁ := 1) (v₂ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) {I34a, I34b} ((Set.finite_singleton _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact cyc34a
    · exact cyc34b
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl <;> exact hD t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact pp34a a0 a1 a2
    · exact pp34b b0 b1 b2
  · exact cover34_two (x := x) (x 4 - x 3) _ I34a I34b (by simp) (by simp) shape34a shape34b
      f20 f24 f26 f50 f54 f56

/-- View 53 (`u = x 3 - x 5`, edge `5 3 = D ∩ G`): one instance.  Literals: facings A, B, E down and F
up (4), ParPair signs (3). -/
theorem isRupert_seam53 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fA : ⟪F.N 0, x 3 - x 5⟫ < 0) (fB : ⟪F.N 1, x 3 - x 5⟫ < 0)
    (fE : ⟪F.N 4, x 3 - x 5⟫ < 0) (fF : 0 < ⟪F.N 5, x 3 - x 5⟫)
    (c0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (c1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5))
    (f16 : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) (f26 : 0 < ⟪x 6 - x 2, x 3 - x 5⟫)
    (f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫) (f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫) :
    IsRupert (Finset.univ.image x) := by
  have hU : ∀ t ∈ ({5, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N t, x 3 - x 5⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact fF
    · exact face_up_of_mem F (by decide) (by decide)
    · exact face_up_of_mem F (by decide) (by decide)
  have hD : ∀ t ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)), t ≠ 3 → t ≠ 6 →
      ⟪F.N t, x 3 - x 5⟫ < 0 := by
    intro t ht h3 h6
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fA
    · exact fB
    · exact face_down_of_mem F (by decide) (by decide)
    · exact absurd rfl h3
    · exact fE
    · exact absurd rfl h6
  refine isRupert_edgeView_closedTie F (EdgeViewLink.inj_of_fac24 F) (F₁ := 3) (F₂ := 6) (p := 5)
    (J := 3) (v₁ := 1) (v₂ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) {I53} (Set.finite_singleton _) ?_ ?_ ?_ ?_ ?_
  · intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; exact cyc53
  · intro I hI t ht; rw [Set.mem_singleton_iff] at hI; subst hI; exact hU t ht
  · intro I hI t ht; rw [Set.mem_singleton_iff] at hI; subst hI; exact hD t ht
  · intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; exact pp53 c0 c1 c2
  · exact cover53_one (x := x) (x 3 - x 5) _ I53 (by simp) shape53 f16 f26 f63 f64

/-! ### Satisfiability: an explicit shape with an `S0xFac`, all literal sets hold -/

noncomputable def xe : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[101/100, 38/25, 17/10], !₂[7/8, 1/4, 3/2],
    !₂[17/16, 9/16, 1/16], !₂[0, 0, 1]]

noncomputable def Ne : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[0, -1, 0], !₂[1, 1, -10], !₂[106, -13, 11], !₂[2, -11, 2], !₂[-1, 0, 0],
    !₂[1242, 2789, -1591], !₂[-222, 101, 101], !₂[-234, -43, 431]]

noncomputable def ce : Fin 9 → ℝ := ![0, 0, 1, 106, 2, 0, 2789, 101, 431]

theorem inner3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

noncomputable def Fe : S0xFac 9 s0x_S24 xe where
  f t y := ⟪Ne t, y⟫ - ce t
  N := Ne
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [inner3, Ne, xe, ce] <;> norm_num)
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [inner3, Ne, xe, ce] <;> norm_num)

theorem sat34 :
    (0 < ⟪Fe.N 0, xe 4 - xe 3⟫ ∧ 0 < ⟪Fe.N 1, xe 4 - xe 3⟫ ∧ 0 < ⟪Fe.N 2, xe 4 - xe 3⟫ ∧
      0 < ⟪Fe.N 5, xe 4 - xe 3⟫) ∧
    (0 < det3 (xe 2 - xe 6) (xe 5 - xe 6) (xe 4 - xe 3) ∧
      det3 (xe 2 - xe 6) (xe 0 - xe 5) (xe 4 - xe 3) < 0 ∧
      det3 (xe 2 - xe 6) (xe 4 - xe 5) (xe 4 - xe 3) < 0) ∧
    (0 < det3 (xe 0 - xe 5) (xe 2 - xe 5) (xe 4 - xe 3) ∧
      det3 (xe 0 - xe 5) (xe 4 - xe 2) (xe 4 - xe 3) < 0 ∧
      det3 (xe 0 - xe 5) (xe 6 - xe 2) (xe 4 - xe 3) < 0) := by
  simp only [Fe, Ne, xe, inner3, det3_expand, PiLp.sub_apply]
  norm_num

theorem sat53 :
    (⟪Fe.N 0, xe 3 - xe 5⟫ < 0 ∧ ⟪Fe.N 1, xe 3 - xe 5⟫ < 0 ∧ ⟪Fe.N 4, xe 3 - xe 5⟫ < 0 ∧
      0 < ⟪Fe.N 5, xe 3 - xe 5⟫) ∧
    (det3 (xe 3 - xe 2) (xe 6 - xe 2) (xe 3 - xe 5) < 0 ∧
      0 < det3 (xe 3 - xe 2) (xe 1 - xe 6) (xe 3 - xe 5) ∧
      0 < det3 (xe 3 - xe 2) (xe 4 - xe 6) (xe 3 - xe 5)) := by
  simp only [Fe, Ne, xe, inner3, det3_expand, PiLp.sub_apply]
  norm_num

/-- The determinant-literal form of the facings (`facing_up_of_det`) holds on the example too (facet A at
view 34, facet F at view 53). -/
example : det3 (xe 0 - xe 0) (xe 1 - xe 0) (xe 4 - xe 3) = 0 := by
  simp [det3_expand]


end Minimality.EdgeTieBridge.SeamInst
