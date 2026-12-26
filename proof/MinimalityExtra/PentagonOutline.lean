module

public import MinimalityExtra.LeverPentagon
public import Minimality.Planes

/-!
# Pentagonal outlines: which corners are higher

* `rows`: The inequalities, for five real numbers (the heights).
* `weak`: The same for the heights of the corners of an outline.
* `pentagonalOutlineInequalities`, `pentagonalOutlineHasNumbering`, `flatOutlineIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace MinimalityExtra.PentagonOutline

open _root_.MinimalityExtra.LeverPentagon (S Ccw S_cyc S_neg cyclic index_ne ccw_or locallyRupert_of_ccw fin5)

variable {n : ℕ} {x : Fin n → ℝ³} {u : ℝ³}

/-! ### Five heights -/

/-- The three possible orders of the heights. -/
theorem orders {h0 h1 h2 h3 h4 : ℝ}
    (R0 : h2 ≤ h1 → h4 ≤ h1 → h2 ≤ h3 → h4 ≤ h3 → h2 = h1 ∧ h3 = h1 ∧ h4 = h1)
    (R1 : h0 ≤ h2 → h3 ≤ h2 → h0 ≤ h4 → h3 ≤ h4 → h2 = h0 ∧ h3 = h0 ∧ h4 = h0)
    (R2 : h0 ≤ h1 → h3 ≤ h1 → h0 ≤ h4 → h3 ≤ h4 → False)
    (R3 : h0 ≤ h1 → h2 ≤ h1 → h0 ≤ h4 → h2 ≤ h4 → False)
    (R4 : h0 ≤ h1 → h2 ≤ h1 → h0 ≤ h3 → h2 ≤ h3 → False)
    (W : (h4 ≤ h0 ∧ h1 ≤ h0 ∧ h1 ≤ h2 ∧ h3 ≤ h2) ∨ (h0 ≤ h1 ∧ h2 ≤ h1 ∧ h2 ≤ h3 ∧ h4 ≤ h3) ∨ (h1 ≤ h2 ∧ h3 ≤ h2 ∧ h3 ≤ h4 ∧ h0 ≤ h4) ∨
      (h2 ≤ h3 ∧ h4 ≤ h3 ∧ h4 ≤ h0 ∧ h1 ≤ h0) ∨ (h3 ≤ h4 ∧ h0 ≤ h4 ∧ h0 ≤ h1 ∧ h2 ≤ h1)) :
    h1 ≤ h0 ∧ ((h1 ≤ h2 ∧ h4 ≤ h0 ∧ (h4 ≤ h3 ∨ h3 ≤ h2)) ∨ (h1 ≤ h2 ∧ h2 ≤ h0 ∧ h0 ≤ h4 ∧ h3 ≤ h2) ∨ (h4 ≤ h0 ∧ h1 ≤ h4 ∧ h2 ≤ h1 ∧ h4 ≤ h3)) := by
  rcases W with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact ⟨b, .inl ⟨c, a, .inr d⟩⟩
  · exfalso
    rcases le_total h0 h3 with e | e
    · exact R4 a b e c
    · obtain ⟨e1, e2, e3⟩ := R0 b (by linarith) c d
      exact R4 a b (by linarith) c
  · rcases le_total h0 h2 with e | e
    · obtain ⟨e1, e2, e3⟩ := R1 e b d c
      exact ⟨by linarith, .inl ⟨a, by linarith, .inr b⟩⟩
    · exact ⟨by linarith, .inr (.inl ⟨a, e, d, b⟩)⟩
  · refine ⟨d, ?_⟩
    rcases le_total h1 h2 with e | e
    · exact .inl ⟨e, c, .inl b⟩
    · refine .inr (.inr ⟨c, ?_, e, b⟩)
      by_contra f; push Not at f
      obtain ⟨e1, e2, e3⟩ := R0 e f.le a b
      linarith
  · exfalso
    rcases le_total h3 h1 with e | e
    · exact R2 c e b a
    · exact R3 c d b (by linarith)

/-- The inequalities for the heights. -/
theorem rows {h0 h1 h2 h3 h4 a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q) (sum : p + q = 1 + a + b)
    (rel : p * h2 + q * h4 = a * h0 + b * h1 + h3)
    (H : h1 ≤ h0 ∧ ((h1 ≤ h2 ∧ h4 ≤ h0 ∧ (h4 ≤ h3 ∨ h3 ≤ h2)) ∨ (h1 ≤ h2 ∧ h2 ≤ h0 ∧ h0 ≤ h4 ∧ h3 ≤ h2) ∨ (h4 ≤ h0 ∧ h1 ≤ h4 ∧ h2 ≤ h1 ∧ h4 ≤ h3))) :
    0 ≤ h0 - h1 ∧ (q - a ≤ 1 → 0 ≤ h2 - h1) ∧ (0 ≤ q - a → 0 ≤ h0 - h4) ∧ (q - a ≤ 0 → 0 ≤ q * (h0 - h4) - (q - a) * (h0 - h1)) ∧
      (0 ≤ q - a → q - a ≤ 1 → 0 ≤ p * (q - a) * (h2 - h1) + q * (1 - (q - a)) * (h0 - h4) - (q - a) * (1 - (q - a)) * (h0 - h1)) ∧
      (1 ≤ q - a → 0 ≤ p * (h2 - h1) - (1 - (q - a)) * (h0 - h1)) := by
  obtain ⟨Z, H⟩ := H
  obtain rfl : p = 1 + a + b - q := by linarith
  obtain rfl : h3 = (1 + a + b - q) * h2 + q * h4 - a * h0 - b * h1 := by linarith
  have X : q - a ≤ 1 → h1 ≤ h2 := by
    intro k
    rcases H with H | H | ⟨c, d, e, f⟩
    · exact H.1
    · exact H.1
    · by_contra g; push Not at g
      linarith [mul_neg_of_pos_of_neg hp (sub_neg.2 g), mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 d), mul_nonneg ha (sub_nonneg.2 c)]
  have Y : 0 ≤ q - a → h4 ≤ h0 := by
    intro k
    rcases H with H | ⟨c, d, e, f⟩ | H
    · exact H.2.1
    · by_contra g; push Not at g
      linarith [mul_neg_of_pos_of_neg hq (sub_neg.2 g), mul_nonneg k (sub_nonneg.2 d), mul_nonneg hb (sub_nonneg.2 c)]
    · exact H.1
  refine ⟨by linarith, fun k => by linarith [X k], fun k => by linarith [Y k], fun k => ?_, fun k k' => ?_, fun k => ?_⟩
  · have z := mul_nonneg (neg_nonneg.2 k) (sub_nonneg.2 Z)
    rcases H with H | ⟨c, d, e, f⟩ | H
    · linarith [mul_nonneg hq.le (sub_nonneg.2 H.2.1)]
    · linarith [mul_nonneg (neg_nonneg.2 k) (sub_nonneg.2 c), mul_nonneg hb (sub_nonneg.2 c)]
    · linarith [mul_nonneg hq.le (sub_nonneg.2 H.1)]
  · have r : h4 ≤ (1 + a + b - q) * h2 + q * h4 - a * h0 - b * h1 ∨ (1 + a + b - q) * h2 + q * h4 - a * h0 - b * h1 ≤ h2 := by
      rcases H with H | H | H
      · exact H.2.2
      · exact .inr H.2.2.2
      · exact .inl H.2.2.2
    rcases r with r | r
    · linarith [mul_nonneg k (sub_nonneg.2 r), mul_nonneg ha (sub_nonneg.2 (Y k))]
    · linarith [mul_nonneg (sub_nonneg.2 k') (sub_nonneg.2 r), mul_nonneg hb (sub_nonneg.2 (X k'))]
  · have z := mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 Z)
    rcases H with H | H | ⟨c, d, e, f⟩
    · linarith [mul_nonneg hp.le (sub_nonneg.2 H.1)]
    · linarith [mul_nonneg hp.le (sub_nonneg.2 H.1)]
    · linarith [mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 c), mul_nonneg ha (sub_nonneg.2 c)]

/-! ### Four corners -/

/-- Six times the volume of the tetrahedron `a b c d`, with a sign. -/
noncomputable def vol (a b c d : ℝ³) : ℝ := det3 (b - a) (c - a) (d - a)

/-- The two points where the diagonals `a c` and `b d` cross on the screen differ by a multiple of `u`. -/
theorem lift (a b c d u : ℝ³) :
    det3 (b - a) (c - a) u • (d - a) + det3 (c - a) (d - a) u • (b - a) - det3 (b - a) (d - a) u • (c - a) = vol a b c d • u := by
  ext i; fin_cases i <;> simp [det3, vol] <;> ring

theorem area4 (a b c d u : ℝ³) : det3 (c - b) (d - b) u = det3 (b - a) (c - a) u + det3 (c - a) (d - a) u - det3 (b - a) (d - a) u := by
  simp only [det3, PiLp.sub_apply]; ring

/-- If the diagonal `b d` is not in front of `a c`, then `b` and `d` are not both higher. -/
theorem even {P Q T W E a b c d : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hT : 0 < T) (hW : 0 < W) (w : W = P + Q - T)
    (e : P * (d - a) + Q * (b - a) - T * (c - a) = E) (hE : E ≤ 0) (ba : a ≤ b) (bc : c ≤ b) (da : a ≤ d) (dc : c ≤ d) : b = a ∧ c = a ∧ d = a := by
  subst w
  have z : ∀ {s t : ℝ}, 0 < s → s * t ≤ 0 → t ≤ 0 := fun hs h => by
    by_contra h'; push Not at h'; linarith [mul_pos hs h']
  rcases le_total a c with h | h
  · have k1 := mul_nonneg hP.le (sub_nonneg.2 dc)
    have k2 := mul_nonneg hQ.le (sub_nonneg.2 bc)
    have k3 := mul_nonneg hW.le (sub_nonneg.2 h)
    have := z hP (by linarith : P * (d - c) ≤ 0)
    have := z hQ (by linarith : Q * (b - c) ≤ 0)
    have := z hW (by linarith : (P + Q - T) * (c - a) ≤ 0)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have k1 := mul_nonneg hP.le (sub_nonneg.2 da)
    have k2 := mul_nonneg hQ.le (sub_nonneg.2 ba)
    have k3 := mul_nonneg hT.le (sub_nonneg.2 h)
    have := z hP (by linarith : P * (d - a) ≤ 0)
    have := z hQ (by linarith : Q * (b - a) ≤ 0)
    have := z hT (by linarith : T * (a - c) ≤ 0)
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- `even` for the corners of a quadrilateral. -/
theorem quad {a b c d u : ℝ³} {s : ℝ} (hu : 0 < ⟪u, u⟫) (h1 : 0 < s * det3 (b - a) (c - a) u) (h2 : 0 < s * det3 (c - a) (d - a) u)
    (h3 : 0 < s * det3 (b - a) (d - a) u) (h4 : 0 < s * det3 (c - b) (d - b) u) (hE : s * vol a b c d ≤ 0)
    (ba : ⟪u, a⟫ ≤ ⟪u, b⟫) (bc : ⟪u, c⟫ ≤ ⟪u, b⟫) (da : ⟪u, a⟫ ≤ ⟪u, d⟫) (dc : ⟪u, c⟫ ≤ ⟪u, d⟫) :
    s * vol a b c d = 0 ∧ ⟪u, b⟫ = ⟪u, a⟫ ∧ ⟪u, c⟫ = ⟪u, a⟫ ∧ ⟪u, d⟫ = ⟪u, a⟫ := by
  have e := congrArg (fun z => ⟪u, z⟫) (lift a b c d u)
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at e
  have e' : s * det3 (b - a) (c - a) u * (⟪u, d⟫ - ⟪u, a⟫) + s * det3 (c - a) (d - a) u * (⟪u, b⟫ - ⟪u, a⟫) -
      s * det3 (b - a) (d - a) u * (⟪u, c⟫ - ⟪u, a⟫) = s * vol a b c d * ⟪u, u⟫ := by linear_combination s * e
  obtain ⟨k1, k2, k3⟩ := even h1 h2 h3 h4 (by rw [area4 a b c d]; ring) e' (mul_nonpos_of_nonpos_of_nonneg hE hu.le) ba bc da dc
  refine ⟨?_, k1, k2, k3⟩
  rw [k1, k2, k3] at e'
  have : s * vol a b c d * ⟪u, u⟫ = 0 := by rw [← e']; ring
  exact (mul_eq_zero.1 this).resolve_right hu.ne'

/-- `quad` for the other diagonal. -/
theorem quad' {a b c d u : ℝ³} {s : ℝ} (hu : 0 < ⟪u, u⟫) (h1 : 0 < s * det3 (b - a) (c - a) u) (h2 : 0 < s * det3 (c - a) (d - a) u)
    (h3 : 0 < s * det3 (b - a) (d - a) u) (h4 : 0 < s * det3 (c - b) (d - b) u) (hE : 0 ≤ s * vol a b c d)
    (ab : ⟪u, b⟫ ≤ ⟪u, a⟫) (ad : ⟪u, d⟫ ≤ ⟪u, a⟫) (cb : ⟪u, b⟫ ≤ ⟪u, c⟫) (cd : ⟪u, d⟫ ≤ ⟪u, c⟫) :
    ⟪u, b⟫ = ⟪u, a⟫ ∧ ⟪u, c⟫ = ⟪u, a⟫ ∧ ⟪u, d⟫ = ⟪u, a⟫ := by
  have r1 : det3 (d - a) (b - a) u = -det3 (b - a) (d - a) u := by simp only [det3]; ring
  have r2 : det3 (c - b) (a - b) u = det3 (b - a) (c - a) u := by simp only [det3, PiLp.sub_apply]; ring
  have r3 : det3 (d - b) (a - b) u = det3 (b - a) (d - a) u := by simp only [det3, PiLp.sub_apply]; ring
  have r4 : det3 (d - c) (a - c) u = det3 (c - a) (d - a) u := by simp only [det3, PiLp.sub_apply]; ring
  have r5 : vol b c d a = -vol a b c d := by simp only [vol, det3, PiLp.sub_apply]; ring
  obtain ⟨-, k1, k2, k3⟩ := quad (a := b) (b := c) (c := d) (d := a) (s := s) hu h4 (by rwa [r3]) (by rwa [r2]) (by rwa [r4])
    (by rw [r5]; linarith) cb cd ab ad
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Two peaks -/

theorem locallyRupert_of_ccw_neg {k : ℕ} (hk : 2 ≤ k) {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) (hw : Ccw x (-u) r) (p : Fin (k + 1))
    (hp : ∀ i, i ≠ p → i ≠ p + 1 → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫) : IsLocallyRupert (univ.image x) := by
  refine locallyRupert_of_ccw (u := u) hk (r := fun i => r (-i)) (hr.comp neg_injective) (fun i j j1 j2 => ?_) (-(p + 1)) fun i i1 i2 => ?_
  · have := hw (-(i + 1)) j j2 (by rwa [show -(i + 1) + 1 = -i by abel])
    rw [S_neg, show -(i + 1) + 1 = -i by abel] at this
    have e : S x u (r (-i)) (r (-(i + 1))) j = -S x u (r (-(i + 1))) (r (-i)) j := by simp only [S, det3, PiLp.sub_apply]; ring
    show 0 < S x u (r (-i)) (r (-(i + 1))) j
    rw [e]; exact this
  · have := hp (-i) (fun e => i2 (by rw [← e]; abel)) (fun e => i1 (by rw [← e, neg_neg]))
    rw [show -i - 1 = -(i + 1) by abel, show -i + 1 = -(i - 1) by abel] at this
    exact this.symm

/-- The outline `r` is in counterclockwise order, seen from the side `s u`, where `s` is a sign. -/
def Turns (x : Fin n → ℝ³) (s : ℝ) (u : ℝ³) {k : ℕ} (r : Fin (k + 1) → Fin n) : Prop := (s = 1 ∨ s = -1) ∧ Ccw x (s • u) r

theorem turns_of_outline {k : ℕ} (hk : 2 ≤ k) {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) (h : HasOutline x u r) : ∃ s, Turns x s u r := by
  rcases ccw_or hk hr h with h | h
  · exact ⟨1, .inl rfl, by rwa [one_smul]⟩
  · exact ⟨-1, .inr rfl, by rwa [neg_one_smul]⟩

/-- Peaks of an outline that does not have one hill. -/
theorem peak {k : ℕ} (hk : 2 ≤ k) {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) {s : ℝ} (h : Turns x s u r) (hL : ¬ IsLocallyRupert (univ.image x)) (p : Fin (k + 1)) :
    ∃ i, i ≠ p ∧ i ≠ p + 1 ∧ ⟪u, x (r (i - 1))⟫ ≤ ⟪u, x (r i)⟫ ∧ ⟪u, x (r (i + 1))⟫ ≤ ⟪u, x (r i)⟫ := by
  by_contra hno
  push Not at hno
  have hp : ∀ i, i ≠ p → i ≠ p + 1 → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫ := by
    intro i h1 h2
    simp only [real_inner_comm u]
    by_contra h3
    push Not at h3
    exact absurd (hno i h1 h2 h3.1) (not_lt.2 h3.2)
  obtain ⟨rfl | rfl, h⟩ := h
  · exact hL (locallyRupert_of_ccw hk hr (by rwa [one_smul] at h) p hp)
  · exact hL (locallyRupert_of_ccw_neg hk hr (by rwa [neg_one_smul] at h) p hp)

theorem two_of_five : ∀ P : Fin 5 → Bool, (∀ p, ∃ i, i ≠ p ∧ i ≠ p + 1 ∧ P i = true) → ∃ i, P i = true ∧ P (i + 2) = true := by decide

theorem two_peaks {h : Fin 5 → ℝ} (H : ∀ p, ∃ i, i ≠ p ∧ i ≠ p + 1 ∧ h (i - 1) ≤ h i ∧ h (i + 1) ≤ h i) :
    ∃ i, (h (i - 1) ≤ h i ∧ h (i + 1) ≤ h i) ∧ h (i + 2 - 1) ≤ h (i + 2) ∧ h (i + 2 + 1) ≤ h (i + 2) := by
  classical
  obtain ⟨i, h1, h2⟩ := two_of_five (fun i => decide (h (i - 1) ≤ h i ∧ h (i + 1) ≤ h i)) (fun p => by
    obtain ⟨i, a, b, c⟩ := H p
    exact ⟨i, a, b, decide_eq_true c⟩)
  exact ⟨i, of_decide_eq_true h1, of_decide_eq_true h2⟩

/-! ### The outline -/

theorem S_smul (s : ℝ) (i j k : Fin n) : S x (s • u) i j k = s * S x u i j k := by
  simp only [S, det3, PiLp.smul_apply, smul_eq_mul]; ring

theorem areas {r : Fin 5 → Fin n} (hr : Function.Injective r) {s : ℝ} (h : Turns x s u r) (i j k : Fin 5) (h1 : i < j) (h2 : j < k) :
    0 < s * det3 (x (r j) - x (r i)) (x (r k) - x (r i)) u := by
  have hw := h.2
  have t := (by decide : ∀ i j k : Fin 5, i < j → j < k → (j = i + 1 ∧ k ≠ i ∧ k ≠ i + 1) ∨ (k = j + 1 ∧ i ≠ j ∧ i ≠ j + 1) ∨ (i = k + 1 ∧ j ≠ k ∧ j ≠ k + 1)) i j k h1 h2
  change 0 < s * S x u (r i) (r j) (r k)
  rw [← S_smul]
  rcases t with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩
  · exact hw _ _ (hr.ne a) (hr.ne b)
  · rw [S_cyc]; exact hw _ _ (hr.ne a) (hr.ne b)
  · rw [← S_cyc]; exact hw _ _ (hr.ne a) (hr.ne b)

theorem continuous_S (i j k : Fin n) : Continuous fun w : ℝ³ => S x w i j k := by
  unfold S det3; fun_prop

/-- The condition is open. -/
theorem turns_eventually {k : ℕ} {r : Fin (k + 1) → Fin n} {s : ℝ} (h : Turns x s u r) : ∀ᶠ w in 𝓝 u, Turns x s w r := by
  refine Filter.Eventually.and (.of_forall fun _ => h.1) (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
  by_cases h1 : j = r i
  · exact .of_forall fun w h => absurd h1 h
  by_cases h2 : j = r (i + 1)
  · exact .of_forall fun w _ h => absurd h2 h
  have c : Continuous fun w : ℝ³ => S x (s • w) (r i) (r (i + 1)) j := (continuous_S _ _ _).comp (continuous_const_smul s)
  filter_upwards [c.continuousAt.eventually_const_lt (h.2 i j h1 h2)] with w hw _ _ using hw

/-- The volumes of the tetrahedra are multiples of one of them. -/
theorem vols {y0 y1 y2 y3 y4 : ℝ³} {a b p q : ℝ} (sum : p + q = 1 + a + b) (rel : p • y2 + q • y4 = a • y0 + b • y1 + y3) :
    vol y1 y2 y3 y4 = -a * vol y0 y1 y2 y4 ∧ vol y0 y2 y3 y4 = b * vol y0 y1 y2 y4 ∧ vol y0 y1 y3 y4 = p * vol y0 y1 y2 y4 ∧
      vol y0 y1 y2 y3 = q * vol y0 y1 y2 y4 := by
  obtain rfl : p = 1 + a + b - q := by linarith
  have e : ∀ i, y3 i = (1 + a + b - q) * y2 i + q * y4 i - a * y0 i - b * y1 i := by
    intro i
    have := congrArg (fun z : ℝ³ => z i) rel
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [vol, det3, PiLp.sub_apply, e] <;> ring

/-- `p` and `q` are positive, because the outline is convex. -/
theorem pos {y : Fin 5 → ℝ³} {a b p q s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : p + q = 1 + a + b) (rel : p • y 2 + q • y 4 = a • y 0 + b • y 1 + y 3)
    (hA : ∀ i j k : Fin 5, i < j → j < k → 0 < s * det3 (y j - y i) (y k - y i) u) : 0 < p ∧ 0 < q := by
  have e : ∀ i, y 3 i = p * y 2 i + q * y 4 i - a * y 0 i - b * y 1 i := by
    intro i
    have := congrArg (fun z : ℝ³ => z i) rel
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  obtain rfl : p = 1 + a + b - q := by linarith
  have e1 : q * (s * det3 (y 3 - y 0) (y 4 - y 0) u) = (1 + a + b - q) * (s * det3 (y 2 - y 0) (y 3 - y 0) u) - b * (s * det3 (y 1 - y 0) (y 3 - y 0) u) := by
    simp only [det3, PiLp.sub_apply, e]; ring
  have e2 : a * (s * det3 (y 1 - y 0) (y 3 - y 0) u) = q * (s * det3 (y 3 - y 1) (y 4 - y 1) u) - (1 + a + b - q) * (s * det3 (y 2 - y 1) (y 3 - y 1) u) := by
    simp only [det3, PiLp.sub_apply, e]; ring
  have A013 := hA 0 1 3 (by decide) (by decide)
  have A023 := hA 0 2 3 (by decide) (by decide)
  have A034 := hA 0 3 4 (by decide) (by decide)
  have A123 := hA 1 2 3 (by decide) (by decide)
  have A134 := hA 1 3 4 (by decide) (by decide)
  constructor
  · by_contra h; push Not at h
    have hq : 0 < q := by linarith
    linarith [mul_pos hq A034, mul_nonneg hb A013.le, mul_nonneg (neg_nonneg.2 h) A023.le]
  · by_contra h; push Not at h
    have hp : 0 < 1 + a + b - q := by linarith
    linarith [mul_pos hp A123, mul_nonneg ha A013.le, mul_nonneg (neg_nonneg.2 h) A134.le]

/-- The sign of the volume from the crossing of the diagonals. -/
theorem vol_neg {y0 y1 y3 y4 : ℝ³} {s : ℝ} (hA : 0 < s * det3 (y1 - y0) (y4 - y0) u)
    (h : ∃ y ∈ segment ℝ y0 y3, ∃ z ∈ segment ℝ y1 y4, ∃ t : ℝ, 0 < t ∧ y - z = t • u) : s * vol y0 y1 y3 y4 < 0 := by
  obtain ⟨_, ⟨c, d, -, hd, cd, rfl⟩, _, ⟨e, f, -, -, ef, rfl⟩, t, ht, h⟩ := h
  obtain rfl : c = 1 - d := by linarith
  obtain rfl : e = 1 - f := by linarith
  have k : d * (s * vol y0 y1 y3 y4) = -(t * (s * det3 (y1 - y0) (y4 - y0) u)) := by
    have c : ∀ i, t * u i = (1 - d) * y0 i + d * y3 i - ((1 - f) * y1 i + f * y4 i) := fun i => by
      have := congrArg (fun z : ℝ³ => z i) h
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      exact this.symm
    have : t * (s * det3 (y1 - y0) (y4 - y0) u) = s * ((((y1 - y0) 1 * (y4 - y0) 2 - (y1 - y0) 2 * (y4 - y0) 1)) * (t * u 0) +
        ((y1 - y0) 2 * (y4 - y0) 0 - (y1 - y0) 0 * (y4 - y0) 2) * (t * u 1) + ((y1 - y0) 0 * (y4 - y0) 1 - (y1 - y0) 1 * (y4 - y0) 0) * (t * u 2)) := by
      simp only [det3]; ring
    rw [this, c, c, c]
    simp only [vol, det3, PiLp.sub_apply]; ring
  by_contra h'
  push Not at h'
  linarith [mul_nonneg hd h', mul_pos ht hA]

/-- The inequalities for one view. -/
theorem weak {r : Fin 5 → Fin n} {a b p q s : ℝ} (hr : Function.Injective r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q) (sum : p + q = 1 + a + b)
    (rel : p • x (r 2) + q • x (r 4) = a • x (r 0) + b • x (r 1) + x (r 3)) (hL : ¬ IsLocallyRupert (univ.image x))
    (hV : s * vol (x (r 0)) (x (r 1)) (x (r 2)) (x (r 4)) < 0) (h : Turns x s u r) :
    let h := fun i => ⟪u, x (r i)⟫
    0 ≤ h 0 - h 1 ∧ (q - a ≤ 1 → 0 ≤ h 2 - h 1) ∧ (0 ≤ q - a → 0 ≤ h 0 - h 4) ∧ (q - a ≤ 0 → 0 ≤ q * (h 0 - h 4) - (q - a) * (h 0 - h 1)) ∧
      (0 ≤ q - a → q - a ≤ 1 → 0 ≤ p * (q - a) * (h 2 - h 1) + q * (1 - (q - a)) * (h 0 - h 4) - (q - a) * (1 - (q - a)) * (h 0 - h 1)) ∧
      (1 ≤ q - a → 0 ≤ p * (h 2 - h 1) - (1 - (q - a)) * (h 0 - h 1)) := by
  intro f
  have A := areas hr h
  have hu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 (by
    rintro rfl
    have := A 0 1 2 (by decide) (by decide)
    simp [det3] at this)
  obtain ⟨v0, v1, v2, v3⟩ := vols sum rel
  have A012 := A 0 1 2 (by decide) (by decide)
  have A013 := A 0 1 3 (by decide) (by decide)
  have A014 := A 0 1 4 (by decide) (by decide)
  have A023 := A 0 2 3 (by decide) (by decide)
  have A024 := A 0 2 4 (by decide) (by decide)
  have A034 := A 0 3 4 (by decide) (by decide)
  have A123 := A 1 2 3 (by decide) (by decide)
  have A124 := A 1 2 4 (by decide) (by decide)
  have A134 := A 1 3 4 (by decide) (by decide)
  have A234 := A 2 3 4 (by decide) (by decide)
  have V0 : 0 ≤ s * vol (x (r 1)) (x (r 2)) (x (r 3)) (x (r 4)) := by rw [v0]; linarith [mul_nonneg ha (neg_nonneg.2 hV.le)]
  have V1 : s * vol (x (r 0)) (x (r 2)) (x (r 3)) (x (r 4)) ≤ 0 := by rw [v1]; linarith [mul_nonneg hb (neg_nonneg.2 hV.le)]
  have V2 : s * vol (x (r 0)) (x (r 1)) (x (r 3)) (x (r 4)) < 0 := by rw [v2]; linarith [mul_pos hp (neg_pos.2 hV)]
  have V4 : s * vol (x (r 0)) (x (r 1)) (x (r 2)) (x (r 3)) < 0 := by rw [v3]; linarith [mul_pos hq (neg_pos.2 hV)]
  refine rows ha hb hp hq sum ?_ (orders (h3 := f 3) ?_ ?_ ?_ ?_ ?_ ?_)
  · have := congrArg (fun z => ⟪u, z⟫) rel
    simpa only [inner_add_right, real_inner_smul_right] using this
  · intro c1 c2 c3 c4
    exact quad' hu A123 A134 A124 A234 V0 c1 c2 c3 c4
  · intro c1 c2 c3 c4
    exact (quad hu A023 A034 A024 A234 V1 c1 c2 c3 c4).2
  · intro c1 c2 c3 c4
    exact V2.ne (quad hu A013 A034 A014 A134 V2.le c1 c2 c3 c4).1
  · intro c1 c2 c3 c4
    exact hV.ne (quad hu A012 A024 A014 A124 hV.le c1 c2 c3 c4).1
  · intro c1 c2 c3 c4
    exact V4.ne (quad hu A012 A023 A013 A123 V4.le c1 c2 c3 c4).1
  · obtain ⟨i, ⟨h1, h2⟩, h3, h4⟩ := two_peaks (h := f) (peak (by decide) hr h hL)
    fin_cases i
    · exact .inl ⟨h1, h2, h3, h4⟩
    · exact .inr (.inl ⟨h1, h2, h3, h4⟩)
    · exact .inr (.inr (.inl ⟨h1, h2, h3, h4⟩))
    · exact .inr (.inr (.inr (.inl ⟨h1, h2, h3, h4⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h1, h2, h3, h4⟩)))

/-- A linear form that is not negative near `u` is positive at `u`, or zero. -/
theorem strict {d : ℝ³} (hd : d ≠ 0) (h : ∀ᶠ w in 𝓝 u, 0 ≤ ⟪w, d⟫) : 0 < ⟪u, d⟫ := by
  have c : Tendsto (fun t : ℝ => u - t • d) (𝓝[>] 0) (𝓝 u) := by
    have : Continuous fun t : ℝ => u - t • d := by fun_prop
    have := this.tendsto 0
    rw [zero_smul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((c.eventually h).and self_mem_nhdsWithin).exists
  have h2 : 0 < t := h2
  rw [inner_sub_left, real_inner_smul_left] at h1
  linarith [mul_pos h2 (real_inner_self_pos.2 hd)]

theorem _root_.MinimalityExtra.pentagonalOutlineInequalities : PentagonalOutlineInequalities := by
  intro n x r a b p q hr ha hb sum rel hL O k Z X Y d hd
  have key : ∀ u ∈ O, 0 < ⟪u, d⟫ := by
    rintro u ⟨ho, hc⟩
    obtain ⟨s, hs⟩ := turns_of_outline (by decide) hr ho
    have A := areas hr hs
    obtain ⟨hp, hq⟩ := pos (y := fun i => x (r i)) ha hb sum rel A
    have hV : s * vol (x (r 0)) (x (r 1)) (x (r 2)) (x (r 4)) < 0 := by
      have := vol_neg (A 0 1 4 (by decide) (by decide)) hc
      rw [(vols sum rel).2.2.1] at this
      by_contra h; push Not at h
      linarith [mul_nonneg hp.le h]
    have A012 := A 0 1 2 (by decide) (by decide)
    have A014 := A 0 1 4 (by decide) (by decide)
    have A034 := A 0 3 4 (by decide) (by decide)
    refine strict ?_ ?_
    · -- `d` is not zero
      rintro rfl
      have z : ∀ e : ℝ³, det3 0 e u = 0 := fun e => by simp [det3]
      have sne : s ≠ 0 := by rintro rfl; simp at A012
      have e3 : ∀ i, x (r 3) i = p * x (r 2) i + q * x (r 4) i - a * x (r 0) i - b * x (r 1) i := by
        intro i
        have := congrArg (fun z : ℝ³ => z i) rel
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        linarith
      rcases hd with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · have t := z (x (r 2) - x (r 0))
        rw [h] at t
        have : s * det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u = -s * det3 Z (x (r 2) - x (r 0)) u := by simp only [Z, det3, PiLp.sub_apply]; ring
        rw [this, t] at A012; simp at A012
      · have t := z (x (r 1) - x (r 0))
        rw [h] at t
        have : s * det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u = -s * det3 X (x (r 1) - x (r 0)) u := by simp only [X, det3, PiLp.sub_apply]; ring
        rw [this, t] at A012; simp at A012
      · have t := z (x (r 1) - x (r 0))
        rw [h] at t
        have : s * det3 (x (r 1) - x (r 0)) (x (r 4) - x (r 0)) u = s * det3 Y (x (r 1) - x (r 0)) u := by simp only [Y, det3, PiLp.sub_apply]; ring
        rw [this, t] at A014; simp at A014
      · have t := z (x (r 1) - x (r 0))
        rw [h] at t
        have : q * (s * det3 (x (r 1) - x (r 0)) (x (r 4) - x (r 0)) u) = s * det3 (q • Y - k • Z) (x (r 1) - x (r 0)) u := by
          simp only [Y, Z, det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [t] at this
        linarith [mul_pos hq A014]
      · have e : ∀ i, (0 : ℝ) = k * (x (r 3) i - x (r 4) i) + a * (x (r 0) i - x (r 4) i) := by
          intro i
          have := congrArg (fun z : ℝ³ => z i) h
          simp only [Y, Z, X, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
          rw [e3 i]
          simp only [k] at this ⊢
          linear_combination this - (q - a) * x (r 1) i * sum
        have k0 : k * (s * det3 (x (r 3) - x (r 0)) (x (r 4) - x (r 0)) u) = 0 := by
          simp only [det3, PiLp.sub_apply]
          linear_combination s * ((x (r 0) 1 - x (r 4) 1) * u 2 - (x (r 0) 2 - x (r 4) 2) * u 1) * e 0
            + s * ((x (r 0) 2 - x (r 4) 2) * u 0 - (x (r 0) 0 - x (r 4) 0) * u 2) * e 1 + s * ((x (r 0) 0 - x (r 4) 0) * u 1 - (x (r 0) 1 - x (r 4) 1) * u 0) * e 2
        have k0 := (mul_eq_zero.1 k0).resolve_right A034.ne'
        have a0 : a * (s * det3 (x (r 1) - x (r 0)) (x (r 4) - x (r 0)) u) = 0 := by
          simp only [k0, zero_mul, zero_add] at e
          simp only [det3, PiLp.sub_apply]
          linear_combination -s * ((x (r 1) 1 - x (r 0) 1) * u 2 - (x (r 1) 2 - x (r 0) 2) * u 1) * e 0
            - s * ((x (r 1) 2 - x (r 0) 2) * u 0 - (x (r 1) 0 - x (r 0) 0) * u 2) * e 1 - s * ((x (r 1) 0 - x (r 0) 0) * u 1 - (x (r 1) 1 - x (r 0) 1) * u 0) * e 2
        have a0 := (mul_eq_zero.1 a0).resolve_right A014.ne'
        have : q - a = 0 := k0
        linarith
      · have t := z (x (r 1) - x (r 0))
        rw [h] at t
        have : p * (s * det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u) = -(s * det3 (p • X - (1 - k) • Z) (x (r 1) - x (r 0)) u) := by
          simp only [X, Z, det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [t] at this
        linarith [mul_pos hp A012]
    · filter_upwards [turns_eventually hs] with w hw
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := weak hr ha hb hp hq sum rel hL hV hw
      rcases hd with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨⟨c, c'⟩, rfl⟩ | ⟨c, rfl⟩
      · simpa only [Z, inner_sub_right] using h1
      · simpa only [X, inner_sub_right] using h2 c
      · simpa only [Y, inner_sub_right] using h3 c
      · simpa only [Y, Z, inner_sub_right, real_inner_smul_right] using h4 c
      · simpa only [X, Y, Z, inner_sub_right, inner_add_right, real_inner_smul_right] using h5 c c'
      · simpa only [X, Z, inner_sub_right, real_inner_smul_right] using h6 c
  refine ⟨key, fun u hu => ?_⟩
  have cl : IsClosed {u : ℝ³ | 0 ≤ ⟪u, d⟫} := isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (fun w hw => (key w hw).le) cl hu

/-! ### The numbering -/

theorem ccw_rot {w : ℝ³} {k : ℕ} {r : Fin (k + 1) → Fin n} (h : Ccw x w r) (c : Fin (k + 1)) : Ccw x w fun i => r (c + i) := by
  intro i j h1 h2
  have := h (c + i) j h1
  rw [add_assoc] at this
  exact this h2

theorem ccw_rev {w : ℝ³} {k : ℕ} {r : Fin (k + 1) → Fin n} (h : Ccw x w r) (c : Fin (k + 1)) : Ccw x (-w) fun i => r (c - i) := by
  intro i j h1 h2
  have e : c - (i + 1) + 1 = c - i := by abel
  have := h (c - (i + 1)) j h2 (by rw [e]; exact h1)
  rw [e] at this
  rw [S_neg]
  have e : S x w (r (c - i)) (r (c - (i + 1))) j = -S x w (r (c - (i + 1))) (r (c - i)) j := by simp only [S, det3, PiLp.sub_apply]; ring
  rw [e, neg_neg]; exact this

theorem outline_rot {k : ℕ} {r : Fin (k + 1) → Fin n} (h : HasOutline x u r) (c : Fin (k + 1)) : HasOutline x u fun i => r (c + i) := by
  refine ⟨h.1, fun i => ?_⟩
  have := h.2 (c + i)
  rw [add_assoc] at this
  exact this

theorem outline_rev {k : ℕ} {r : Fin (k + 1) → Fin n} (h : HasOutline x u r) (c : Fin (k + 1)) : HasOutline x u fun i => r (c - i) := by
  refine ⟨h.1, fun i => ?_⟩
  obtain ⟨m, m1, m2, m3⟩ := h.2 (c - (i + 1))
  rw [show c - (i + 1) + 1 = c - i by abel] at m2 m3
  refine ⟨m, m1, by rw [← neg_sub, inner_neg_right, m2, neg_zero], fun j h1 h2 => ?_⟩
  have := m3 j h2 h1
  rw [inner_sub_right] at this m2 ⊢
  linarith

/-- The coefficients of the affine relation between five points. -/
noncomputable def mu (s : ℝ) (y : Fin 5 → ℝ³) : Fin 5 → ℝ :=
  ![-(s * vol (y 1) (y 2) (y 3) (y 4)), s * vol (y 0) (y 2) (y 3) (y 4), -(s * vol (y 0) (y 1) (y 3) (y 4)), s * vol (y 0) (y 1) (y 2) (y 4),
    -(s * vol (y 0) (y 1) (y 2) (y 3))]

theorem mu_sum (s : ℝ) (y : Fin 5 → ℝ³) : mu s y 0 + mu s y 1 + mu s y 2 + mu s y 3 + mu s y 4 = 0 := by
  simp only [mu, Matrix.cons_val, vol, det3, PiLp.sub_apply]; ring

theorem mu_rel (s : ℝ) (y : Fin 5 → ℝ³) : mu s y 0 • y 0 + mu s y 1 • y 1 + mu s y 2 • y 2 + mu s y 3 • y 3 + mu s y 4 • y 4 = 0 := by
  ext i; fin_cases i <;> simp [mu, vol, det3] <;> ring

theorem vol_cyc (a b c d : ℝ³) : vol b c d a = -vol a b c d := by simp only [vol, det3, PiLp.sub_apply]; ring

theorem vol_rev (a b c d : ℝ³) : vol d c b a = vol a b c d := by simp only [vol, det3, PiLp.sub_apply]; ring

theorem vol_rev' (a b c d : ℝ³) : vol a d c b = -vol a b c d := by simp only [vol, det3, PiLp.sub_apply]; ring

theorem mu_rot1 (s : ℝ) (y : Fin 5 → ℝ³) : ∀ i, mu s (fun j => y (j + 1)) i = mu s y (i + 1) := by
  refine fin5 ?_ ?_ ?_ ?_ ?_
  · show -(s * vol (y 2) (y 3) (y 4) (y 0)) = s * vol (y 0) (y 2) (y 3) (y 4); rw [vol_cyc]; ring
  · show s * vol (y 1) (y 3) (y 4) (y 0) = -(s * vol (y 0) (y 1) (y 3) (y 4)); rw [vol_cyc]; ring
  · show -(s * vol (y 1) (y 2) (y 4) (y 0)) = s * vol (y 0) (y 1) (y 2) (y 4); rw [vol_cyc]; ring
  · show s * vol (y 1) (y 2) (y 3) (y 0) = -(s * vol (y 0) (y 1) (y 2) (y 3)); rw [vol_cyc]; ring
  · rfl

theorem mu_rot (s : ℝ) (y : Fin 5 → ℝ³) (c : Fin 5) : ∀ i, mu s (fun j => y (c + j)) i = mu s y (c + i) := by
  revert c
  refine cyclic (by simp) fun c ih i => ?_
  have := mu_rot1 s (fun j => y (c + j)) i
  rw [ih] at this
  rw [show c + 1 + i = c + (i + 1) by abel, ← this]
  congr 1; ext1 j; congr 1; abel

theorem mu_rev0 (s : ℝ) (y : Fin 5 → ℝ³) : ∀ i, mu (-s) (fun j => y (-j)) i = -mu s y (-i) := by
  refine fin5 ?_ ?_ ?_ ?_ ?_
  · show -(-s * vol (y 4) (y 3) (y 2) (y 1)) = -(-(s * vol (y 1) (y 2) (y 3) (y 4))); rw [vol_rev]; ring
  · show -s * vol (y 0) (y 3) (y 2) (y 1) = -(-(s * vol (y 0) (y 1) (y 2) (y 3))); rw [vol_rev']; ring
  · show -(-s * vol (y 0) (y 4) (y 2) (y 1)) = -(s * vol (y 0) (y 1) (y 2) (y 4)); rw [vol_rev']; ring
  · show -s * vol (y 0) (y 4) (y 3) (y 1) = -(-(s * vol (y 0) (y 1) (y 3) (y 4))); rw [vol_rev']; ring
  · show -(-s * vol (y 0) (y 4) (y 3) (y 2)) = -(s * vol (y 0) (y 2) (y 3) (y 4)); rw [vol_rev']; ring

theorem mu_rev (s : ℝ) (y : Fin 5 → ℝ³) (c i : Fin 5) : mu (-s) (fun j => y (c - j)) i = -mu s y (c - i) := by
  have := mu_rev0 s (fun j => y (c + j)) i
  rw [mu_rot] at this
  rw [sub_eq_add_neg, ← this]
  congr 1; ext1 j; rw [sub_eq_add_neg]

/-- The diagonals `a c` and `b d` of a quadrilateral cross on the screen, and `a c` is in front. -/
theorem crossing {a b c d : ℝ³} {s : ℝ} (h1 : 0 < s * det3 (b - a) (c - a) u) (h2 : 0 < s * det3 (c - a) (d - a) u)
    (h3 : 0 < s * det3 (b - a) (d - a) u) (h4 : 0 < s * det3 (c - b) (d - b) u) (hV : s * vol a b c d < 0) :
    ∃ y ∈ segment ℝ a c, ∃ z ∈ segment ℝ b d, ∃ t : ℝ, 0 < t ∧ y - z = t • u := by
  have L := lift a b c d u
  rw [area4 a b c d] at h4
  set P := det3 (b - a) (c - a) u
  set Q := det3 (c - a) (d - a) u
  set T := det3 (b - a) (d - a) u
  set D := vol a b c d
  have L' : (s * P) • (d - a) + (s * Q) • (b - a) - (s * T) • (c - a) = (s * D) • u := by
    rw [mul_smul, mul_smul, mul_smul, mul_smul, ← L, ← smul_add, ← smul_sub]
  have h4 : 0 < s * P + s * Q - s * T := by linarith
  generalize s * P = P' at *
  generalize s * Q = Q' at *
  generalize s * T = T' at *
  generalize s * D = D' at *
  have N : 0 < P' + Q' := by linarith
  have M : P' + Q' ≠ 0 := N.ne'
  refine ⟨((P' + Q' - T') / (P' + Q')) • a + (T' / (P' + Q')) • c, ⟨_, _, (div_pos h4 N).le, (div_pos h3 N).le, ?_, rfl⟩,
    (Q' / (P' + Q')) • b + (P' / (P' + Q')) • d, ⟨_, _, (div_pos h2 N).le, (div_pos h1 N).le, ?_, rfl⟩,
    -D' / (P' + Q'), div_pos (neg_pos.2 hV) N, ?_⟩
  · rw [← add_div, sub_add_cancel, div_self M]
  · rw [← add_div, add_comm, div_self M]
  · ext i
    have L := congrArg (fun z : ℝ³ => z i) L'
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at L ⊢
    field_simp
    linear_combination -L

/-- The numbering is right if the signs are `- - + - +`. -/
theorem finish {y : Fin 5 → ℝ³} {s : ℝ} (hA : ∀ i j k : Fin 5, i < j → j < k → 0 < s * det3 (y j - y i) (y k - y i) u)
    (h0 : mu s y 0 ≤ 0) (h1 : mu s y 1 ≤ 0) (h2 : 0 < mu s y 2) (h3 : mu s y 3 < 0) (h4 : 0 < mu s y 4) :
    (∃ v ∈ segment ℝ (y 0) (y 3), ∃ z ∈ segment ℝ (y 1) (y 4), ∃ t : ℝ, 0 < t ∧ v - z = t • u) ∧
      ∃ a b p q : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < p ∧ 0 < q ∧ p + q = 1 + a + b ∧ p • y 2 + q • y 4 = a • y 0 + b • y 1 + y 3 := by
  have hs := mu_sum s y
  have hr := mu_rel s y
  constructor
  · refine crossing (hA 0 1 3 (by decide) (by decide)) (hA 0 3 4 (by decide) (by decide)) (hA 0 1 4 (by decide) (by decide)) (hA 1 3 4 (by decide) (by decide)) ?_
    exact neg_pos.1 h2
  · generalize mu s y 0 = m0 at *
    generalize mu s y 1 = m1 at *
    generalize mu s y 2 = m2 at *
    generalize mu s y 3 = m3 at *
    generalize mu s y 4 = m4 at *
    have n3 := h3.ne
    refine ⟨m0 / m3, m1 / m3, m2 / -m3, m4 / -m3, div_nonneg_of_nonpos h0 h3.le, div_nonneg_of_nonpos h1 h3.le, div_pos h2 (neg_pos.2 h3),
      div_pos h4 (neg_pos.2 h3), ?_, ?_⟩
    · field_simp; linarith
    · ext i
      have := congrArg (fun z : ℝ³ => z i) hr
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this ⊢
      field_simp; linarith

theorem sign_pattern : ∀ σ : Fin 5 → SignType,
    (∀ i, (σ (i + 2) = 1 ∨ σ (i + 3) = 1 ∨ σ (i + 4) = 1) ∧ (σ (i + 2) = -1 ∨ σ (i + 3) = -1 ∨ σ (i + 4) = -1)) →
    ∃ c, (σ (c + 0) ≠ 1 ∧ σ (c + 1) ≠ 1 ∧ σ (c + 2) = 1 ∧ σ (c + 3) = -1 ∧ σ (c + 4) = 1) ∨
      (σ (c - 0) ≠ -1 ∧ σ (c - 1) ≠ -1 ∧ σ (c - 2) = -1 ∧ σ (c - 3) = 1 ∧ σ (c - 4) = -1) := by decide +kernel

/-- The relation, seen from one side of the outline. -/
theorem mu_side {r : Fin 5 → Fin n} (s : ℝ) (m b : ℝ³) (i : Fin 5) :
    let y := fun i => x (r i)
    mu s y i * ⟪m, y i - b⟫ + mu s y (i + 1) * ⟪m, y (i + 1) - b⟫ + mu s y (i + 2) * ⟪m, y (i + 2) - b⟫ + mu s y (i + 3) * ⟪m, y (i + 3) - b⟫ +
      mu s y (i + 4) * ⟪m, y (i + 4) - b⟫ = 0 := by
  intro y
  have h := congrArg (fun z => ⟪m, z⟫) (mu_rel s y)
  have hs := mu_sum s y
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h
  simp only [inner_sub_right]
  revert i
  refine fin5 ?_ ?_ ?_ ?_ ?_
  · show mu s y 0 * _ + mu s y 1 * (⟪m, y 1⟫ - _) + mu s y 2 * (⟪m, y 2⟫ - _) + mu s y 3 * (⟪m, y 3⟫ - _) + mu s y 4 * (⟪m, y 4⟫ - _) = 0
    linear_combination h - ⟪m, b⟫ * hs
  · show mu s y 1 * _ + mu s y 2 * (⟪m, y 2⟫ - _) + mu s y 3 * (⟪m, y 3⟫ - _) + mu s y 4 * (⟪m, y 4⟫ - _) + mu s y 0 * (⟪m, y 0⟫ - _) = 0
    linear_combination h - ⟪m, b⟫ * hs
  · show mu s y 2 * _ + mu s y 3 * (⟪m, y 3⟫ - _) + mu s y 4 * (⟪m, y 4⟫ - _) + mu s y 0 * (⟪m, y 0⟫ - _) + mu s y 1 * (⟪m, y 1⟫ - _) = 0
    linear_combination h - ⟪m, b⟫ * hs
  · show mu s y 3 * _ + mu s y 4 * (⟪m, y 4⟫ - _) + mu s y 0 * (⟪m, y 0⟫ - _) + mu s y 1 * (⟪m, y 1⟫ - _) + mu s y 2 * (⟪m, y 2⟫ - _) = 0
    linear_combination h - ⟪m, b⟫ * hs
  · show mu s y 4 * _ + mu s y 0 * (⟪m, y 0⟫ - _) + mu s y 1 * (⟪m, y 1⟫ - _) + mu s y 2 * (⟪m, y 2⟫ - _) + mu s y 3 * (⟪m, y 3⟫ - _) = 0
    linear_combination h - ⟪m, b⟫ * hs

/-- If three coefficients in a row vanish, then all do, and the five corners are coplanar. -/
theorem coplanar_of_zero {r : Fin 5 → Fin n} (hr : Function.Injective r) (ho : HasOutline x u r) {s : ℝ} (hs : Turns x s u r) (i : Fin 5)
    (h2 : mu s (fun i => x (r i)) (i + 2) = 0) (h3 : mu s (fun i => x (r i)) (i + 3) = 0) (h4 : mu s (fun i => x (r i)) (i + 4) = 0) :
    Coplanar ℝ (Set.range fun i => x (r i)) := by
  have h0 : mu s (fun i => x (r i)) i = 0 := by
    obtain ⟨m, -, m2, m3⟩ := ho.2 (i + 1)
    have := mu_side (x := x) (r := r) s m (x (r (i + 1))) i
    simp only [h2, h3, h4, sub_self, inner_zero_right, mul_zero, zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (m3 _ (hr.ne (by simp)) (hr.ne ((by decide : ∀ i : Fin 5, i ≠ i + 1 + 1) i))).ne
  have h1 : mu s (fun i => x (r i)) (i + 1) = 0 := by
    obtain ⟨m, -, m2, m3⟩ := ho.2 (i + 2)
    have := mu_side (x := x) (r := r) s m (x (r (i + 2))) i
    simp only [h0, h2, h3, h4, zero_mul, add_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_right (m3 _ (hr.ne (by simp)) (hr.ne ((by decide : ∀ i : Fin 5, i + 1 ≠ i + 2 + 1) i))).ne
  have all : ∀ j, mu s (fun i => x (r i)) j = 0 := by
    intro j
    have := (by decide : ∀ i j : Fin 5, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4) i j
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  have A012 := areas hr hs 0 1 2 (by decide) (by decide)
  have sne : s ≠ 0 := by rintro rfl; simp at A012
  have v3 : vol (x (r 0)) (x (r 1)) (x (r 2)) (x (r 4)) = 0 := (mul_eq_zero.1 (all 3)).resolve_left sne
  have v4 : vol (x (r 0)) (x (r 1)) (x (r 2)) (x (r 3)) = 0 := (mul_eq_zero.1 (neg_eq_zero.1 (all 4))).resolve_left sne
  let F := x (r 1) - x (r 0)
  let G := x (r 2) - x (r 0)
  let N : ℝ³ := !₂[F 1 * G 2 - F 2 * G 1, F 2 * G 0 - F 0 * G 2, F 0 * G 1 - F 1 * G 0]
  have hN : ∀ w, ⟪N, w⟫ = det3 F G w := fun w => by rw [inner3]; simp [N, det3]
  refine Minimality.coplanar_of_plane (N := N) (c := ⟪N, x (r 0)⟫) (fun h => ?_) ?_
  · have := hN u
    rw [h, inner_zero_left] at this
    rw [show det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u = det3 F G u from rfl, ← this, mul_zero] at A012
    exact lt_irrefl _ A012
  · rintro _ ⟨j, rfl⟩
    rw [← sub_eq_zero, ← inner_sub_right, hN]
    revert j
    refine fin5 ?_ ?_ ?_ v4 v3
    · simp [det3]
    · simp only [F, det3]; ring
    · simp only [G, det3]; ring

theorem _root_.MinimalityExtra.pentagonalOutlineHasNumbering : PentagonalOutlineHasNumbering := by
  intro n x u r hr ho hN
  obtain ⟨s, hs⟩ := turns_of_outline (by decide) hr ho
  set y := fun i => x (r i) with hy
  have C : ∀ i, (0 < mu s y (i + 2) ∨ 0 < mu s y (i + 3) ∨ 0 < mu s y (i + 4)) ∧ (mu s y (i + 2) < 0 ∨ mu s y (i + 3) < 0 ∨ mu s y (i + 4) < 0) := by
    intro i
    obtain ⟨m, -, m2, m3⟩ := ho.2 i
    have e := mu_side (x := x) (r := r) s m (x (r i)) i
    simp only [m2, sub_self, inner_zero_right, mul_zero, zero_add] at e
    have k2 := m3 _ (hr.ne ((by decide : ∀ i : Fin 5, i + 2 ≠ i) i)) (hr.ne ((by decide : ∀ i : Fin 5, i + 2 ≠ i + 1) i))
    have k3 := m3 _ (hr.ne ((by decide : ∀ i : Fin 5, i + 3 ≠ i) i)) (hr.ne ((by decide : ∀ i : Fin 5, i + 3 ≠ i + 1) i))
    have k4 := m3 _ (hr.ne ((by decide : ∀ i : Fin 5, i + 4 ≠ i) i)) (hr.ne ((by decide : ∀ i : Fin 5, i + 4 ≠ i + 1) i))
    have nz := fun h2 h3 h4 => hN (coplanar_of_zero hr ho hs i h2 h3 h4)
    change mu s y (i + 2) * _ + mu s y (i + 3) * _ + mu s y (i + 4) * _ = 0 at e
    change mu s y (i + 2) = 0 → mu s y (i + 3) = 0 → mu s y (i + 4) = 0 → False at nz
    generalize mu s y (i + 2) = a2 at *
    generalize mu s y (i + 3) = a3 at *
    generalize mu s y (i + 4) = a4 at *
    have z : ∀ {a k : ℝ}, k < 0 → a * k = 0 → a = 0 := fun hk h => (mul_eq_zero.1 h).resolve_right hk.ne
    constructor
    · by_contra h; push Not at h
      have t2 := mul_nonneg_of_nonpos_of_nonpos h.1 k2.le
      have t3 := mul_nonneg_of_nonpos_of_nonpos h.2.1 k3.le
      have t4 := mul_nonneg_of_nonpos_of_nonpos h.2.2 k4.le
      exact nz (z k2 (by linarith)) (z k3 (by linarith)) (z k4 (by linarith))
    · by_contra h; push Not at h
      have t2 := mul_nonpos_of_nonneg_of_nonpos h.1 k2.le
      have t3 := mul_nonpos_of_nonneg_of_nonpos h.2.1 k3.le
      have t4 := mul_nonpos_of_nonneg_of_nonpos h.2.2 k4.le
      exact nz (z k2 (by linarith)) (z k3 (by linarith)) (z k4 (by linarith))
  obtain ⟨c, h | h⟩ := sign_pattern (fun i => SignType.sign (mu s y i)) (by simpa only [sign_eq_one_iff, sign_eq_neg_one_iff] using C)
  · simp only [ne_eq, sign_eq_one_iff, sign_eq_neg_one_iff, not_lt] at h
    simp only [← mu_rot] at h
    exact ⟨c, _, .inl rfl, outline_rot ho c, finish (areas (hr.comp (add_right_injective c)) ⟨hs.1, ccw_rot hs.2 c⟩) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  · simp only [ne_eq, sign_eq_one_iff, sign_eq_neg_one_iff, not_lt] at h
    have e : ∀ i, mu s y (c - i) = -mu (-s) (fun j => y (c - j)) i := fun i => by rw [mu_rev, neg_neg]
    simp only [e, neg_nonneg, Left.neg_neg_iff, neg_pos] at h
    refine ⟨c, _, .inr rfl, outline_rev ho c, finish (areas (s := -s) (hr.comp (sub_right_injective (b := c))) ⟨?_, ?_⟩) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
    · rcases hs.1 with h | h
      · exact .inr (by rw [h])
      · exact .inl (by rw [h, neg_neg])
    · rw [neg_smul]; exact ccw_rev hs.2 c

/-! ### Flat outlines -/

/-- In a flat outline a peak is a highest corner. If another corner is as high and is not a neighbor, or if both neighbors are, then all corners have the same height. -/
theorem flat_peak {k : ℕ} (hk : 2 ≤ k) {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) {s : ℝ} (h : Turns x s u r)
    (hF : ∀ i j l m, vol (x (r i)) (x (r j)) (x (r l)) (x (r m)) = 0) {i : Fin (k + 1)} (h1 : ⟪u, x (r (i - 1))⟫ ≤ ⟪u, x (r i)⟫)
    (h2 : ⟪u, x (r (i + 1))⟫ ≤ ⟪u, x (r i)⟫) :
    (∀ j, ⟪u, x (r j)⟫ ≤ ⟪u, x (r i)⟫) ∧
      ((∃ j, j ≠ i ∧ j ≠ i - 1 ∧ j ≠ i + 1 ∧ ⟪u, x (r j)⟫ = ⟪u, x (r i)⟫) ∨ (⟪u, x (r (i - 1))⟫ = ⟪u, x (r i)⟫ ∧ ⟪u, x (r (i + 1))⟫ = ⟪u, x (r i)⟫) →
        ∀ j, ⟪u, x (r j)⟫ = ⟪u, x (r i)⟫) := by
  have a1 : i - 1 ≠ i := fun e => (index_ne hk (i - 1)).1 (by rw [sub_add_cancel]; exact e)
  have a2 : i - 1 ≠ i + 1 := fun e => (index_ne hk (i - 1)).2 (by rw [sub_add_cancel]; exact e)
  have key : ∀ j, j ≠ i → j ≠ i - 1 → j ≠ i + 1 → ∃ P Q T : ℝ, 0 < P ∧ 0 < Q ∧ 0 < T ∧
      P * (⟪u, x (r (i - 1))⟫ - ⟪u, x (r i)⟫) + Q * (⟪u, x (r (i + 1))⟫ - ⟪u, x (r i)⟫) = T * (⟪u, x (r j)⟫ - ⟪u, x (r i)⟫) := by
    intro j j1 j2 j3
    have P := h.2 i (r j) (hr.ne j1) (hr.ne j3)
    have T := h.2 i (r (i - 1)) (hr.ne a1) (hr.ne a2)
    have Q := h.2 (i - 1) (r j) (hr.ne j2) (by rw [sub_add_cancel]; exact hr.ne j1)
    rw [sub_add_cancel, S_cyc] at Q
    refine ⟨_, _, _, P, Q, T, ?_⟩
    have e := congrArg (fun z => ⟪u, z⟫) (lift (x (r i)) (x (r (i + 1))) (x (r j)) (x (r (i - 1))) (s • u))
    simp only [hF, zero_smul, inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right] at e
    simp only [S]
    linarith
  constructor
  · intro j
    by_cases j1 : j = i
    · rw [j1]
    by_cases j2 : j = i - 1
    · rwa [j2]
    by_cases j3 : j = i + 1
    · rwa [j3]
    obtain ⟨P, Q, T, hP, hQ, hT, e⟩ := key j j1 j2 j3
    by_contra h'; push Not at h'
    linarith [mul_pos hT (sub_pos.2 h'), mul_nonneg hP.le (sub_nonneg.2 h1), mul_nonneg hQ.le (sub_nonneg.2 h2)]
  · intro H
    have H' : ⟪u, x (r (i - 1))⟫ = ⟪u, x (r i)⟫ ∧ ⟪u, x (r (i + 1))⟫ = ⟪u, x (r i)⟫ := by
      rcases H with ⟨j, j1, j2, j3, hj⟩ | H
      · obtain ⟨P, Q, T, hP, hQ, hT, e⟩ := key j j1 j2 j3
        rw [hj, sub_self, mul_zero] at e
        constructor
        · by_contra h'
          linarith [mul_pos hP (sub_pos.2 (lt_of_le_of_ne h1 h')), mul_nonneg hQ.le (sub_nonneg.2 h2)]
        · by_contra h'
          linarith [mul_pos hQ (sub_pos.2 (lt_of_le_of_ne h2 h')), mul_nonneg hP.le (sub_nonneg.2 h1)]
      · exact H
    intro j
    by_cases j1 : j = i
    · rw [j1]
    by_cases j2 : j = i - 1
    · rw [j2]; exact H'.1
    by_cases j3 : j = i + 1
    · rw [j3]; exact H'.2
    obtain ⟨P, Q, T, hP, hQ, hT, e⟩ := key j j1 j2 j3
    rw [H'.1, H'.2, sub_self, mul_zero, mul_zero, add_zero] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left hT.ne')

/-- A flat outline that is not level has one hill. -/
theorem flat_not_level {k : ℕ} (hk : 2 ≤ k) {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) {s : ℝ} (h : Turns x s u r)
    (hF : ∀ i j l m, vol (x (r i)) (x (r j)) (x (r l)) (x (r m)) = 0) {a b : Fin (k + 1)} (hab : ⟪u, x (r a)⟫ ≠ ⟪u, x (r b)⟫) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have level : ∀ i, ¬ ∀ j, ⟪u, x (r j)⟫ = ⟪u, x (r i)⟫ := fun i H => hab ((H a).trans (H b).symm)
  obtain ⟨i, -, -, i1, i2⟩ := peak hk hr h hL 0
  obtain ⟨M, N⟩ := flat_peak hk hr h hF i1 i2
  have nb : ∀ j, j ≠ i → ⟪u, x (r (j - 1))⟫ ≤ ⟪u, x (r j)⟫ → ⟪u, x (r (j + 1))⟫ ≤ ⟪u, x (r j)⟫ → ⟪u, x (r j)⟫ = ⟪u, x (r i)⟫ ∧ (j = i - 1 ∨ j = i + 1) := by
    intro j ji j1 j2
    have e := le_antisymm (M j) ((flat_peak hk hr h hF j1 j2).1 i)
    refine ⟨e, ?_⟩
    by_contra H; push Not at H
    exact level i (N (.inl ⟨j, ji, H.1, H.2, e⟩))
  obtain ⟨j, j1, j2, j3, j4⟩ := peak hk hr h hL i
  obtain ⟨l, l1, l2, l3, l4⟩ := peak hk hr h hL (i - 1)
  rw [sub_add_cancel] at l2
  obtain ⟨e, rfl | hj⟩ := nb j j1 j3 j4
  · obtain ⟨e', hl | rfl⟩ := nb l l2 l3 l4
    · exact l1 hl
    · exact level i (N (.inr ⟨e, e'⟩))
  · exact j2 hj

theorem _root_.MinimalityExtra.flatOutlineIsLocallyRupert : FlatOutlineIsLocallyRupert := by
  intro n k x u r hr ho hc
  obtain ⟨N, hN, c, hN'⟩ := Minimality.exists_plane_of_coplanar hc
  have hk : 2 ≤ k + 2 := by omega
  obtain ⟨s, hs⟩ := turns_of_outline (k := k + 2) hk hr ho
  have hF : ∀ i j l m, vol (x (r i)) (x (r j)) (x (r l)) (x (r m)) = 0 := by
    intro i j l m
    have z : ∀ a b, ⟪x (r a) - x (r b), N⟫ = 0 := fun a b => by
      rw [real_inner_comm, inner_sub_right, hN' _ ⟨a, rfl⟩, hN' _ ⟨b, rfl⟩, sub_self]
    have t := det3_eq_zero hN (z j i) (z l i) (z m i)
    simp only [Minimality.det3_expand] at t
    simp only [vol, MinimalityExtra.det3]
    linarith
  by_cases h : ⟪u, x (r 1)⟫ = ⟪u, x (r 0)⟫
  · -- tilt the view
    set d := x (r 1) - x (r 0) with hd
    have d0 : d ≠ 0 := by
      intro h0
      have a1 := (index_ne hk (0 : Fin (k + 2 + 1))).1
      have a2 := (index_ne hk (0 : Fin (k + 2 + 1))).2
      have := hs.2 0 (r (0 + 1 + 1)) (hr.ne a2.symm) (hr.ne (index_ne hk _).1.symm)
      rw [zero_add] at this
      have h0 : x (r 1) - x (r 0) = 0 := h0
      simp only [S] at this
      rw [h0] at this
      simp [det3] at this
    have t : Tendsto (fun t : ℝ => u + t • d) (𝓝[>] 0) (𝓝 u) := by
      have : Continuous fun t : ℝ => u + t • d := by fun_prop
      have := this.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := ((t.eventually (turns_eventually hs)).and self_mem_nhdsWithin).exists
    have h2 : 0 < ε := h2
    refine flat_not_level hk hr h1 hF (a := 1) (b := 0) (sub_ne_zero.1 ?_)
    rw [← inner_sub_right, inner_add_left, real_inner_smul_left, inner_sub_right, h, sub_self, zero_add]
    exact (mul_pos h2 (real_inner_self_pos.2 d0)).ne'
  · exact flat_not_level hk hr hs hF h

end MinimalityExtra.PentagonOutline
