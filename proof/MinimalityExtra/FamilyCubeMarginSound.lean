module

public import MathlibSubset
public import MinimalityExtra.FamilyCubeSound
public import MinimalityExtra.FamilyCubeMargin
public import MinimalityExtra.PassageBound

/-!
# The checker for displacements of a given size is correct

`Strong e K x`: the odd displacement `x` of the solid `K` has a view and a motion with all bounds that `Bound.isRupert_of_bounds`
needs, for displacements that move no vertex by more than `e`.  `Strong.of_check`: this holds for all `x` of length at most `3 e` in the
cone, if the tree passes `checkSize`.  All conditions on the motion say that a convex function of degree 1 is negative, so they hold for
sums of motions (`Serves.add`), and it is enough to test the rays of the cone.
-/

@[expose] public section

namespace NearSept.Cube
open Minimality SymOpen SymReq DoubleDescription NearSept.Bound

/-! ## Lengths -/

theorem le_rootUp (n : ℕ) : n ≤ rootUp n * rootUp n := by
  unfold rootUp
  extract_lets s
  split
  · assumption
  · nlinarith

theorem rootUp_pos (n : ℕ) : 0 < rootUp n := by
  unfold rootUp
  extract_lets s
  have hs : 0 < s := Nat.succ_pos _
  split
  · exact hs
  · next h => nlinarith

theorem rootDown_le (n : ℕ) : rootDown n * rootDown n ≤ n := by
  unfold rootDown
  extract_lets s
  split
  · assumption
  · simp

theorem norm_le_len3 (x y z : ℤ) : ‖(!₂[(x : ℝ), (y : ℝ), (z : ℝ)] : ℝ³)‖ ≤ len3 x y z := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  have h := le_rootUp (x * x + y * y + z * z).toNat
  have h1 : ((x * x + y * y + z * z).toNat : ℤ) = x * x + y * y + z * z :=
    Int.toNat_of_nonneg (by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z])
  have h2 : (x * x + y * y + z * z : ℤ) ≤ len3 x y z * len3 x y z := by
    rw [← h1]; exact_mod_cast h
  have h3 : ((x * x + y * y + z * z : ℤ) : ℝ) ≤ ((len3 x y z * len3 x y z : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  simp [Fin.sum_univ_three]
  nlinarith

theorem L3.norm_at_le (u : L3) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : ‖u.at t‖ ≤ u.len := by
  have e : u.at t = !₂[(u.x.p : ℝ), (u.y.p : ℝ), (u.z.p : ℝ)] + t 0 • !₂[(u.x.q : ℝ), (u.y.q : ℝ), (u.z.q : ℝ)] +
      t 1 • !₂[(u.x.r : ℝ), (u.y.r : ℝ), (u.z.r : ℝ)] + t 2 • !₂[(u.x.s : ℝ), (u.y.s : ℝ), (u.z.s : ℝ)] := by
    ext k; fin_cases k <;> simp [L3.at, L4.ev] <;> ring
  have h : ∀ (i : Fin 3) (v : ℝ³) (n : ℕ), ‖v‖ ≤ n → ‖t i • v‖ ≤ n := fun i v n hv => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht i)).trans hv
  rw [e, L3.len]
  push_cast
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_le_len3 _ _ _) (h _ _ _ (norm_le_len3 _ _ _)))) (h _ _ _ (norm_le_len3 _ _ _)))) (h _ _ _ (norm_le_len3 _ _ _)))

theorem I3.norm_sq (w : I3) : ‖w.real‖ ^ 2 = ((w.x * w.x + w.y * w.y + w.z * w.z).toNat : ℝ) := by
  have h1 : ((w.x * w.x + w.y * w.y + w.z * w.z).toNat : ℤ) = w.x * w.x + w.y * w.y + w.z * w.z :=
    Int.toNat_of_nonneg (by nlinarith [mul_self_nonneg w.x, mul_self_nonneg w.y, mul_self_nonneg w.z])
  have h2 : ((w.x * w.x + w.y * w.y + w.z * w.z).toNat : ℝ) = ((w.x * w.x + w.y * w.y + w.z * w.z : ℤ) : ℝ) := by
    exact_mod_cast congrArg (Int.cast (R := ℝ)) h1
  rw [h2, EuclideanSpace.norm_sq_eq]
  simp [I3.real, Fin.sum_univ_three]; ring

theorem Q10.low_le (u : Q10) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : (u.low : ℝ) ≤ u.ev t := by
  have h2 : ∀ i j, |t i * t j| ≤ 1 := fun i j => by
    rw [abs_mul]; nlinarith [ht i, ht j, abs_nonneg (t i), abs_nonneg (t j)]
  unfold low ev
  simp only [Int.cast_sub, Int.cast_add]
  linarith [neg_natAbs_le u.q (ht 0), neg_natAbs_le u.r (ht 1), neg_natAbs_le u.s (ht 2), min_zero_le u.qq (ht 0),
    min_zero_le u.rr (ht 1), min_zero_le u.ss (ht 2), neg_natAbs_le u.qr (h2 0 1), neg_natAbs_le u.qs (h2 0 2),
    neg_natAbs_le u.rs (h2 1 2)]

theorem I3.cross_at (w : I3) (v : L3) (t : Fin 3 → ℝ) : (w.cross v).at t = Minimality.cross w.real (v.at t) := by
  ext k; fin_cases k <;> simp [I3.cross, L3.at, L4.comb, L4.ev, I3.real, Minimality.cross] <;> ring

theorem side_at (M : Mem) (w : I3) (a b : Fin 7) (t : Fin 3 → ℝ) :
    (side M w a b).at t = Minimality.cross w.real (M.pt t b - M.pt t a) := by
  rw [← edge_at, ← I3.cross_at]; rfl

/-- The form is at most its length times the length of the vector. -/
theorem V6.form_le (h : V6) (x : Fin 6 → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≤ q ^ 2) : h.form x ≤ h.len * q := by
  have h0 : ((h.dot h).toNat : ℤ) = h.dot h := Int.toNat_of_nonneg (by
    unfold dot
    nlinarith [mul_self_nonneg h.a, mul_self_nonneg h.b, mul_self_nonneg h.c, mul_self_nonneg h.d, mul_self_nonneg h.e,
      mul_self_nonneg h.f])
  have h1 : h.dot h ≤ (h.len : ℤ) * h.len := by
    rw [← h0]; exact_mod_cast le_rootUp (h.dot h).toNat
  have h2 : (h.a * h.a + h.b * h.b + h.c * h.c + h.d * h.d + h.e * h.e + h.f * h.f : ℝ) ≤ h.len * h.len := by
    have : ((h.dot h : ℤ) : ℝ) ≤ ((h.len * h.len : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [dot] using this
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [form_apply, mul_pow]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (![h.a, h.b, h.c, h.d, h.e, h.f] : Fin 6 → ℝ) x
  simp only [Fin.sum_univ_six] at cs
  simp at cs
  refine cs.trans ?_
  have h3 : (h.a ^ 2 + h.b ^ 2 + h.c ^ 2 + h.d ^ 2 + h.e ^ 2 + h.f ^ 2 : ℝ) ≤ h.len ^ 2 := by nlinarith
  exact mul_le_mul h3 hx (by positivity) (by positivity)

/-! ## One motion -/

/-- The first-order velocity of the vertex `c`. -/
noncomputable def vl (K : Fin 7 → ℝ³) (x : Fin 6 → ℝ) (W T : ℝ³) (c : Fin 7) : ℝ³ :=
  oddD (velA x) (velB x) c + Minimality.cross W (K c) + T

theorem vel_at (M : Mem) (t : Fin 3 → ℝ) (r : V6) (m : Motion) (c : Fin 7) : (vel M r m c).at t =
    vl (M.pt t) ((m.q : ℝ) • r.vec) !₂[(m.o₀ : ℝ), (m.o₁ : ℝ), (m.o₂ : ℝ)] !₂[(m.t₀ : ℝ), (m.t₁ : ℝ), (m.t₂ : ℝ)] c := by
  rw [M.pt_eq]
  ext k
  fin_cases c <;> fin_cases k <;>
    simp [vl, vel, disp, L3.at, L4.addc, L4.comb, L4.ev, Mem.x, oddD, velA, velB, V6.vec, fam, Minimality.cross] <;> ring

theorem vl_add (K : Fin 7 → ℝ³) (x y : Fin 6 → ℝ) (W W' T T' : ℝ³) (c : Fin 7) :
    vl K (x + y) (W + W') (T + T') c = vl K x W T c + vl K y W' T' c := by
  ext k
  fin_cases c <;> fin_cases k <;> simp [vl, oddD, velA, velB, Minimality.cross] <;> ring

theorem vl_smul (K : Fin 7 → ℝ³) (x : Fin 6 → ℝ) (W T : ℝ³) (a : ℝ) (c : Fin 7) :
    vl K (a • x) (a • W) (a • T) c = a • vl K x W T c := by
  ext k
  fin_cases c <;> fin_cases k <;> simp [vl, oddD, velA, velB, Minimality.cross] <;> ring

theorem _root_.NearSept.Bound.Gain.add {w f V V' : ℝ³} {z s r r' r'' : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (hr : r'' ≤ r + r')
    (h : Gain w z s r f V) (h' : Gain w z s r' f V') : Gain w z s r'' f (V + V') := by
  unfold Gain at *
  have e : det3 f (V + V') w = det3 f V w + det3 f V' w := by
    simp [det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have h1 : 0 ≤ z * (‖Minimality.cross w f‖ + s * ‖w‖) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hr h1
  have h3 : s * ‖Minimality.cross w (V + V')‖ ≤ s * (‖Minimality.cross w V‖ + ‖Minimality.cross w V'‖) := by
    rw [cross_add_right]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hs
  rw [e]
  linarith

theorem _root_.NearSept.Bound.Gain.smul {w f V : ℝ³} {z s r a : ℝ} (ha : 0 < a) (h : Gain w z s r f V) :
    Gain w z s (a * r) f (a • V) := by
  unfold Gain at *
  have e : det3 f (a • V) w = a * det3 f V w := by
    simp [det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [e, cross_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  linarith [mul_lt_mul_of_pos_left h ha]

/-- The motion `(W, T)` serves the displacement `x`.  The bounds are relative to the linear form `h`. -/
structure Serves (K : Fin 7 → ℝ³) (w : ℝ³) (C : Fin 7 → Hold) (z s P l : ℝ) (h : V6) (x : Fin 6 → ℝ) (W T : ℝ³) : Prop where
  slow : 2048 * ‖W‖ * P ≤ h.form x
  drift : ∀ c, ‖Minimality.cross w (vl K x W T c)‖ * P ≤ (s - 2 * z - 1) * (2 * l) * h.form x
  gains : ∀ c, Gains K w z s ‖W‖ (vl K x W T c) c (C c)

section
variable {K : Fin 7 → ℝ³} {w : ℝ³} {C : Fin 7 → Hold} {z s P l : ℝ} {h : V6} {x y : Fin 6 → ℝ} {W W' T T' : ℝ³}

theorem Serves.add (hz : 0 ≤ z) (hs : 0 ≤ s) (hP : 0 ≤ P) (H : Serves K w C z s P l h x W T) (H' : Serves K w C z s P l h y W' T') :
    Serves K w C z s P l h (x + y) (W + W') (T + T') := by
  refine ⟨?_, fun c => ?_, fun c => ?_⟩
  · rw [map_add]
    have := mul_le_mul_of_nonneg_right (norm_add_le W W') hP
    linarith [H.slow, H'.slow]
  · rw [map_add, vl_add, cross_add_right]
    have := mul_le_mul_of_nonneg_right (norm_add_le (Minimality.cross w (vl K x W T c)) (Minimality.cross w (vl K y W' T' c))) hP
    linarith [H.drift c, H'.drift c]
  · have h1 := H.gains c
    have h2 := H'.gains c
    rw [vl_add]
    cases hc : C c with
    | inner a b d => trivial
    | corner a b =>
      rw [hc] at h1 h2
      exact ⟨h1.1.add hz hs (norm_add_le _ _) h2.1, h1.2.add hz hs (norm_add_le _ _) h2.2⟩

theorem Serves.smul {a : ℝ} (ha : 0 < a) (H : Serves K w C z s P l h x W T) : Serves K w C z s P l h (a • x) (a • W) (a • T) := by
  have na : ∀ v : ℝ³, ‖a • v‖ = a * ‖v‖ := fun v => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  refine ⟨?_, fun c => ?_, fun c => ?_⟩
  · rw [map_smul, na, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left H.slow ha.le]
  · rw [map_smul, vl_smul, cross_smul_right, na, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (H.drift c) ha.le]
  · have h1 := H.gains c
    rw [vl_smul, na]
    cases hc : C c with
    | inner a b d => trivial
    | corner a b =>
      rw [hc] at h1
      exact ⟨h1.1.smul ha, h1.2.smul ha⟩

theorem serves_of_hull (hz : 0 ≤ z) (hs : 0 ≤ s) (hP : 0 ≤ P) {S : Set (Fin 6 → ℝ)}
    (hS : ∀ x ∈ S, ∃ W T, Serves K w C z s P l h x W T) (hx : Hull S x) : x = 0 ∨ ∃ W T, Serves K w C z s P l h x W T := by
  induction hx with
  | zero => exact .inl rfl
  | @add c r x hc hr hx ih =>
    rcases hc.eq_or_lt with rfl | hc
    · simpa using ih
    right
    obtain ⟨W, T, H⟩ := hS r hr
    rcases ih with rfl | ⟨W', T', H'⟩
    · exact ⟨_, _, by simpa using H.smul hc⟩
    · exact ⟨_, _, (H.smul hc).add hz hs hP H'⟩
end

/-! ## The leaves -/

/-- The displacement `x` has a view and a motion with the bounds that `Bound.isRupert_of_bounds` needs. -/
def Strong (e : ℝ) (K : Fin 7 → ℝ³) (x : Fin 6 → ℝ) : Prop :=
  ∃ (w W T : ℝ³) (C : Fin 7 → Hold) (s : ℝ), 0 < ‖w‖ ∧ ‖W‖ ≤ 1 / 2048 ∧
    (∀ c, ‖Minimality.cross w (vl K x W T c)‖ ≤ 2 * (s - 2 * (e + 3) - 1) * ‖w‖) ∧ (∀ c, Holds K w s c (C c)) ∧
    ∀ c, Gains K w (e + 3) s ‖W‖ (vl K x W T c) c (C c)

/-- All displacements in a half space that move no vertex by more than `e` have such a view and such a motion. -/
def HalfStrong (e : ℕ) (K : Fin 7 → ℝ³) : Prop := ∃ u : V6, ∀ x : Fin 6 → ℝ, x ≠ 0 → 0 ≤ u.form x →
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≤ (3 * e : ℝ) ^ 2 → Strong e K x

theorem stays_sound {M : Mem} {w : I3} {S : Sizes} {c a b : Fin 7} {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (hn : ‖w.real‖ ≤ S.n)
    (h : stays M w S c a b = true) : Stays (M.pt t) w.real S.b c a b := by
  simp only [stays, decide_eq_true_eq] at h
  have h1 : ((2 * S.b * ((side M w a b).len + (side M w a c).len) + 2 * S.b * (2 * S.b) * S.n : ℕ) : ℝ) <
      ((side M w a b).dot (edge M a c)).low := by exact_mod_cast h
  have h2 := Q10.low_le ((side M w a b).dot (edge M a c)) ht
  rw [side_ev, edge_at] at h2
  have h3 := L3.norm_at_le (side M w a b) ht
  have h4 := L3.norm_at_le (side M w a c) ht
  rw [side_at] at h3 h4
  unfold Stays
  push_cast at h1
  have hb : (0 : ℝ) ≤ 2 * S.b := by positivity
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hb
  have h6 := mul_le_mul_of_nonneg_left hn (mul_nonneg hb hb)
  linarith

theorem holds_sound {M : Mem} {w : I3} {S : Sizes} {c : Fin 7} {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (hn : ‖w.real‖ ≤ S.n) :
    ∀ {C : Hold}, C.stable M w S c = true → Holds (M.pt t) w.real S.b c C
  | .inner a b d, H => by
    simp only [Hold.stable, Bool.and_eq_true] at H
    exact ⟨stays_sound ht hn H.1.1.1, stays_sound ht hn H.1.1.2, stays_sound ht hn H.1.2, stays_sound ht hn H.2⟩
  | .corner a b, H => stays_sound ht hn H

theorem norm_le_len_div (m : Motion) : 1024 * ‖(!₂[(m.o₀ : ℝ), (m.o₁ : ℝ), (m.o₂ : ℝ)] : ℝ³)‖ ≤
    len3 (1024 * m.o₀) (1024 * m.o₁) (1024 * m.o₂) := by
  have h := norm_le_len3 (1024 * m.o₀) (1024 * m.o₁) (1024 * m.o₂)
  have e : (!₂[((1024 * m.o₀ : ℤ) : ℝ), ((1024 * m.o₁ : ℤ) : ℝ), ((1024 * m.o₂ : ℤ) : ℝ)] : ℝ³) =
      (1024 : ℝ) • !₂[(m.o₀ : ℝ), (m.o₁ : ℝ), (m.o₂ : ℝ)] := by
    ext k; fin_cases k <;> simp
  rwa [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h

theorem gain_sound {M : Mem} {w : I3} {S : Sizes} {r : V6} {m : Motion} {c a b : Fin 7} {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1)
    (hn : ‖w.real‖ ≤ S.n)
    (h : gain S (side M w a b) (vel M r m c) (len3 (1024 * m.o₀) (1024 * m.o₁) (1024 * m.o₂)) (w.cross (vel M r m c)).len = true) :
    Gain w.real (S.e + 3) S.b ‖(!₂[(m.o₀ : ℝ), (m.o₁ : ℝ), (m.o₂ : ℝ)] : ℝ³)‖ (M.pt t b - M.pt t a) ((vel M r m c).at t) := by
  simp only [gain, decide_eq_true_eq] at h
  set o := len3 (1024 * m.o₀) (1024 * m.o₁) (1024 * m.o₂)
  have h1 : (((S.e + 3) * o * ((side M w a b).len + S.b * S.n) + 1024 * S.b * (w.cross (vel M r m c)).len : ℕ) : ℝ) <
      1024 * ((side M w a b).dot (vel M r m c)).low := by exact_mod_cast h
  have h2 := Q10.low_le ((side M w a b).dot (vel M r m c)) ht
  rw [side_ev] at h2
  have h3 := L3.norm_at_le (side M w a b) ht
  rw [side_at] at h3
  have h4 := L3.norm_at_le (w.cross (vel M r m c)) ht
  rw [I3.cross_at] at h4
  have h5 := norm_le_len_div m
  unfold Gain
  push_cast at h1
  have hb : (0 : ℝ) ≤ S.b := Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_left h4 hb
  have h7 := add_le_add h3 (mul_le_mul_of_nonneg_left hn hb)
  have h8 := mul_le_mul h5 h7 (by positivity) (Nat.cast_nonneg _)
  have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ S.e + 3 by positivity)
  linarith

theorem Strong.of_leaf {e : ℕ} (he : 0 < e) {M : Mem} {w : I3} {C : List Hold} {L : List Motion} {K : List V6} {R : List Ray}
    (h : checkSize e M (.leaf w C L) (.dd K R) = true) (hG : GoodD K R) {x : Fin 6 → ℝ} (h0 : x ≠ 0)
    (hx : ∀ h ∈ K, 0 ≤ h.form x) (hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≤ (3 * e : ℝ) ^ 2)
    {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : Strong e (M.pt t) x := by
  simp only [checkSize, Bool.and_eq_true, beq_iff_eq, leafOK] at h
  obtain ⟨hl, h⟩ := h
  set S := sizes e M w R L with hS
  have Se : S.e = e := rfl
  have Sb : S.b = 2 * (e + 3) + 1 + (S.b - 2 * (S.e + 3) - 1) := by
    have : 2 * (e + 3) + 1 ≤ S.b := Nat.le_add_right _ _
    omega
  have SP : S.P = 3 * e * S.h.len := rfl
  have Sn : ‖w.real‖ ≤ S.n := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    rw [I3.norm_sq, pow_two]
    exact_mod_cast le_rootUp _
  have Sl : (S.l : ℝ) ≤ ‖w.real‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [I3.norm_sq, pow_two]
    exact_mod_cast rootDown_le _
  clear_value S
  simp only [decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hl0, hst⟩, hr⟩ := h
  have hw : 0 < ‖w.real‖ := lt_of_lt_of_le (by exact_mod_cast hl0) Sl
  have hP : (0 : ℝ) < S.P := by
    rw [SP]; have := rootUp_pos (S.h.dot S.h).toNat
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by norm_num) he) this
  have Sb' : (S.b : ℝ) - 2 * ((e : ℝ) + 3) - 1 = ((S.b - 2 * (S.e + 3) - 1 : ℕ) : ℝ) := by
    have : (S.b : ℝ) = ((2 * (e + 3) + 1 + (S.b - 2 * (S.e + 3) - 1) : ℕ) : ℝ) := by exact_mod_cast Sb
    rw [this]; push_cast; ring
  let C' : Fin 7 → Hold := fun c => (C[c.val]?).getD (.inner 0 0 0)
  have key := serves_of_hull (K := M.pt t) (w := w.real) (C := C') (z := (e : ℝ) + 3) (s := S.b) (P := S.P) (l := S.l) (h := S.h)
    (S := rays R) (x := x) (by positivity) (by positivity) hP.le (by
    rintro _ ⟨r, hr', rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'
    have hi' : i < L.length := by omega
    have hm : (R[i], L[i]) ∈ R.zip L := List.mem_iff_getElem.mpr ⟨i, by simp [hi, hi'], by simp⟩
    have h1 := hr _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, slow] at h1
    obtain ⟨⟨hq, h2, h3⟩, h4⟩ := h1
    have hq' : (0 : ℝ) < L[i].q := by exact_mod_cast hq
    have H : Serves (M.pt t) w.real C' ((e : ℝ) + 3) S.b S.P S.l S.h ((L[i].q : ℝ) • R[i].v.vec)
        !₂[(L[i].o₀ : ℝ), (L[i].o₁ : ℝ), (L[i].o₂ : ℝ)] !₂[(L[i].t₀ : ℝ), (L[i].t₁ : ℝ), (L[i].t₂ : ℝ)] := by
      refine ⟨?_, fun c => ?_, fun c => ?_⟩
      · rw [map_smul, V6.form_vec, smul_eq_mul]
        have h5 : ((2 * len3 (1024 * L[i].o₀) (1024 * L[i].o₁) (1024 * L[i].o₂) * S.P : ℕ) : ℝ) ≤
          ((L[i].q * S.h.dot R[i].v : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h5
        linarith [mul_le_mul_of_nonneg_right (norm_le_len_div L[i]) hP.le]
      · rw [map_smul, V6.form_vec, smul_eq_mul, Sb', ← vel_at, ← I3.cross_at]
        have h5 := h3 c (List.mem_finRange _)
        have h6 : (((w.cross (vel M R[i].v L[i] c)).len * S.P : ℕ) : ℝ) ≤
          (((S.b - 2 * (S.e + 3) - 1 : ℕ) * (2 * S.l) * (L[i].q * S.h.dot R[i].v) : ℤ) : ℝ) := by exact_mod_cast h5
        push_cast at h6 ⊢
        exact (mul_le_mul_of_nonneg_right (L3.norm_at_le _ ht) hP.le).trans h6
      · rw [← vel_at]
        have h5 := h4 c (List.mem_finRange _)
        simp only [C']
        rcases hs : C[c.val]? with _ | k
        · simp [hs] at h5
        · simp only [hs] at h5
          rw [Option.getD_some]
          cases k with
          | inner a b d => trivial
          | corner a b =>
            simp only [Hold.gains, Bool.and_eq_true] at h5
            have a1 := gain_sound ht Sn h5.1
            have a2 := gain_sound ht Sn h5.2
            rw [Se] at a1 a2
            exact ⟨a1, a2⟩
    have := H.smul (inv_pos.mpr hq')
    rw [smul_smul, inv_mul_cancel₀ hq'.ne', one_smul] at this
    exact ⟨_, _, this⟩) (hG.gen.hull x (sat_forms.mpr hx))
  obtain ⟨W, T, H⟩ := key.resolve_left h0
  have hf : S.h.form x ≤ S.P := by
    have := V6.form_le S.h x (q := 3 * e) (by positivity) hn
    rw [SP]; push_cast; linarith
  refine ⟨w.real, W, T, C', S.b, hw, ?_, fun c => ?_, fun c => ?_, H.gains⟩
  · have := H.slow.trans hf
    have h2 : 2048 * ‖W‖ ≤ 1 := le_of_mul_le_mul_right (by linarith) hP
    linarith
  · have hB : (0 : ℝ) ≤ S.b - 2 * ((e : ℝ) + 3) - 1 := by rw [Sb']; positivity
    have h1 := (H.drift c).trans (mul_le_mul_of_nonneg_left hf (by positivity))
    have h2 := le_of_mul_le_mul_right h1 hP
    have h3 := mul_le_mul_of_nonneg_left Sl hB
    linarith
  · have h1 := hst c (List.mem_finRange _)
    simp only [C']
    rcases hs : C[c.val]? with _ | k
    · simp [hs] at h1
    · simp only [hs] at h1
      exact holds_sound ht Sn h1

/-- **Soundness.** -/
theorem Strong.of_check {e : ℕ} (he : 0 < e) {M : Mem} {x : Fin 6 → ℝ} (h0 : x ≠ 0)
    (hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≤ (3 * e : ℝ) ^ 2) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    ∀ {T : FTree} {S : St}, checkSize e M T S = true → S.Good → S.Has x → Strong e (M.pt t) x
  | .empty, .dd K R, h, hG, hx => by
    simp only [checkSize, List.isEmpty_iff] at h
    subst h
    obtain ⟨r, ⟨s, hs, -⟩, -⟩ := (hG.gen.hull x (sat_forms.mpr hx)).exists_ne_zero h0
    exact absurd hs List.not_mem_nil
  | .empty, .rows _, h, _, _ => by simp [checkSize] at h
  | .leaf .., .dd _ _, h, hG, hx => Strong.of_leaf he h hG h0 hx hn ht
  | .leaf .., .rows _, h, _, _ => by simp [checkSize] at h
  | .cut u s s', S, h, hG, hx => by
    simp only [checkSize, Bool.and_eq_true] at h
    rcases le_total 0 (u.form x) with hu | hu
    · obtain ⟨h1, h2⟩ := clip_spec hG u
      exact Strong.of_check he h0 hn ht h.2 h1 (h2 x hx hu)
    · obtain ⟨h1, h2⟩ := clip_spec hG u.neg
      exact Strong.of_check he h0 hn ht h.1 h1 (h2 x hx (by rw [V6.form_neg]; linarith))

theorem Strong.of_cubeSizeOK {e : ℕ} (he : 0 < e) {c : I3} {u : V6} {T : FTree} (h : cubeSizeOK e c u T = true) {x : Fin 6 → ℝ}
    (h0 : x ≠ 0) (hu : 0 ≤ u.form x) (hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≤ (3 * e : ℝ) ^ 2)
    {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : Strong e ((member c).pt t) x := by
  obtain ⟨h1, h2⟩ := clip_spec (S := .rows []) trivial u
  exact Strong.of_check he h0 hn ht h h1 (h2 x (fun _ h => absurd h List.not_mem_nil) hu)

end NearSept.Cube
