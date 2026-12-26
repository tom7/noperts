module

public import MathlibSubset
public import SeptopertFamilyWithin.Rule
public import SeptopertFamilyWithin.Motion

/-!
# A rule that passes opens the solids

If a rule and the rays of a cone pass the tests, every displacement `x ≠ 0` of the cone that is not longer than 2400 opens all solids of the box, with room for
the terms of higher order (`strong_of_checked`).
-/

@[expose] public section

namespace NearSept.Within
open Minimality NearSept.Cube NearSept.Bound SymOpen DoubleDescription
open scoped RealInnerProductSpace

/-! ## Vectors of integers and of polynomials -/

/-- The value of a vector of polynomials. -/
noncomputable def pv (t : Fin 3 → ℝ) (P : Fin 3 → Pol) : ℝ³ := vec fun i => val t (P i)

theorem vec_crs (u v : Fin 3 → ℝ) : vec (crs u v) = cross (vec u) (vec v) := by
  ext k; fin_cases k <;> simp [vec, crs, cross]

theorem inner_vec (u v : Fin 3 → ℝ) : ⟪vec u, vec v⟫ = dt u v := by
  simp [vec, dt, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem iv_crs (u v : Fin 3 → ℤ) : iv (crs u v) = cross (iv u) (iv v) := by
  rw [iv, iv, iv, ← vec_crs]; congr 1; exact map_crs (Int.castRingHom ℝ) u v

theorem pv_crs (t : Fin 3 → ℝ) (u v : Fin 3 → Pol) : pv t (crs u v) = cross (pv t u) (pv t v) := by
  rw [pv, pv, pv, ← vec_crs]; congr 1; exact map_crs (val t) u v

theorem val_dt (t : Fin 3 → ℝ) (u v : Fin 3 → Pol) : val t (dt u v) = ⟪pv t u, pv t v⟫ := by rw [pv, pv, inner_vec, map_dt]

theorem norm_iv_sq (u : Fin 3 → ℤ) : ‖iv u‖ ^ 2 = (dt u u : ℤ) := by
  rw [← real_inner_self_eq_norm_sq, iv, inner_vec]; exact (map_dt (Int.castRingHom ℝ) u u).symm

theorem norm_iv_le {u : Fin 3 → ℤ} {n : ℕ} (h : dt u u ≤ (n : ℤ) ^ 2) : ‖iv u‖ ≤ n := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [norm_iv_sq]; exact_mod_cast h

theorem pv_C (t : Fin 3 → ℝ) (u : Fin 3 → ℤ) : pv t (fun i => MvPolynomial.C (u i)) = iv u := by
  simp only [pv, iv, val_C]

theorem iv_add (u v : Fin 3 → ℤ) : iv (u + v) = iv u + iv v := by ext k; simp [iv, vec]
theorem iv_sub (u v : Fin 3 → ℤ) : iv (u - v) = iv u - iv v := by ext k; simp [iv, vec]
theorem iv_smul (a : ℤ) (u : Fin 3 → ℤ) : iv (a • u) = (a : ℝ) • iv u := by ext k; simp [iv, vec]

theorem sum_norm_iv {u : Fin 6 → Fin 3 → ℤ} {n : ℕ} (h : ∑ q, dt (u q) (u q) ≤ (n : ℤ) ^ 2) : ∑ q, ‖iv (u q)‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
  simp only [norm_iv_sq]; exact_mod_cast h

/-! ## The map -/

/-- The value of an affine function is close to its constant. -/
theorem af_dev {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (u : Af) : (val t u.pol - zz u.c) ^ 2 ≤ 3 * u.dq := by
  have h : ∀ i, t i ^ 2 ≤ 1 := fun i => (sq_le_one_iff_abs_le_one _).mpr (ht i)
  rw [Af.pol, val_aff, Af.dq, show (zz u.c + zz u.x * t 0 + zz u.y * t 1 + zz u.z * t 2 - zz u.c : ℝ) = zz u.x * t 0 + zz u.y * t 1 + zz u.z * t 2 by ring]
  push_cast
  have m : ∀ (a : ℝ) i, (a * t i) ^ 2 ≤ a ^ 2 := fun a i => by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (h i)
  nlinarith [m (zz u.x) 0, m (zz u.y) 1, m (zz u.z) 2, sq_nonneg (zz u.x * t 0 - zz u.y * t 1 : ℝ), sq_nonneg (zz u.y * t 1 - zz u.z * t 2 : ℝ),
    sq_nonneg (zz u.x * t 0 - zz u.z * t 2 : ℝ)]

theorem dev_sq {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (a b c : Af) :
    ‖pv t ![a.pol, b.pol, c.pol] - iv ![zz a.c, zz b.c, zz c.c]‖ ^ 2 ≤ 3 * (a.dq + b.dq + c.dq : ℤ) := by
  have e : pv t ![a.pol, b.pol, c.pol] - iv ![zz a.c, zz b.c, zz c.c] = vec ![val t a.pol - zz a.c, val t b.pol - zz b.c, val t c.pol - zz c.c] := by
    ext k; fin_cases k <;> simp [pv, iv, vec]
  rw [e, ← real_inner_self_eq_norm_sq, inner_vec]
  have h1 := af_dev ht a; have h2 := af_dev ht b; have h3 := af_dev ht c
  simp only [dt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linarith

/-- A combination of the six deviations. -/
theorem norm_dev_le {u : Fin 6 → ℝ³} {d : Fin 6 → ℤ} {n : ℕ} (h : ∀ q, ‖u q‖ ^ 2 ≤ 3 * (d q : ℝ)) (hn : (∑ q, d q) * 3 ≤ (n : ℤ) ^ 2) (x : Fin 6 → ℝ) :
    ‖∑ q, x q • u q‖ ≤ n * ln x := by
  refine norm_comb_le x (Nat.cast_nonneg n) ((Finset.sum_le_sum fun q _ => h q).trans ?_)
  rw [← Finset.mul_sum]
  have : (((∑ q, d q) * 3 : ℤ) : ℝ) ≤ ((n : ℤ) ^ 2 : ℤ) := by exact_mod_cast hn
  push_cast at this ⊢
  linarith

/-- The displacement of a vertex. -/
theorem oddD_eq (x : Fin 6 → ℝ) (c : Fin 7) : oddD (velA x) (velB x) c = ∑ q, x q • iv (mv q c) := by
  ext k
  rw [Fin.sum_univ_six]
  fin_cases c <;> fin_cases k <;> simp [oddD, velA, velB, iv, vec, mv]

/-! ## Rows -/

section
variable (M : Mem) (w : Fin 3 → ℤ) (N : ℕ) (m : Fin 6 → Mo) (t : Fin 3 → ℝ) (x : Fin 6 → ℝ)

/-- `N` times the angular velocity. -/
noncomputable def Om : ℝ³ := ∑ q, x q • pv t (om m q)
/-- `N` times the velocity. -/
noncomputable def Ta : ℝ³ := ∑ q, x q • (2 ^ 27 : ℝ) • pv t (ta m q)

theorem pv_edg (a b : ℕ) : pv t (edg M a b) = M.pt t (fin7 b) - M.pt t (fin7 a) := by
  ext i; simp [pv, vec, edg, val_ver]

theorem val_ori (s : Tr) : val t (ori M w s) = det3 (M.pt t (fin7 s.b) - M.pt t (fin7 s.a)) (M.pt t (fin7 s.c) - M.pt t (fin7 s.a)) (iv w) := by
  rw [ori, val_dt, nrm, pv_crs, pv_C, pv_edg, pv_edg, det3_eq_right]

theorem val_rowP (q : Fin 6) (s : Tr) : val t (rowP M w N m q s) = det3 (M.pt t (fin7 s.b) - M.pt t (fin7 s.a))
    ((N : ℝ) • iv (mv q s.c) + cross (pv t (om m q)) (M.pt t (fin7 s.c)) + (2 ^ 27 : ℝ) • pv t (ta m q)) (iv w) := by
  have hn : pv t (nrm M w s) = cross (iv w) (M.pt t (fin7 s.b) - M.pt t (fin7 s.a)) := by rw [nrm, pv_crs, pv_C, pv_edg]
  have hv : pv t (ver M (fin7 s.c)) = M.pt t (fin7 s.c) := by ext i; exact val_ver M t _ i
  have e1 : pv t (fun i => MvPolynomial.C (N : ℤ) * (one * one) * nrm M w s i) = (N : ℝ) • pv t (nrm M w s) := by
    ext i; simp [pv, vec, val_one]
  have e2 : pv t (traP M w s) = (2 ^ 27 : ℝ) • pv t (nrm M w s) := by
    ext i; simp only [pv, vec, traP, map_mul, val_one, val_C]; norm_num
  rw [rowP, map_add, map_add, disP, val_dt, val_dt, val_dt, e1, e2, pv_C, rotP, pv_crs, hv, hn, det3_eq_right]
  generalize cross (iv w) _ = n
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

/-- The sum of the rows is the velocity of the corner, times `N`. -/
theorem sum_rowP (s : Tr) (hs : s.c < 7) : ∑ q, x q * val t (rowP M w N m q s) = det3 (M.pt t (fin7 s.b) - M.pt t (fin7 s.a))
    ((N : ℝ) • oddD (velA x) (velB x) (fin7 s.c) + cross (Om m t x) (M.pt t (fin7 s.c)) + Ta m t x) (iv w) := by
  have e : (N : ℝ) • oddD (velA x) (velB x) (fin7 s.c) + cross (Om m t x) (M.pt t (fin7 s.c)) + Ta m t x =
      ∑ q, x q • ((N : ℝ) • iv (mv q s.c) + cross (pv t (om m q)) (M.pt t (fin7 s.c)) + (2 ^ 27 : ℝ) • pv t (ta m q)) := by
    rw [oddD_eq, fin7_val hs, Om, Ta]
    simp only [Fin.sum_univ_six]
    ext k; fin_cases k <;> simp [cross] <;> ring
  rw [e, det3_eq_right, inner_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [val_rowP, det3_eq_right, inner_smul_right]
end

/-! ## The cone -/

theorem vec_crd (r : Ra) (q : Fin 6) : (rv r).vec q = crd r q := by fin_cases q <;> rfl

/-- An inequality for a linear form and the sum of the absolute values holds on a cone if it holds for the rays. -/
theorem hull_le {l : List Ra} {κ : ℝ} {f : Fin 6 → ℝ} (hκ : 0 ≤ κ) {K : List V6} (hG : ∀ r ∈ l, GR K r) (h : ∀ r ∈ l, κ * r.s ≤ ∑ q : Fin 6, (crd r q : ℝ) * f q)
    {x : Fin 6 → ℝ} (hx : Hull (vecs l) x) : κ * ∑ q, |x q| ≤ ∑ q, x q * f q := by
  induction hx with
  | zero => simp
  | @add c _ x hc hr _ ih =>
    obtain ⟨r, hr, rfl⟩ := hr
    have h1 : ∑ q : Fin 6, |(crd r q : ℝ)| ≤ r.s := by
      have := (hG r hr).s
      rw [Fin.sum_univ_six]; exact_mod_cast this
    have h2 : ∑ q, |(c • (rv r).vec + x) q| ≤ c * r.s + ∑ q, |x q| := by
      calc _ ≤ ∑ q : Fin 6, (c * |(crd r q : ℝ)| + |x q|) := Finset.sum_le_sum fun q _ => by
            rw [Pi.add_apply, Pi.smul_apply, vec_crd, smul_eq_mul]
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hc])
        _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; exact add_le_add_left (mul_le_mul_of_nonneg_left h1 hc) _
    have h3 : ∑ q, (c • (rv r).vec + x) q * f q = c * ∑ q : Fin 6, (crd r q : ℝ) * f q + ∑ q, x q * f q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by rw [Pi.add_apply, Pi.smul_apply, vec_crd, smul_eq_mul]; ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h2 hκ
    have h5 := mul_le_mul_of_nonneg_left (h r hr) hc
    linarith

/-! ## The theorem -/

theorem fin7_coe (c : Fin 7) : fin7 c = c := by simp [fin7]

section
variable {M : Mem} {w : Fin 3 → ℤ} {N : ℕ} {m : Fin 6 → Mo} {C : List KHold} {s o₀ o' u' : ℕ} {S : ℕ → ℕ} {κ : Tr → ℕ} {R : Rows}
  (hM : SmallM M) (H : Checked M w N m C s o₀ o' u' S κ R) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1)
include H

theorem Checked.norm_w : 9950 ≤ ‖iv w‖ ∧ ‖iv w‖ ≤ 10050 := by
  have h1 : ((9950 ^ 2 : ℤ) : ℝ) ≤ ‖iv w‖ ^ 2 := by rw [norm_iv_sq]; exact_mod_cast H.length.1
  exact ⟨le_of_sq_le_sq (by exact_mod_cast h1) (norm_nonneg _), norm_iv_le (n := 10050) (by exact_mod_cast H.length.2)⟩

/-- The angular velocity in the center of the box. -/
theorem Checked.norm_rot₀ (x : Fin 6 → ℝ) : ‖∑ q, x q • iv (omC m q)‖ ≤ o₀ * ln x := norm_comb_le x (Nat.cast_nonneg _) (sum_norm_iv H.rot₀)

include ht in
theorem Checked.norm_rot' (x : Fin 6 → ℝ) : ‖Om m t x - ∑ q, x q • iv (omC m q)‖ ≤ o' * ln x := by
  rw [Om, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  exact norm_dev_le (fun q => dev_sq ht _ _ _) H.rot' x

include ht in
theorem Checked.norm_rot (x : Fin 6 → ℝ) : ‖Om m t x‖ ≤ (o₀ + o') * ln x := by
  have h := norm_add_le (∑ q, x q • iv (omC m q)) (Om m t x - ∑ q, x q • iv (omC m q))
  rw [add_sub_cancel] at h
  linarith [H.norm_rot₀ x, H.norm_rot' ht x]

include ht in
theorem Checked.norm_tra' (x : Fin 6 → ℝ) : ‖Ta m t x - ∑ q, x q • (2 ^ 27 : ℝ) • iv (taC m q)‖ ≤ (u' * 2 ^ 27 : ℝ) * ln x := by
  have e : Ta m t x - ∑ q, x q • (2 ^ 27 : ℝ) • iv (taC m q) = (2 ^ 27 : ℝ) • ∑ q, x q • (pv t (ta m q) - iv (taC m q)) := by
    rw [Ta, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => by module
  have h := norm_dev_le (fun q => dev_sq ht (m q).u (m q).v (m q).w) H.tra' x
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc _ ≤ (2 ^ 27 : ℝ) * (u' * ln x) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

include hM ht in
/-- The velocity of a vertex in the picture. -/
theorem Checked.norm_vel (x : Fin 6 → ℝ) (c : Fin 7) :
    ‖cross (iv w) ((N : ℝ) • oddD (velA x) (velB x) c + cross (Om m t x) (M.pt t c) + Ta m t x)‖ ≤ S c * ln x := by
  obtain ⟨v, hv, hS⟩ := H.speed c
  have h0 : ‖cross (iv w) ((N : ℝ) • oddD (velA x) (velB x) c + cross (∑ q, x q • iv (omC m q)) (iv (cen M c)) + ∑ q, x q • (2 ^ 27 : ℝ) • iv (taC m q))‖ ≤
      v * ln x := by
    have e : cross (iv w) ((N : ℝ) • oddD (velA x) (velB x) c + cross (∑ q, x q • iv (omC m q)) (iv (cen M c)) + ∑ q, x q • (2 ^ 27 : ℝ) • iv (taC m q)) =
        ∑ q, x q • iv (velC M w N m q c) := by
      simp only [velC, iv_crs, iv_add, iv_smul, oddD_eq, Fin.sum_univ_six]
      push_cast
      ext k; fin_cases k <;> simp [cross] <;> ring
    rw [e]
    exact norm_comb_le x (Nat.cast_nonneg _) (sum_norm_iv hv)
  refine (speed_le H.norm_w.2 (norm_pt hM ht c) (norm_pt_sub hM ht c) (H.norm_rot₀ x) (H.norm_rot' ht x) (H.norm_tra' ht x) h0).trans_eq ?_
  rw [hS]; push_cast; ring

include hM ht in
theorem Checked.stays {r : Tr} (hr : r ∈ lefts C 0) : Stays (M.pt t) (iv w) s (fin7 r.c) (fin7 r.a) (fin7 r.b) := by
  have h := H.left r hr t ht
  rw [val_ori] at h
  have hd : ∀ a b, ‖cross (iv w) (M.pt t b - M.pt t a)‖ ≤ 10050 * 280000000 := fun a b =>
    (norm_cross_le _ _).trans (mul_le_mul H.norm_w.2 ((norm_sub_le _ _).trans (by linarith [norm_pt hM ht a, norm_pt hM ht b])) (norm_nonneg _) (by norm_num))
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (hd (fin7 r.a) (fin7 r.b)) (hd (fin7 r.a) (fin7 r.c))) (mul_nonneg zero_le_two hs)
  have h2 := mul_le_mul_of_nonneg_left H.norm_w.2 (sq_nonneg (2 * (s : ℝ)))
  unfold Stays
  nlinarith

include hM ht in
/-- **Soundness of the tests of a rule and of the rays.** -/
theorem strong_of_checked {K : List V6} {l : List Ra} (hG : ∀ r ∈ l, GR K r) (hl : leaf R l = true) {x : Fin 6 → ℝ} (h0 : x ≠ 0) (hx : Hull (vecs l) x)
    (hn : ln x ≤ 2400) : Strong 800 (M.pt t) x := by
  have hN : (0 : ℝ) < N := by exact_mod_cast H.N_pos
  obtain ⟨w1, w2⟩ := H.norm_w
  have hw : 0 < ‖iv w‖ := by linarith
  have hr := ln_nonneg x
  have hl0 : 0 < ∑ q, |x q| := by
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h0
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨q, Finset.mem_univ _, abs_pos.mpr hq⟩
  let W : ℝ³ := (N : ℝ)⁻¹ • Om m t x
  let T : ℝ³ := (N : ℝ)⁻¹ • Ta m t x
  have hV : ∀ c, (N : ℝ) • vl (M.pt t) x W T c = (N : ℝ) • oddD (velA x) (velB x) c + cross (Om m t x) (M.pt t c) + Ta m t x := fun c => by
    simp only [vl, W, T, cross_smul_left', smul_add, smul_inv_smul₀ hN.ne']
  have hW : (N : ℝ) * ‖W‖ ≤ (o₀ + o') * ln x := by
    rw [show (N : ℝ) * ‖W‖ = ‖Om m t x‖ by simp only [W]; rw [norm_smul, norm_inv, Real.norm_natCast, mul_inv_cancel_left₀ hN.ne']]
    exact H.norm_rot ht x
  have hv : ∀ c : Fin 7, (N : ℝ) * ‖cross (iv w) (vl (M.pt t) x W T c)‖ ≤ S c * ln x := fun c => by
    have e : (N : ℝ) * ‖cross (iv w) (vl (M.pt t) x W T c)‖ = ‖cross (iv w) ((N : ℝ) • vl (M.pt t) x W T c)‖ := by
      rw [cross_smul_right, norm_smul, Real.norm_natCast]
    rw [e, hV]
    exact H.norm_vel hM ht x c
  have gain : ∀ r ∈ moves C 0, Gain (iv w) 803 s ‖W‖ (M.pt t (fin7 r.b) - M.pt t (fin7 r.a)) (vl (M.pt t) x W T (fin7 r.c)) := fun r hr' => by
    have hc := (moves_ok H.out r hr').1
    obtain ⟨v, hv', hk⟩ := H.side r hr'
    have k1 := hull_le (Nat.cast_nonneg (κ r)) hG (fun ρ hρ => leaf_spec hM H.view (by rw [Nat.abs_cast]; exact_mod_cast H.N_le) H.small H.κ_le H.means hG hl ρ hρ r hr' t ht) hx
    rw [show ∑ q, x q * val t (rowP M w (N : ℤ) m q r) = _ from sum_rowP M w N m t x r hc, ← hV, det3_eq_right, inner_smul_right, ← det3_eq_right] at k1
    refine gain_of hN (Nat.cast_nonneg s) (by positivity) (Nat.cast_nonneg (S r.c)) hl0 (ln_le_sum x) hW (by have := hv (fin7 r.c); rwa [fin7_val hc] at this) ?_ k1
    have e1 : ‖cross (iv w) (M.pt t (fin7 r.b) - M.pt t (fin7 r.a))‖ ≤ v + 10050 * 4600000 := by
      have a1 := norm_iv_le hv'
      rw [iv_crs, iv_sub] at a1
      have a2 : ‖(M.pt t (fin7 r.b) - iv (cen M (fin7 r.b))) - (M.pt t (fin7 r.a) - iv (cen M (fin7 r.a)))‖ ≤ 4600000 :=
        (norm_sub_le _ _).trans (by linarith [norm_pt_sub hM ht (fin7 r.b), norm_pt_sub hM ht (fin7 r.a)])
      have a3 := (norm_cross_le (iv w) _).trans (mul_le_mul w2 a2 (norm_nonneg _) (by norm_num))
      have a4 := norm_add_le (cross (iv w) (iv (cen M (fin7 r.b)) - iv (cen M (fin7 r.a))))
        (cross (iv w) ((M.pt t (fin7 r.b) - iv (cen M (fin7 r.b))) - (M.pt t (fin7 r.a) - iv (cen M (fin7 r.a)))))
      rw [← cross_add_right] at a4
      rw [show iv (cen M (fin7 r.b)) - iv (cen M (fin7 r.a)) + ((M.pt t (fin7 r.b) - iv (cen M (fin7 r.b))) - (M.pt t (fin7 r.a) - iv (cen M (fin7 r.a)))) =
        M.pt t (fin7 r.b) - M.pt t (fin7 r.a) by abel] at a4
      linarith
    have e2 := mul_le_mul_of_nonneg_left (add_le_add e1 (mul_le_mul_of_nonneg_left w2 (Nat.cast_nonneg (α := ℝ) s))) (show (0 : ℝ) ≤ (o₀ + o') * 803 by positivity)
    rw [hk]; push_cast
    linarith
  refine ⟨iv w, W, T, fun c => (catch7 C c).hold, s, hw, ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have h1 := hW.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    have h2 : ((o₀ : ℝ) + o') * (2400 * 2048) ≤ N := by exact_mod_cast H.slow
    refine le_of_mul_le_mul_left (h1.trans ?_) hN
    linarith
  · have h1 := (hv c).trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
    have h2 : (S c : ℝ) * 1200 ≤ (s - 1607) * (N * 9950) := by
      have a := H.drift c
      have b := Nat.lt_div_mul_add (a := S c * 1200) (Nat.mul_pos H.N_pos (show 0 < 9950 by norm_num))
      have d : S c * 1200 + 1607 * (N * 9950) ≤ s * (N * 9950) := by nlinarith
      have d' : ((S c * 1200 + 1607 * (N * 9950) : ℕ) : ℝ) ≤ (s * (N * 9950) : ℕ) := by exact_mod_cast d
      push_cast at d'; linarith
    have h3 : (0 : ℝ) ≤ s - 1607 := by
      have : 1608 ≤ s := (Nat.le_add_left _ _).trans (H.drift c)
      have : (1608 : ℝ) ≤ s := by exact_mod_cast this
      linarith
    have h4 := mul_le_mul_of_nonneg_left w1 (mul_nonneg h3 hN.le)
    refine le_of_mul_le_mul_left (h1.trans ?_) hN
    norm_num; linarith
  · have h := left_mem H.out c
    simp only
    generalize catch7 C c = k at h
    cases k with
    | inner a b d =>
      simp only [leftsAt, List.forall_mem_cons] at h
      have := fun r hr => H.stays hM ht (r := r) hr
      have a1 := this _ h.1; have a2 := this _ h.2.1; have a3 := this _ h.2.2.1; have a4 := this _ h.2.2.2.1
      simp only [fin7_coe] at a1 a2 a3 a4
      exact ⟨a1, a2, a3, a4⟩
    | corner a b =>
      have a1 := H.stays hM ht (h _ (List.mem_singleton_self _))
      simp only [fin7_coe] at a1
      exact a1
  · have h := move_mem H.out c
    rw [show (800 : ℝ) + 3 = 803 by norm_num]
    simp only
    generalize catch7 C c = k at h
    cases k with
    | inner a b d => trivial
    | corner a b =>
      simp only [movesAt, List.forall_mem_cons] at h
      have a1 := gain _ h.1; have a2 := gain _ h.2.1
      simp only [fin7_coe] at a1 a2
      exact ⟨a1, a2⟩
end

end NearSept.Within
