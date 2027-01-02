module

public import MinimalityExtra.TenOpenCases.Uniqueness

/-!
# The case of the low tip contains a solid with only global passages

`sept` is the example of `Strict7SeptHasOnlyGlobalPassages`. In the normal form it has all properties of `OpenCaseLowTip`, but it is not locally Rupert. So the list of facts in this case is consistent,
and a proof of the case needs a large motion.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.CappedOctahedronCases

open MinimalityExtra
open MinimalityExtra.TipPiercing (pts image_pts Shape)
open MinimalityExtra.OnlyGlobalCapped (sept septZ sept_eq)

/-! ## The solid with only global passages -/

/-- The solid `sept` in any position and size. -/
def Copy (U : Finset ℝ³) : Prop := ∃ (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (r : ℝ) (v : ℝ³), r ≠ 0 ∧ U = univ.image fun i => v + r • Φ (sept i)

def dotZ (a b c : Fin 7) : ℤ := (septZ a 0 - septZ b 0) * (septZ c 0 - septZ b 0) + (septZ a 1 - septZ b 1) * (septZ c 1 - septZ b 1) + (septZ a 2 - septZ b 2) * (septZ c 2 - septZ b 2)

theorem inner_sept (a b c : Fin 7) : ⟪sept a - sept b, sept c - sept b⟫ = (dotZ a b c : ℝ) / 1000 ^ 2 := by
  rw [SameShadow.inner_eq_coords]
  simp only [PiLp.sub_apply, sept_eq, dotZ]
  push_cast; ring

variable {U : Finset ℝ³}

theorem Copy.inner (h : Copy U) : ∃ (r : ℝ) (y : Fin 7 → ℝ³), r ≠ 0 ∧ (∀ u ∈ U, ∃ i, u = y i) ∧ ∀ a b c, ⟪y a - y b, y c - y b⟫ = r * dotZ a b c := by
  obtain ⟨Φ, r, v, hr, rfl⟩ := h
  refine ⟨r ^ 2 / 1000 ^ 2, fun i => v + r • Φ (sept i), by positivity, fun u hu => ?_, fun a b c => ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_image.1 hu; exact ⟨i, hi.symm⟩
  · have e : ∀ a b, v + r • Φ (sept a) - (v + r • Φ (sept b)) = r • Φ (sept a - sept b) := fun a b => by rw [map_sub, smul_sub]; abel
    simp only [e, real_inner_smul_left, real_inner_smul_right, Φ.inner_map_map, inner_sept]; ring

theorem copy_card (h : Copy U) : U.card = 7 := by
  obtain ⟨Φ, r, v, hr, rfl⟩ := h
  rw [card_image_of_injective]
  · simp
  · intro i j h
    have h2 : sept i = sept j := Φ.injective (smul_right_injective _ hr (add_left_cancel h))
    have : ∀ i j : Fin 7, i ≠ j → septZ i ≠ septZ j := by decide +kernel
    by_contra hij
    refine this i j hij (funext fun k => ?_)
    have := congrArg (fun y : ℝ³ => y k) h2
    simp only [sept_eq] at this
    exact_mod_cast (div_left_inj₀ (by norm_num : (1000 : ℝ) ≠ 0)).1 this

theorem injective_of_image (h : Copy U) {x : Fin 7 → ℝ³} (e : univ.image x = U) : Function.Injective x := by
  subst e
  exact fun a b hab => Finset.card_image_iff.1 ((copy_card h).trans (by simp)) (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) hab

theorem not_near (h : Copy U) : ¬ IsNearTheSeptopertFamily U := by
  rintro ⟨a, p, q, H, -, w, e, hw⟩
  have hinj := injective_of_image h e
  obtain ⟨r, y, hr, m, ey⟩ := h.inner
  obtain ⟨i, hi⟩ := m (w 0) (e ▸ mem_image_of_mem w (mem_univ _))
  obtain ⟨j, hj⟩ := m (w 1) (e ▸ mem_image_of_mem w (mem_univ _))
  obtain ⟨k, hk⟩ := m (w 2) (e ▸ mem_image_of_mem w (mem_univ _))
  have nij : i ≠ j := fun h => absurd (hinj (hi.trans (h ▸ hj.symm))) (by decide)
  have njk : j ≠ k := fun h => absurd (hinj (hj.trans (h ▸ hk.symm))) (by decide)
  have nik : i ≠ k := fun h => absurd (hinj (hi.trans (h ▸ hk.symm))) (by decide)
  have sym : ∀ π : Equiv.Perm (Fin 3), dist (p (π 0)) (p (π 1)) = dist (p 0) (p 1) := fun π => by
    obtain ⟨g, -, hg⟩ := H.symmetry π
    rw [← (hg 0).1, ← (hg 1).1, g.dist_map]
  have s1 : dist (p 1) (p 2) = dist (p 0) (p 1) := sym (finRotate 3)
  have s2 : dist (p 0) (p 2) = dist (p 0) (p 1) := sym (Equiv.swap 1 2)
  have b0 : dist (w 0) (p 0) ≤ _ := (dist_eq_norm _ _).trans_le (hw 0)
  have b1 : dist (w 1) (p 1) ≤ _ := (dist_eq_norm _ _).trans_le (hw 1)
  have b2 : dist (w 2) (p 2) ≤ _ := (dist_eq_norm _ _).trans_le (hw 2)
  generalize hd : dist (p 0) (p 1) = d at s1 s2 b0 b1 b2
  have near : ∀ {a b a' b' : ℝ³}, dist a a' ≤ 1 / 2000000 * d → dist b b' ≤ 1 / 2000000 * d → dist a' b' = d → |dist a b - d| ≤ 1 / 1000000 * d := fun {a b a' b'} h1 h2 h3 => by
    have t1 := dist_triangle4 a a' b' b
    have t2 := dist_triangle4 a' a b b'
    rw [dist_comm b' b] at t1
    rw [dist_comm a' a] at t2
    rw [abs_le]; constructor <;> linarith
  have sq : ∀ {a b : ℝ³}, |dist a b - d| ≤ 1 / 1000000 * d → |⟪a - b, a - b⟫ - d ^ 2| ≤ 3 / 1000000 * d ^ 2 := fun {a b} h => by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
    have h' := abs_le.1 h
    have d0 : 0 ≤ d := by linarith [abs_nonneg (dist a b - d)]
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg d0 d0]
  have d0 : 0 < d := by
    have : 0 < dist (w 0) (w 1) := dist_pos.2 (hinj.ne (by decide))
    have := abs_le.1 (near b0 b1 hd)
    linarith
  have q1 := abs_le.1 (sq (near b0 b1 hd))
  have q2 := abs_le.1 (sq (near b1 b2 s1))
  have q3 := abs_le.1 (sq (near b0 b2 s2))
  rw [hi, hj, ey] at q1
  rw [hj, hk, ey] at q2
  rw [hi, hk, ey] at q3
  have key : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → 0 < dotZ i j i ∧ (dotZ i j i < 10000 * |dotZ i j i - dotZ j k j| ∨ dotZ i j i < 10000 * |dotZ i j i - dotZ i k i|) := by decide +kernel
  obtain ⟨k0, k1⟩ := key i j k nij njk nik
  have D := pow_pos d0 2
  have k0' : (0 : ℝ) < dotZ i j i := by exact_mod_cast k0
  have r0 : 0 < r := by
    by_contra! h
    nlinarith [mul_nonneg (neg_nonneg.2 h) k0'.le]
  have fin : ∀ E : ℤ, -(3 / 1000000 * d ^ 2) ≤ r * E - d ^ 2 ∧ r * E - d ^ 2 ≤ 3 / 1000000 * d ^ 2 → dotZ i j i < 10000 * |dotZ i j i - E| → False := fun E q k1 => by
    have k2 : (dotZ i j i : ℝ) < 10000 * |(dotZ i j i : ℝ) - E| := by exact_mod_cast k1
    have k3 := mul_lt_mul_of_pos_left k2 r0
    rcases abs_cases ((dotZ i j i : ℝ) - E) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at k3 <;> linarith [q.1, q.2, q1.1, q1.2]
  exact k1.elim (fin _ q2) (fin _ q3)

/-! ## The normal form of this solid -/

noncomputable def septP : Fin 3 → ℝ³ := ![!₂[-419 / 1000, 801 / 1000, 803 / 1000], !₂[791 / 1000, -408 / 1000, 804 / 1000], !₂[792 / 1000, 797 / 1000, -405 / 1000]]
noncomputable def septQ : Fin 3 → Fin 3 → ℝ := ![![491053471 / 1731621224, 1379132235 / 1731621224, 1372694925 / 1731621224], ![1374507169 / 1731621224, 497285237 / 1731621224, 1360876331 / 1731621224],
  ![680934555 / 865810612, 680185243 / 865810612, 250470177 / 865810612]]
noncomputable def septN : Fin 3 → Fin 3 → ℝ := ![![1, 187277711 / 925251857, 174365588 / 925251857], ![32054551 / 156254564, 1, 28657143 / 156254564], ![192199933 / 953692112, 179768647 / 953692112, 1]]
noncomputable def septC : Fin 3 → ℝ := ![491053471 / 1511259407, 497285237 / 1501047513, 83490059 / 248593121]

theorem sept_chart : Chart septP septQ septN septC := by
  refine ⟨?_, ?_⟩
  · have : MinimalityExtra.det3 (septP 0) (septP 1) (septP 2) ≠ 0 := by rw [det3_same, Minimality.det3_expand]; norm_num [septP, Matrix.cons_val]
    convert ParallelTriangles.linearIndependent_of_det3 this using 1
    ext1 i; fin_cases i <;> rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Fin.forall_fin_succ, Fin.sum_univ_three, septQ, septN, septC, IsEmpty.forall_iff]
    all_goals norm_num [Matrix.cons_val, Fin.ext_iff]

noncomputable abbrev septV : Finset ℝ³ := tipAndTwoTriangles septP septQ

theorem septV_eq : septV = univ.image fun i => -sept 6 + sept i := by
  rw [septV, ← image_pts]
  refine image_congr fun i _ => ?_
  fin_cases i <;> ext k <;> fin_cases k <;> simp [pts, septP, septQ, sept, Fin.sum_univ_three] <;> norm_num

theorem sept_eq_translate : univ.image sept = septV.image fun y => sept 6 + y := by
  rw [septV_eq, image_image]; exact image_congr fun i _ => (add_neg_cancel_left _ _).symm

theorem copy_septV : Copy septV := ⟨LinearIsometryEquiv.refl ℝ ℝ³, 1, -sept 6, one_ne_zero, by rw [septV_eq]; simp⟩


theorem all_three {Q : Fin 3 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) : ∀ l, Q l := by
  intro l; fin_cases l <;> assumption

/-- Bounds for the coordinates of the tip of `sept` from the right-angled point. -/
theorem sept_tip {P : Fin 3 → ℝ³} {t : Fin 3 → ℝ} (H : RightAngledPoint septP septQ P t) :
    (‖P 0‖ ^ 2 = 1468938 / 1000000 ∧ ‖P 1‖ ^ 2 = 1456844 / 1000000 ∧ ‖P 2‖ ^ 2 = 1456863 / 1000000) ∧ (236 / 100000 ≤ t 0 ∧ t 0 ≤ 256 / 100000) ∧ (626 / 100000 ≤ t 1 ∧ t 1 ≤ 646 / 100000) ∧ (1041 / 100000 ≤ t 2 ∧ t 2 ≤ 1061 / 100000) := by
  have r01 := H.right 0 1 (by decide)
  have r02 := H.right 0 2 (by decide)
  have r12 := H.right 1 2 (by decide)
  have r10 := H.right 1 0 (by decide)
  have r20 := H.right 2 0 (by decide)
  have r21 := H.right 2 1 (by decide)
  have dif : ∀ a b, septP a - septP b = P a - P b := fun a b => by rw [H.edge, H.edge]; abel
  have w : ∀ a b c, ⟪P b, P c⟫ = 0 → ⟪P b, P a⟫ = 0 → ⟪P a, P c⟫ = 0 → ‖P a‖ ^ 2 = ⟪septP b - septP a, septP c - septP a⟫ := fun a b c h1 h2 h3 => by
    rw [dif, dif, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, real_inner_self_eq_norm_sq]; ring
  have W0 := w 0 1 2 r12 r10 r02
  have W1 := w 1 0 2 r02 r01 r12
  have W2 := w 2 0 1 r01 r02 r21
  have a : ∀ a b, a ≠ b → ⟪septP a, septP b⟫ = ‖P 0‖ ^ 2 * t 0 ^ 2 + ‖P 1‖ ^ 2 * t 1 ^ 2 + ‖P 2‖ ^ 2 * t 2 ^ 2 - ‖P a‖ ^ 2 * t a - ‖P b‖ ^ 2 * t b := fun a b hab => by
    rw [H.edge a, H.edge b]
    simp only [Fin.sum_univ_three, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ← real_inner_self_eq_norm_sq]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r01, r02, r12, r10, r20, r21]; ring)
  have a01 := a 0 1 (by decide)
  have a02 := a 0 2 (by decide)
  have a12 := a 1 2 (by decide)
  rw [SameShadow.inner_eq_coords] at W0 W1 W2 a01 a02 a12
  norm_num [septP, Matrix.cons_val] at W0 W1 W2 a01 a02 a12
  have hs := H.side
  rw [Fin.sum_univ_three] at hs
  rw [W0, W1, W2] at a01 a02 a12
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 734469 / 500000 * t 0 ^ 2 + 364211 / 250000 * t 1 ^ 2 + 1456863 / 1000000 * t 2 ^ 2 := ⟨_, rfl⟩
  rw [← hQ] at a01 a02 a12
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have t0 : t 0 = (6967 / 1000000 + Q) / 2 / (734469 / 500000) := by linarith
  have t1 : t 1 = (18283 / 1000000 + Q) / 2 / (364211 / 250000) := by linarith
  have t2 : t 2 = (30365 / 1000000 + Q) / 2 / (1456863 / 1000000) := by linarith
  have Q1 : Q ≤ 97 / 100 := by linarith
  have Q2 : Q ≤ 5 / 10000 := by
    rw [t0, t1, t2] at hQ
    nlinarith
  refine ⟨⟨by rw [W0]; norm_num, by rw [W1]; norm_num, W2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Rational bounds for the coordinates from the right-angled point, and for the quotients of the lengths. -/
def lo : Fin 3 → Fin 3 → ℚ := ![![2813 / 10000, 7907 / 10000, 7834 / 10000], ![7915 / 10000, 2815 / 10000, 7766 / 10000], ![7842 / 10000, 7800 / 10000, 2801 / 10000]]
def hi : Fin 3 → Fin 3 → ℚ := ![![2816 / 10000, 7911 / 10000, 7837 / 10000], ![7918 / 10000, 2818 / 10000, 7769 / 10000], ![7845 / 10000, 7803 / 10000, 2804 / 10000]]
def quo : Fin 3 → Fin 3 → ℚ := ![![1, 2, 2], ![9958 / 10000, 1, 99999 / 100000], ![9958 / 10000, 2, 1]]

theorem no_exchange_table : ∀ (π : Equiv.Perm (Fin 3)) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → quo (π i) i ≤ 1 → quo (π k) k ≤ 1 → (π i ≠ i ∨ π k ≠ k) →
    1 ≤ quo (π i) i * lo (π j) (π i) + quo (π k) k * lo (π j) (π k) ∧
    (hi j k * (1 - quo (π i) i * lo (π j) (π i)) ≤ (1 - hi j i) * (quo (π k) k * lo (π j) (π k)) ∨ hi j i * (1 - quo (π k) k * lo (π j) (π k)) ≤ (1 - hi j k) * (quo (π i) i * lo (π j) (π i))) := by decide +kernel

theorem quo_pos : ∀ a b, 0 < quo a b := by decide +kernel
theorem lo_pos : ∀ a b, 0 < lo a b := by decide +kernel
theorem hi_lt : ∀ a b, hi a b < 1 := by decide +kernel

theorem sept_low {P : Fin 3 → ℝ³} {t : Fin 3 → ℝ} (H : RightAngledPoint septP septQ P t) : ∀ i m, (lo i m : ℝ) ≤ coordinateFromRightAngles septQ t i m ∧ coordinateFromRightAngles septQ t i m ≤ hi i m := by
  obtain ⟨-, ⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ := sept_tip H
  intro i m
  fin_cases i <;> fin_cases m <;> norm_num [coordinateFromRightAngles, septQ, lo, hi, Fin.sum_univ_three, Matrix.cons_val] <;> constructor <;> linarith

theorem sept_quo {P : Fin 3 → ℝ³} {t : Fin 3 → ℝ} (H : RightAngledPoint septP septQ P t) : (∀ l, 0 < ‖P l‖) ∧ ∀ a b, ‖P a‖ ≤ ‖P b‖ → (quo a b : ℝ) ≤ ‖P a‖ / ‖P b‖ ∧ quo a b ≤ 1 := by
  obtain ⟨⟨W0, W1, W2⟩, -⟩ := sept_tip H
  have np : ∀ l r, 0 < r → ‖P l‖ ^ 2 = r → 0 < ‖P l‖ := fun l r hr h => (norm_nonneg _).lt_of_ne fun h0 => by
    rw [← h0, zero_pow two_ne_zero] at h; exact hr.ne h
  have pos : ∀ l, 0 < ‖P l‖ := all_three (np 0 _ (by norm_num) W0) (np 1 _ (by norm_num) W1) (np 2 _ (by norm_num) W2)
  refine ⟨pos, fun a b hab => ?_⟩
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
  have key : (quo a b : ℝ) ^ 2 * ‖P b‖ ^ 2 ≤ ‖P a‖ ^ 2 ∧ quo a b ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, W0, W1, W2] at h2 ⊢ <;> first | (norm_num at h2; done) | norm_num [quo, Matrix.cons_val]
  refine ⟨?_, key.2⟩
  rw [le_div_iff₀ (pos b)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow]; exact key.1

theorem sept_no_exchange {P : Fin 3 → ℝ³} {t : Fin 3 → ℝ} (H : RightAngledPoint septP septQ P t) : ¬ ExchangeOfAxesApplies (fun l => ‖P l‖) (coordinateFromRightAngles septQ t) := by
  rintro ⟨π, i, j, k, hij, hjk, hik, l1, l2, l3, h⟩
  obtain ⟨-, hq⟩ := sept_quo H
  have hl := sept_low H
  obtain ⟨x1, x2⟩ := hq _ _ l1
  obtain ⟨z1, z2⟩ := hq _ _ l2
  obtain ⟨T1, T2⟩ := no_exchange_table π i j k hij hjk hik x2 z2 (l3.imp (fun h e => h (by rw [e])) fun h e => h (by rw [e]))
  beta_reduce at h
  have X := mul_le_mul x1 (hl (π j) (π i)).1 (Rat.cast_nonneg.2 (lo_pos _ _).le) (le_trans (Rat.cast_nonneg.2 (quo_pos _ _).le) x1)
  have Z := mul_le_mul z1 (hl (π j) (π k)).1 (Rat.cast_nonneg.2 (lo_pos _ _).le) (le_trans (Rat.cast_nonneg.2 (quo_pos _ _).le) z1)
  generalize ‖P (π i)‖ / ‖P i‖ * coordinateFromRightAngles septQ t (π j) (π i) = x at *
  generalize ‖P (π k)‖ / ‖P k‖ * coordinateFromRightAngles septQ t (π j) (π k) = z at *
  have T1' : (1 : ℝ) ≤ quo (π i) i * lo (π j) (π i) + quo (π k) k * lo (π j) (π k) := by exact_mod_cast T1
  rcases h with h | ⟨-, h1, h2⟩
  · linarith
  have p1 : (0 : ℝ) < quo (π i) i * lo (π j) (π i) := by exact_mod_cast mul_pos (quo_pos (π i) i) (lo_pos (π j) (π i))
  have p2 : (0 : ℝ) < quo (π k) k * lo (π j) (π k) := by exact_mod_cast mul_pos (quo_pos (π k) k) (lo_pos (π j) (π k))
  obtain ⟨u1, u2⟩ := hl j i
  obtain ⟨v1, v2⟩ := hl j k
  have m1 : (0 : ℝ) < 1 - hi j i := by have := hi_lt j i; exact_mod_cast sub_pos.2 this
  have m2 : (0 : ℝ) < 1 - hi j k := by have := hi_lt j k; exact_mod_cast sub_pos.2 this
  have o1 : (0 : ℝ) < lo j i := Rat.cast_pos.2 (lo_pos _ _)
  have o2 : (0 : ℝ) < lo j k := Rat.cast_pos.2 (lo_pos _ _)
  generalize coordinateFromRightAngles septQ t j i = u at *
  generalize coordinateFromRightAngles septQ t j k = v at *
  -- `v (1 - x) > (1 - u) z` and `u (1 - z) > (1 - v) x`
  have g1 : (1 - u) * z < v * (1 - x) := by linarith
  have g2 : (1 - v) * x < u * (1 - z) := by linarith
  rcases T2 with T | T
  · have T' : (hi j k : ℝ) * (1 - quo (π i) i * lo (π j) (π i)) ≤ (1 - hi j i) * (quo (π k) k * lo (π j) (π k)) := by exact_mod_cast T
    have s1 := mul_le_mul (sub_le_sub_left u2 1) Z p2.le (by linarith)
    have x0 : 0 < 1 - x := by
      by_contra! k0
      linarith [mul_nonneg (by linarith : 0 ≤ v) (neg_nonneg.2 k0), mul_pos (by linarith : 0 < 1 - u) (p2.trans_le Z)]
    have s2 := mul_le_mul v2 (sub_le_sub_left X 1) x0.le (by linarith)
    linarith
  · have T' : (hi j i : ℝ) * (1 - quo (π k) k * lo (π j) (π k)) ≤ (1 - hi j k) * (quo (π i) i * lo (π j) (π i)) := by exact_mod_cast T
    have s1 := mul_le_mul (sub_le_sub_left v2 1) X p1.le (by linarith)
    have z0 : 0 < 1 - z := by
      by_contra! k0
      linarith [mul_nonneg (by linarith : 0 ≤ u) (neg_nonneg.2 k0), mul_pos (by linarith : 0 < 1 - v) (p1.trans_le X)]
    have s2 := mul_le_mul u2 (sub_le_sub_left Z 1) z0.le (by linarith)
    linarith

theorem sept_positive : Positive septN := by
  intro i l h
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [septN, Matrix.cons_val]

theorem sept_edge (l : Fin 3) : 14 / 10 ≤ ‖septP l‖ ^ 2 ∧ ‖septP l‖ ^ 2 ≤ 15 / 10 := by
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases l <;> norm_num [septP, Fin.sum_univ_three, Matrix.cons_val]

theorem sept_side (a b : Fin 3) : (a ≠ b → 28 / 10 ≤ ‖septP a - septP b‖ ^ 2) ∧ ‖septP a - septP b‖ ^ 2 ≤ 30 / 10 := by
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases a <;> fin_cases b <;> norm_num [septP, Fin.sum_univ_three, Matrix.cons_val]

/-- The lengths of the solid are comparable. -/
theorem sept_comparable : ComparableLengths septP := by
  refine ⟨fun a b => ?_, fun a b c d h => ?_, fun a b => ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; linarith [(sept_edge a).2, (sept_edge b).1]
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; linarith [(sept_side c d).2, (sept_side a b).1 h]
  · have h := norm_sub_sq_real (septP a) (septP b)
    have n : 1 ≤ ‖septP a‖ * ‖septP b‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow]; nlinarith [(sept_edge a).1, (sept_edge b).1]
    linarith [(sept_side a b).2, (sept_edge a).1, (sept_edge b).1]

/-- The solid `sept` has only global passages. -/
theorem septV_facts : IsCappedOctahedron septV ∧ ¬ IsSimilarToAThreefoldSolid septV ∧ IsRupert septV ∧ ¬ IsLocallyRupert septV := by
  obtain ⟨ε, hε, h⟩ := onlyGlobalCappedOctahedraNotThreefold
  obtain ⟨h1, h2, h3, h4⟩ := h sept fun i => by rw [sub_self, norm_zero]; exact hε
  rw [sept_eq_translate] at h1 h2 h3 h4
  exact ⟨isCappedOctahedron_translate _ h1, fun k => h2 (threefold_translate _ k), Minimality.isRupert_of_isRupert_image_add _ _ h3, fun k => h4 (isLocallyRupert_image_add _ _ k)⟩

/-- **The example satisfies all assumptions of `OpenCaseLowTip`.** -/
theorem _root_.MinimalityExtra.lowTipNeedsGlobalPassages : LowTipNeedsGlobalPassages := by
  obtain ⟨V1, V2, V3, V4⟩ := septV_facts
  obtain ⟨P, t, H, -⟩ := sept_chart.exists_point sept_positive V4
  obtain ⟨⟨W0, W1, W2⟩, ⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ := sept_tip H
  have hl := sept_low H
  obtain ⟨pos, hq⟩ := sept_quo H
  have t0 : ∀ l, 0 < t l := all_three (by linarith) (by linarith) (by linarith)
  have nb : ∀ l r, ‖P l‖ ^ 2 = r → (12 / 10) ^ 2 ≤ r → r ≤ (122 / 100) ^ 2 → 12 / 10 ≤ ‖P l‖ ∧ ‖P l‖ ≤ 122 / 100 := fun l r h h1 h2 =>
    ⟨le_of_sq_le_sq (h ▸ h1) (norm_nonneg _), le_of_sq_le_sq (h ▸ h2) (by norm_num)⟩
  have B : ∀ l, 12 / 10 ≤ ‖P l‖ ∧ ‖P l‖ ≤ 122 / 100 := all_three (nb 0 _ W0 (by norm_num) (by norm_num)) (nb 1 _ W1 (by norm_num) (by norm_num)) (nb 2 _ W2 (by norm_num) (by norm_num))
  have r0 := Real.sqrt_nonneg 2
  have r1 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 (by norm_num)
  refine ⟨septP, septQ, septN, septC, P, t, LengthsOfANopert.remaining sept_chart (sept_chart.remaining V4 V1 V2 (not_near copy_septV) fun _ => sept_comparable) sept_positive H ⟨fun i j k _ _ _ _ => ⟨fun _ => ?_, fun _ _ => ?_, fun _ h => absurd h (t0 i).not_ge⟩, fun _ => sept_no_exchange H, fun _ h1 h2 _ _ => ?_⟩,
    fun l => (t0 l).le, fun h => (t0 0).ne' (congrFun h 0), V3, V4⟩
  · have := (B j).1.trans (le_max_left _ ‖P k‖)
    nlinarith [(B i).2, mul_nonneg r0 (by linarith : 0 ≤ max ‖P j‖ ‖P k‖)]
  · nlinarith [(B i).1, (B k).1, (B k).2, mul_nonneg (sub_nonneg.2 r1) (norm_nonneg (P k))]
  · have k1 := (hl 0 1).1
    have k2 := (hl 1 2).2
    rw [h1] at k1
    norm_num [lo, hi, Matrix.cons_val] at k1 k2
    linarith

end MinimalityExtra.CappedOctahedronCases

end

/-- info: 'MinimalityExtra.lowTipNeedsGlobalPassages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.lowTipNeedsGlobalPassages
