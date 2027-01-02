module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-!
# A base with a side of fifty heights: the inequalities

The base is a triangle, `D l` is the product of its two sides at the corner `l`, and the numbers `d l` are the coordinates of the foot of the tip. The longest side has length one. So
the square of the side between the corners `m` and `n` is `D m + D n`, and `Δ = D 0 * D 1 + D 1 * D 2 + D 2 * D 0` is the square `η ^ 2` of the altitude over the longest side. The number `E l` is
the width of the base perpendicular to the line from the corner `l` to the foot. The numbers `c l` are the piercing numbers.

- `altitude`: `η` is at least `31 / 40`.
- `far`: no coordinate of the foot is small.
- `rows_false`: two inequalities with the piercing numbers contradict each other.
- `numbers`: all together. `numbers_scaled` is the same for any length of the longest side.
-/

@[expose] public section

namespace MinimalityExtra.FlatOverTheBase

/-- From a bound for the altitude to a better one. -/
theorem step {η E : ℝ} (x y : ℝ) (x0 : 0 < x) (hx : x ≤ η) (h1 : η ≤ E * η + 3 / 50) (h2 : E ^ 2 ≤ η ^ 2 + 1 / 4) (y0 : 3 / 50 ≤ x) (hy : y ^ 2 + 1 / 4 ≤ (1 - 3 / 50 / x) ^ 2) : y ≤ η := by
  have η0 : 0 < η := x0.trans_le hx
  have h3 : 1 - 3 / 50 / x ≤ E := by
    have h4 : 1 - E ≤ 3 / 50 / η := by rw [le_div_iff₀ η0]; linarith
    have h5 : 3 / 50 / η ≤ 3 / 50 / x := by gcongr
    linarith
  have h6 : 0 ≤ 1 - 3 / 50 / x := by rw [sub_nonneg, div_le_one x0]; exact y0
  refine le_of_sq_le_sq ?_ η0.le
  linarith [pow_le_pow_left₀ h6 h3 2]

theorem altitude {η E S : ℝ} (η0 : 0 < η) (h1 : η ≤ E * η + 3 / 50) (hE : E ^ 2 ≤ S) (S0 : 16 / 289 ≤ S) (S1 : S ≤ 2 * η ^ 2) (S2 : S ≤ η ^ 2 + 1 / 4) : 31 / 40 ≤ η := by
  have e1 : 83 / 500 ≤ η := by nlinarith
  have e2 : E ≤ 14143 / 10000 * η := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg η]
  have e3 : 16 / 25 ≤ η := by
    by_contra! c
    have h2 := mul_le_mul_of_nonneg_right e2 η0.le
    nlinarith [mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 c.le)]
  have h2 := hE.trans S2
  have e4 := step (16 / 25) (151 / 200) (by norm_num) e3 h1 h2 (by norm_num) (by norm_num)
  have e5 := step _ (193 / 250) (by norm_num) e4 h1 h2 (by norm_num) (by norm_num)
  have e6 := step _ (1549 / 2000) (by norm_num) e5 h1 h2 (by norm_num) (by norm_num)
  exact step _ _ (by norm_num) e6 h1 h2 (by norm_num) (by norm_num)

/-- Here `N` is the square of an altitude, and `θ` is the place of its foot on a side with the square `S`. -/
theorem foot_bound {E N θ S d : ℝ} (hE : 369 / 400 ≤ E) (N0 : 0 ≤ N) (θ0 : 0 ≤ θ) (d0 : 0 ≤ d) (hS : 851 / 1000 ≤ S) (h1 : N + θ ^ 2 * S ≤ 1) (h2 : N + (1 - θ) ^ 2 * S ≤ 1)
    (h : E ^ 2 ≤ N * (1 + 2 * d * θ) ^ 2) : 4 / 125 ≤ d := by
  obtain ⟨r, hr⟩ : ∃ r, r = √N := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have r2 : r ^ 2 = N := by rw [hr]; exact Real.sq_sqrt N0
  have rn : r ≤ 8873 / 10000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have : S / 4 ≤ max (θ ^ 2 * S) ((1 - θ) ^ 2 * S) := by
      rcases le_total (1 / 2) θ with c | c
      · exact le_max_of_le_left (by nlinarith [pow_le_pow_left₀ (by norm_num) c 2])
      · exact le_max_of_le_right (by nlinarith [pow_le_pow_left₀ (by norm_num) (by linarith : 1 / 2 ≤ 1 - θ) 2])
    rcases le_max_iff.1 this with c | c <;> rw [r2] <;> linarith
  have rt : r * θ ≤ 5422 / 10000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have h3 : (r * θ) ^ 2 * S ≤ 1 / 4 := by
      have e : (r * θ) ^ 2 * S = N * (θ ^ 2 * S) := by rw [← r2]; ring
      rw [e]
      have h4 : 0 ≤ θ ^ 2 * S := by positivity
      nlinarith [sq_nonneg (N - θ ^ 2 * S)]
    nlinarith [mul_le_mul_of_nonneg_left hS (sq_nonneg (r * θ))]
  have h5 : E ≤ r * (1 + 2 * d * θ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, r2]; exact h
  linarith [mul_le_mul_of_nonneg_left rt d0]

/-- The foot has the distance `dm * √(Δ / S)` from the side between `i` and `i'`, with the square `S`. Here the foot is not closer to `i` than to `i'` along this side. -/
theorem far {Di Di' Dm di di' dm E S Δ : ℝ} (sum : di + di' + dm = 1) (Di0 : 0 < Di) (Di0' : 0 < Di') (Dm0 : 0 < Dm) (dm0 : 0 < dm) (hS : S = Di + Di') (hΔ : Δ = Di * Di' + Di' * Dm + Dm * Di)
    (hE : 369 / 400 ≤ E) (S0 : 851 / 1000 ≤ S) (S1 : Di + Dm ≤ 1) (S2 : Di' + Dm ≤ 1) (side : S ≤ 2 * (dm * Di + di' * S))
    (h : E ^ 2 * (di' * (Di + Di') + dm * (Di + Dm) - (di * (1 - di) * Di + di' * (1 - di') * Di' + dm * (1 - dm) * Dm)) ≤ (1 - di) ^ 2 * Δ) : 4 / 125 ≤ dm := by
  have Sp : 0 < S := by linarith
  have n := Sp.ne'
  have Δ0 : 0 < Δ := by rw [hΔ]; positivity
  obtain ⟨P, hP⟩ : ∃ P, P = dm * Di + di' * S := ⟨_, rfl⟩
  rw [← hP] at side
  have P0 : 0 < P := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Di' / S := ⟨_, rfl⟩
  have θS : θ * S = Di' := by rw [hθ]; exact div_mul_cancel₀ _ n
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have e1 : (di' * (Di + Di') + dm * (Di + Dm) - (di * (1 - di) * Di + di' * (1 - di') * Di' + dm * (1 - dm) * Dm)) * S = P ^ 2 + dm ^ 2 * Δ := by
    obtain rfl : di = 1 - di' - dm := by linarith
    subst hP hS hΔ; ring
  have e2 : (1 - di) * S = P + dm * Di' := by
    obtain rfl : di = 1 - di' - dm := by linarith
    subst hP hS; ring
  have h1 : E ^ 2 * P ^ 2 * S ≤ Δ * (P * (1 + 2 * dm * θ)) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right h (pow_pos Sp 2).le
    have h3 : E ^ 2 * P ^ 2 * S ≤ E ^ 2 * (P ^ 2 + dm ^ 2 * Δ) * S := by
      have : P ^ 2 ≤ P ^ 2 + dm ^ 2 * Δ := by linarith [mul_pos (pow_pos dm0 2) Δ0]
      gcongr
    have h4 : P + dm * Di' ≤ P * (1 + 2 * dm * θ) := by
      rw [← θS]
      linarith [mul_le_mul_of_nonneg_left side (mul_pos dm0 θ0).le]
    have h5 : (P + dm * Di') ^ 2 ≤ (P * (1 + 2 * dm * θ)) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have h6 := mul_le_mul_of_nonneg_left h5 Δ0.le
    rw [← e1] at h3
    rw [← e2] at h6
    linarith
  refine foot_bound (N := Δ / S) (θ := θ) (S := S) (E := E) hE (by positivity) θ0.le dm0.le S0 ?_ ?_ ?_
  · refine le_trans (le_of_eq ?_) S2
    rw [hθ, hΔ, hS]; rw [hS] at n; field_simp; ring
  · refine le_trans (le_of_eq ?_) S1
    rw [hθ, hΔ, hS]; rw [hS] at n; field_simp; ring
  · rw [div_mul_eq_mul_div, le_div_iff₀ Sp]
    refine le_of_mul_le_mul_right ?_ (pow_pos P0 2)
    linarith

/-- Two of the three rows are different in both indices. -/
theorem rows_false {c d : Fin 3 → ℝ} (c0 : ∀ l, 0 < c l) (cs : ∑ l, c l ≤ 1) (d0 : ∀ l, 4 / 125 ≤ d l) (ds : ∑ l, d l = 1)
    (rows : ∀ j, ∃ i k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ d k * (1 - c i - d k) ≤ 1 / 1500) : False := by
  choose I K h1 h2 h3 h using rows
  have two : ∀ I K : Fin 3 → Fin 3, (∀ j, I j ≠ j ∧ j ≠ K j ∧ I j ≠ K j) → ∃ a b, I a ≠ I b ∧ K a ≠ K b := by decide +kernel
  obtain ⟨a, b, hI, hK⟩ := two I K fun j => ⟨h1 j, h2 j, h3 j⟩
  have sum3 : ∀ (f : Fin 3 → ℝ) (i j : Fin 3), i ≠ j → ∃ k, ∑ l, f l = f i + f j + f k := fun f i j hij => by
    have : ∀ i j : Fin 3, i ≠ j → ∃ k, (Finset.univ : Finset (Fin 3)) = {i, j, k} ∧ i ≠ k ∧ j ≠ k := by decide
    obtain ⟨k, e, h4, h5⟩ := this i j hij
    exact ⟨k, by rw [e, Finset.sum_insert (by simp [hij, h4]), Finset.sum_pair h5, add_assoc]⟩
  obtain ⟨m, hm⟩ := sum3 c _ _ hI
  obtain ⟨n, hn⟩ := sum3 d _ _ hK
  rw [hm] at cs
  rw [hn] at ds
  have ra := h a
  have rb := h b
  have cm := c0 m
  have da := d0 (K a)
  have db := d0 (K b)
  have dn := d0 n
  generalize d (K a) = x at *
  generalize d (K b) = y at *
  generalize d n = z at *
  generalize c (I a) = s at *
  generalize c (I b) = t at *
  have key : ∀ x s : ℝ, 4 / 125 ≤ x → x * (1 - s - x) ≤ 1 / 1500 → 1 - s - x ≤ 1 / 48 := fun x s hx h => by
    by_contra! c
    nlinarith [mul_le_mul hx c.le (by norm_num) (by linarith)]
  have key2 : ∀ x s : ℝ, 2 / 5 ≤ x → x * (1 - s - x) ≤ 1 / 1500 → 1 - s - x ≤ 1 / 600 := fun x s hx h => by
    by_contra! c
    nlinarith [mul_le_mul hx c.le (by norm_num) (by linarith)]
  have a1 := key x s da ra
  have b1 := key y t db rb
  rcases le_total (2 / 5) x with e | e
  · linarith [key2 x s e ra]
  · rcases le_total (2 / 5) y with e' | e'
    · linarith [key2 y t e' rb]
    · linarith

theorem numbers {D c d E : Fin 3 → ℝ} {Δ η : ℝ} {b₀ c₀ : Fin 3} (bc : b₀ ≠ c₀) (D0 : ∀ l, 0 < D l) (d0 : ∀ l, 0 < d l) (ds : ∑ l, d l = 1) (c0 : ∀ l, 0 < c l) (cs : ∑ l, c l ≤ 1)
    (hΔ : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → Δ = D i * D j + D j * D k + D k * D i) (dsum : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i + d j + d k = 1)
    (long : D b₀ + D c₀ = 1) (le : ∀ i j, i ≠ j → D i + D j ≤ 1) (ge : ∀ i j, i ≠ j → 16 / 289 ≤ D i + D j) (η0 : 0 < η) (hη : η ^ 2 = Δ)
    (E1 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → E i ^ 2 ≤ D j + D k)
    (E2 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      E i ^ 2 * (d j * (D i + D j) + d k * (D i + D k) - (d i * (1 - d i) * D i + d j * (1 - d j) * D j + d k * (1 - d k) * D k)) ≤ (1 - d i) ^ 2 * Δ)
    (E3 : ∀ i, η ≤ E i * η + 3 / 50) (rows : ∀ j, ∃ i k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ d k * (1 - c i - d k) * Δ ≤ (D i + D j) / 2500) : False := by
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, j ≠ k ∧ i ≠ k := by decide
  -- the altitude
  have alt : ∀ b₀ c₀ : Fin 3, b₀ ≠ c₀ → D b₀ + D c₀ = 1 → D b₀ ≤ D c₀ → 31 / 40 ≤ η := fun b₀ c₀ bc long o => by
    obtain ⟨a, h1, h2⟩ := third b₀ c₀ bc
    have e := hΔ a b₀ c₀ h2.symm bc h1.symm
    have e1 : η ^ 2 = D a + D b₀ * D c₀ := by rw [hη, e]; linear_combination D a * long
    have h3 := mul_le_mul_of_nonneg_left o (D0 b₀).le
    have e2 : D b₀ * D c₀ = D b₀ - D b₀ ^ 2 := by linear_combination D b₀ * long
    refine altitude η0 (E3 c₀) (E1 c₀ a b₀ h1 h2.symm bc.symm) (ge a b₀ h2.symm) ?_ ?_
    · nlinarith [D0 a]
    · nlinarith
  have hη' : 31 / 40 ≤ η := by
    rcases le_total (D b₀) (D c₀) with o | o
    · exact alt _ _ bc long o
    · exact alt _ _ bc.symm (by linarith) o
  have hE : ∀ i, 369 / 400 ≤ E i := fun i => by
    by_contra! h
    have h1 := E3 i
    nlinarith [mul_le_mul_of_nonneg_right h.le η0.le]
  have hS : ∀ i j, i ≠ j → 851 / 1000 ≤ D i + D j := fun i j hij => by
    obtain ⟨k, hjk, hik⟩ := third i j hij
    have h1 := pow_le_pow_left₀ (by norm_num) (hE k) 2
    linarith [E1 k i j hik.symm hij hjk.symm]
  -- the foot
  have foot : ∀ m, 4 / 125 ≤ d m := fun m => by
    have others : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ j ≠ k ∧ i ≠ k := by decide
    obtain ⟨i, j, hmi, hij, hmj⟩ := others m
    have s := dsum i j m hij hmj.symm hmi.symm
    rcases le_total (D i + D j) (2 * (d m * D i + d j * (D i + D j))) with o | o
    · exact far (di := d i) s (D0 i) (D0 j) (D0 m) (d0 m) rfl (hΔ i j m hij hmj.symm hmi.symm) (hE i) (hS i j hij) (le i m hmi.symm) (le j m hmj.symm) o
        (E2 i j m hij hmj.symm hmi.symm)
    · refine far (di := d j) (di' := d i) (by linarith) (D0 j) (D0 i) (D0 m) (d0 m) rfl (hΔ j i m hij.symm hmi.symm hmj.symm) (hE j) (hS j i hij.symm) (le j m hmj.symm) (le i m hmi.symm) ?_
        (E2 j i m hij.symm hmi.symm hmj.symm)
      have e : (d m * D i + d j * (D i + D j)) + (d m * D j + d i * (D j + D i)) = D i + D j := by linear_combination (D i + D j) * s
      linarith
  refine rows_false c0 cs foot ds fun j => ?_
  obtain ⟨i, k, h1, h2, h3, h⟩ := rows j
  refine ⟨i, k, h1, h2, h3, ?_⟩
  by_contra! h4
  have h5 : 6001 / 10000 ≤ Δ := by rw [← hη]; nlinarith
  have h6 := mul_le_mul h4.le h5 (by norm_num) (by linarith)
  linarith [le i j h1]

/-- The same for a longest side of length `s`, and with the height `W` of the tip. -/
theorem numbers_scaled {D c d E : Fin 3 → ℝ} {Δ η s W : ℝ} {b₀ c₀ : Fin 3} (bc : b₀ ≠ c₀) (D0 : ∀ l, 0 < D l) (d0 : ∀ l, 0 < d l) (ds : ∑ l, d l = 1) (c0 : ∀ l, 0 < c l)
    (cs : ∑ l, c l ≤ 1) (hΔ : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → Δ = D i * D j + D j * D k + D k * D i) (dsum : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i + d j + d k = 1)
    (s0 : 0 < s) (W0 : 0 ≤ W) (hW : 50 * W ≤ s) (long : D b₀ + D c₀ = s ^ 2) (le : ∀ i j, i ≠ j → D i + D j ≤ s ^ 2) (ge : ∀ i j, i ≠ j → 16 / 289 * s ^ 2 ≤ D i + D j)
    (η0 : 0 < η) (hη : η ^ 2 * s ^ 2 = Δ) (E1 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → E i ^ 2 ≤ D j + D k)
    (E2 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      E i ^ 2 * (d j * (D i + D j) + d k * (D i + D k) - (d i * (1 - d i) * D i + d j * (1 - d j) * D j + d k * (1 - d k) * D k)) ≤ (1 - d i) ^ 2 * Δ)
    (E3 : ∀ i, s * η ≤ E i * η + 3 * W * s) (rows : ∀ j, ∃ i k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ d k * (1 - c i - d k) * Δ ≤ W ^ 2 * (D i + D j)) : False := by
  have n := s0.ne'
  have s2 := pow_pos s0 2
  have s4 := pow_pos s0 4
  refine numbers (D := fun l => D l / s ^ 2) (E := fun l => E l / s) (Δ := Δ / s ^ 4) (η := η / s) bc (fun l => div_pos (D0 l) s2) d0 ds c0 cs (fun i j k h1 h2 h3 => ?_) dsum ?_
    (fun i j h => ?_) (fun i j h => ?_) (by positivity) ?_ (fun i j k h1 h2 h3 => ?_) (fun i j k h1 h2 h3 => ?_) (fun i => ?_) fun j => ?_
  · rw [hΔ i j k h1 h2 h3]; field_simp
  · rw [← add_div, long, div_self s2.ne']
  · rw [← add_div, div_le_one s2]; exact le i j h
  · rw [← add_div, le_div_iff₀ s2]; exact ge i j h
  · rw [← hη]; field_simp
  · rw [← add_div, div_pow]; gcongr; exact E1 i j k h1 h2 h3
  · have h := div_le_div_of_nonneg_right (E2 i j k h1 h2 h3) s4.le
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> field_simp
  · have h := div_le_div_of_nonneg_right (E3 i) s2.le
    have e1 : s * η / s ^ 2 = η / s := by field_simp
    have e2 : (E i * η + 3 * W * s) / s ^ 2 = E i / s * (η / s) + 3 * (W / s) := by field_simp
    have e3 : W / s ≤ 1 / 50 := by rw [div_le_iff₀ s0]; linarith
    rw [e1, e2] at h
    linarith
  · obtain ⟨i, k, h1, h2, h3, h⟩ := rows j
    refine ⟨i, k, h1, h2, h3, ?_⟩
    have h4 := div_le_div_of_nonneg_right h s4.le
    have e2 : W ^ 2 * (D i + D j) / s ^ 4 = (W / s) ^ 2 * (D i / s ^ 2 + D j / s ^ 2) := by field_simp
    have e3 : W / s ≤ 1 / 50 := by rw [div_le_iff₀ s0]; linarith
    have e4 : (W / s) ^ 2 ≤ (1 / 50) ^ 2 := pow_le_pow_left₀ (by positivity) e3 2
    have e5 : 0 ≤ D i / s ^ 2 + D j / s ^ 2 := by have := D0 i; have := D0 j; positivity
    rw [e2, mul_div_assoc] at h4
    linarith [mul_le_mul_of_nonneg_right e4 e5]

end MinimalityExtra.FlatOverTheBase
