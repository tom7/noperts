module

public import MinimalityExtra.LargeCycle

/-!
# Three coefficients larger than one in a cycle: a sum with weights

The setting is that of `MinimalityExtra.LargeCycle`. Let `w = ∑ m, c m • p m`, `s = 1 - ∑ m, c m`, and `V l = w + s • p l`.

- `split`: `A i` is a multiple of `V j`, plus a point of the line through `p j` and `p k`. `weights`: if the inequality of the edge from `A l` to `A (l + 1)` has the weight `⟪V (l + 1), V (l + 2)⟫`, then the multiples cancel. `weighted`: this sum for a solid.
- `view_angle`: the remaining terms are positive if no angle at the tip is obtuse. `cycle_all`: the main result, also for lower tips (`Every`).
- `right_bracket`, `right_weighted`: the same sum for right angles, when a coefficient can be close to one.
- `close_rows`: the view through two piercing points, which exists if a coefficient is close to one.
- `corner_view`, `corner_low`: the view at another corner of the same cell of views, for right angles. So `A k` is higher than the tip in the direction `p j - p k`, if `q i j` is close to one.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LargeCycle

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry

variable {q n : Fin 3 → Fin 3 → ℝ} {p V : Fin 3 → ℝ³} {v : ℝ³} {c h y : Fin 3 → ℝ} {i j k e : Fin 3}

/-! ## The weights -/

/-- **The sum with weights.** Every number `R l` is in two of the three products, with opposite signs. -/
theorem weights (P0 P1 P2 w : ℝ³) (s R0 R1 R2 g0 g1 g2 e0 e1 e2 : ℝ) {V0 V1 V2 A0 A1 A2 : ℝ³} (v0 : V0 = w + s • P0) (v1 : V1 = w + s • P1) (v2 : V2 = w + s • P2) (a0 : A0 = R0 • V1 + P1 + g0 • (P2 - P1)) (a1 : A1 = R1 • V2 + P2 + g1 • (P0 - P2))
    (a2 : A2 = R2 • V0 + P0 + g2 • (P1 - P0)) :
    ⟪V1, V2⟫ * ⟪A1 - A0, V0 + e0 • (P0 - P2)⟫ + ⟪V2, V0⟫ * ⟪A2 - A1, V1 + e1 • (P1 - P0)⟫ + ⟪V0, V1⟫ * ⟪A0 - A2, V2 + e2 • (P2 - P1)⟫ =
      (g0 * ⟪P2 - P1, ⟪V0, V1⟫ • V2 - ⟪V1, V2⟫ • V0⟫ + g1 * ⟪P0 - P2, ⟪V1, V2⟫ • V0 - ⟪V2, V0⟫ • V1⟫ + g2 * ⟪P1 - P0, ⟪V2, V0⟫ • V1 - ⟪V0, V1⟫ • V2⟫) +
        (⟪V1, V2⟫ * (e0 * ⟪A1 - A0, P0 - P2⟫) + ⟪V2, V0⟫ * (e1 * ⟪A2 - A1, P1 - P0⟫) + ⟪V0, V1⟫ * (e2 * ⟪A0 - A2, P2 - P1⟫)) := by
  rw [inner_add_right (A1 - A0), inner_add_right (A2 - A1), inner_add_right (A0 - A2), real_inner_smul_right (A1 - A0), real_inner_smul_right (A2 - A1), real_inner_smul_right (A0 - A2)]
  have key : ⟪V1, V2⟫ * ⟪A1 - A0, V0⟫ + ⟪V2, V0⟫ * ⟪A2 - A1, V1⟫ + ⟪V0, V1⟫ * ⟪A0 - A2, V2⟫ =
      g0 * ⟪P2 - P1, ⟪V0, V1⟫ • V2 - ⟪V1, V2⟫ • V0⟫ + g1 * ⟪P0 - P2, ⟪V1, V2⟫ • V0 - ⟪V2, V0⟫ • V1⟫ + g2 * ⟪P1 - P0, ⟪V2, V0⟫ • V1 - ⟪V0, V1⟫ • V2⟫ := by
    have c0 : ⟪V1, V2⟫ * ⟪P2 - P1, V0⟫ + ⟪V2, V0⟫ * ⟪P0 - P2, V1⟫ + ⟪V0, V1⟫ * ⟪P1 - P0, V2⟫ = 0 := by
      rw [v0, v1, v2]
      simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm P0 w, real_inner_comm P1 w, real_inner_comm P2 w, real_inner_comm P1 P0, real_inner_comm P2 P0, real_inner_comm P2 P1]
      ring
    rw [a0, a1, a2]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right] at c0 ⊢
    rw [real_inner_comm V0 V1, real_inner_comm V0 V2, real_inner_comm V1 V2] at *
    linear_combination c0
  linear_combination key

/-- `A i` from the view `w + s • p j`, where `w = ∑ m, c m • p m` and `s = 1 - ∑ m, c m`. -/
theorem split (S : Shape q n c) (hV : ∀ l, V l = ∑ m, c m • p m + (1 - ∑ m, c m) • p l) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∑ m, q i m • p m = (∑ m, q i m - 1) • V j + p j + (q i k - c k * (∑ m, q i m - 1)) • (p k - p j) := by
  have d := S.diag i
  rw [hV, sum_vec hij hjk hik fun m => q i m • p m, sum_vec hij hjk hik fun m => c m • p m, sum_three hij hjk hik c]
  have e : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  rw [e] at d ⊢
  rw [← d]
  have e' : q i j = (q i i + q i j + q i k) - c i * (q i i + q i j + q i k - 1) - q i k := by linear_combination d
  generalize q i i + q i j + q i k = R at *
  rw [e']; module

/-- The view of `cycle_heights`. -/
theorem view_eq (hV : ∀ l, V l = ∑ m, c m • p m + (1 - ∑ m, c m) • p l) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (y : ℝ) : c i • p i + y • p j + (1 - c i - y) • p k = V k + (c j - y) • (p k - p j) := by
  rw [hV, sum_vec hij hjk hik fun m => c m • p m, sum_three hij hjk hik c]; module

/-- The products of the views are positive. -/
theorem views_pos (hp : LinearIndependent ℝ p) (hc : ∀ l, 0 < c l) (hs : ∑ l, c l ≤ 1) (ha : ∀ l m, 0 ≤ ⟪p l, p m⟫) (hV : ∀ l, V l = ∑ m, c m • p m + (1 - ∑ m, c m) • p l) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 0 < ⟪V i, V j⟫ := by
  have s0 := sub_nonneg.2 hs
  have e1 : V i = (c i + (1 - ∑ m, c m)) • p i + c j • p j + c k • p k := by rw [hV, sum_vec hij hjk hik fun m => c m • p m]; module
  have e2 : V j = c i • p i + (c j + (1 - ∑ m, c m)) • p j + c k • p k := by rw [hV, sum_vec hij hjk hik fun m => c m • p m]; module
  rw [e1, e2]
  exact inner_pos ha (real_inner_self_pos.2 (hp.ne_zero k)) (add_nonneg (hc i).le s0) (hc j).le (hc k) (hc i).le (add_nonneg (hc j).le s0) (hc k)

/-- **The planes through `V j` and the other two views have an acute angle.** The two conditions say that `A i` is not higher than `A k` at the view `V k`, and `A k` is not higher than `p j` at the view `V j`. -/
theorem view_angle (hp : LinearIndependent ℝ p) (S : Shape q n c) (ha : ∀ l m, 0 ≤ ⟪p l, p m⟫) (hs : ∑ l, c l < 1) (hV : ∀ l, V l = ∑ m, c m • p m + (1 - ∑ m, c m) • p l) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (large : 1 ≤ q i j)
    (small : q k j - 1 ≤ c j * (∑ m, q k m - 1)) (h1 : ⟪∑ m, q i m • p m, V k⟫ ≤ ⟪∑ m, q k m • p m, V k⟫) (h2 : ⟪∑ m, q k m • p m, V j⟫ ≤ ⟪p j, V j⟫) : 0 < ⟪p j - p i, ⟪V k, V i⟫ • V j - ⟪V i, V j⟫ • V k⟫ := by
  have s0 := sub_pos.2 hs
  have Wj : 0 < ⟪V j, V j⟫ := by
    refine real_inner_self_pos.2 fun z => ?_
    have := views_pos hp S.c_pos hs.le ha hV hij hjk hik
    rw [z, inner_zero_right] at this; exact lt_irrefl _ this
  have Gi := views_pos hp S.c_pos hs.le ha hV hjk hik.symm hij.symm
  have low : ⟪p j, V k⟫ < ⟪∑ m, q i m • p m, V k⟫ := by
    have e1 : ∑ m, q i m • p m - p j = q i i • p i + (q i j - 1) • p j + q i k • p k := by rw [sum_vec hij hjk hik fun m => q i m • p m]; module
    have e2 : V k = c i • p i + c j • p j + (c k + (1 - ∑ m, c m)) • p k := by rw [hV, sum_vec hij hjk hik fun m => c m • p m]; module
    rw [← sub_pos, ← inner_sub_left, e1, e2]
    exact inner_pos ha (real_inner_self_pos.2 (hp.ne_zero k)) (S.pos i i).le (sub_nonneg.2 large) (S.pos i k) (S.c_pos i).le (S.c_pos j).le (add_pos (S.c_pos k) s0)
  have r0 : 0 < (1 - ∑ m, c m) * (∑ m, q k m - 1) + (1 - (q k j - c j * (∑ m, q k m - 1))) := add_pos_of_pos_of_nonneg (mul_pos s0 (Shape.R_pos S k)) (by linarith)
  have E : (1 - ∑ m, c m) • (∑ m, q k m • p m - p j) = ((1 - ∑ m, c m) * (∑ m, q k m - 1) + (1 - (q k j - c j * (∑ m, q k m - 1)))) • V i - (1 - (q k j - c j * (∑ m, q k m - 1))) • V j := by
    rw [split S hV hik.symm hij hjk.symm]
    generalize ∑ m, q k m - 1 = R
    generalize q k j - c j * R = g
    rw [hV i, hV j]; module
  generalize (1 - ∑ m, c m) * (∑ m, q k m - 1) + (1 - (q k j - c j * (∑ m, q k m - 1))) = r at r0 E
  generalize 1 - (q k j - c j * (∑ m, q k m - 1)) = g at E
  have E1 := congrArg (fun x => ⟪x, V k⟫) E
  have E2 := congrArg (fun x => ⟪x, V j⟫) E
  simp only [inner_sub_left, real_inner_smul_left] at E1 E2
  have f : 0 < ⟪V i, V k⟫ * ⟪V j, V j⟫ - ⟪V i, V j⟫ * ⟪V j, V k⟫ := by
    refine pos_of_mul_pos_right (a := r) ?_ r0.le
    have a1 := mul_pos s0 (mul_pos Wj (sub_pos.2 (low.trans_le h1)))
    have a2 := mul_nonneg s0.le (mul_nonneg Gi.le (sub_nonneg.2 h2))
    have : r * (⟪V i, V k⟫ * ⟪V j, V j⟫ - ⟪V i, V j⟫ * ⟪V j, V k⟫) = (1 - ∑ m, c m) * (⟪V j, V j⟫ * (⟪∑ m, q k m • p m, V k⟫ - ⟪p j, V k⟫)) + (1 - ∑ m, c m) * (⟪V j, V k⟫ * (⟪p j, V j⟫ - ⟪∑ m, q k m • p m, V j⟫)) := by
      linear_combination -⟪V j, V j⟫ * E1 + ⟪V j, V k⟫ * E2
    rw [this]; linarith
  refine pos_of_mul_pos_right (a := 1 - ∑ m, c m) ?_ s0.le
  have e : (1 - ∑ m, c m) • (p j - p i) = V j - V i := by rw [hV, hV]; module
  rw [← real_inner_smul_left, e]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm (V i) (V k)]; linarith

section Order

variable {π : Equiv.Perm (Fin 3)}

/-- **The three inequalities with weights.** No angle at the tip is obtuse. The weight of the edge from `A (π l)` to `A (π (l + 1))` is the product of the other two views. -/
theorem weighted (hp : LinearIndependent ℝ p) (S : Shape q n c) (ha : ∀ l m, 0 ≤ ⟪p l, p m⟫) (hs : ∑ l, c l ≤ 1) (hV : ∀ l, V l = ∑ m, c m • p m + (1 - ∑ m, c m) • p l)
    (H : ∀ l, ⟪∑ m, q (π (l + 1)) m • p m, c (π (l + 1)) • p (π (l + 1)) + y l • p (π (l + 2)) + (1 - c (π (l + 1)) - y l) • p (π l)⟫ ≤ ⟪∑ m, q (π l) m • p m, c (π (l + 1)) • p (π (l + 1)) + y l • p (π (l + 2)) + (1 - c (π (l + 1)) - y l) • p (π l)⟫) :
    ∑ l, (q (π l) (π (l + 2)) - c (π (l + 2)) * (∑ m, q (π l) m - 1)) * ⟪p (π (l + 2)) - p (π (l + 1)), ⟪V (π l), V (π (l + 1))⟫ • V (π (l + 2)) - ⟪V (π (l + 1)), V (π (l + 2))⟫ • V (π l)⟫ +
      ∑ l, ⟪V (π (l + 1)), V (π (l + 2))⟫ * ((c (π (l + 2)) - y l) * ⟪∑ m, q (π (l + 1)) m • p m - ∑ m, q (π l) m • p m, p (π l) - p (π (l + 2))⟫) ≤ 0 := by
  have N := ne_succ π
  have G := fun l => views_pos hp S.c_pos hs ha hV (N l).1 (N l).2.1 (N l).2.2
  have T := fun l => mul_nonpos_of_nonneg_of_nonpos (G l).le (sub_nonpos.2 (H l))
  simp only [← inner_sub_left, fun l => view_eq (p := p) hV (N l).1 (N l).2.1 (N l).2.2 (y l)] at T
  have D := fun l => split (p := p) S hV (N l).2.2.symm (N l).1 (N l).2.1.symm
  have W := weights (p (π 0)) (p (π 1)) (p (π 2)) (∑ m, c m • p m) (1 - ∑ m, c m) _ _ _ _ _ _ (c (π 2) - y 0) (c (π 0) - y 1) (c (π 1) - y 2) (hV _) (hV _) (hV _) (D 0) (D 1) (D 2)
  refine (congrArg₂ (· + ·) (Fin.sum_univ_three _) (Fin.sum_univ_three _)).trans_le ?_
  exact W.symm.trans_le (add_nonpos (add_nonpos (T 0) (T 1)) (T 2))

/-- The bracket in the first sum of `weighted`, for right angles. -/
theorem right_bracket (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hV : ∀ l, V l = ∑ m, c m • p m + (1 - ∑ m, c m) • p l) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪p j - p i, ⟪V k, V i⟫ • V j - ⟪V i, V j⟫ • V k⟫ =
      (1 - ∑ m, c m) * (c i * ⟪p i, p i⟫ * ((1 - c k) * ⟪p j, p j⟫ - c k * ⟪p k, p k⟫) + ⟪p j, p j⟫ * (c k * ⟪p k, p k⟫) * (1 - c i)) := by
  rw [hV i, hV j, hV k, sum_vec hij hjk hik fun m => c m • p m, sum_three hij hjk hik c]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hr i j hij, hr j i hij.symm, hr j k hjk, hr k j hjk.symm, hr i k hik, hr k i hik.symm]
  ring

/-- **Right angles:** the first sum is positive if `∑ l, c l < 1`. So a solid that is not locally Rupert has a coefficient close to one. -/
theorem right_weighted (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ Every p q) (large : ∀ l, 1 ≤ q (π l) (π (l + 1)))
    (small : ∀ l, q (π (l + 1)) (π l) - 1 ≤ c (π l) * (∑ m, q (π (l + 1)) m - 1)) (y0 : ∀ l, 0 < y l) (y1 : ∀ l, y l ≤ c (π (l + 2))) (y2 : ∀ l, y l * (∑ m, q (π (l + 1)) m - 1) ≤ q (π (l + 1)) (π (l + 2)) - 1)
    (tie : ∀ l, y l = c (π (l + 2)) ∨ y l * (∑ m, q (π (l + 1)) m - 1) = q (π (l + 1)) (π (l + 2)) - 1 ∧ n (π (l + 1)) (π (l + 2)) ≤ n (π (l + 1)) (π l)) :
    ∑ l, c l ≤ 1 ∧ ∃ G : Fin 3 → ℝ, (∀ l, 0 < G l) ∧ ∑ l, G l * ((c (π (l + 2)) - y l) * ⟪∑ m, q (π (l + 1)) m • p m - ∑ m, q (π l) m • p m, p (π l) - p (π (l + 2))⟫) ≤ 0 ∧
      (∑ l, c l < 1 → ∑ l, G l * ((c (π (l + 2)) - y l) * ⟪∑ m, q (π (l + 1)) m • p m - ∑ m, q (π l) m • p m, p (π l) - p (π (l + 2))⟫) < 0) := by
  have N := ne_succ π
  have ha := nonobtuse hr
  have hs : ∑ l, c l ≤ 1 := by rw [sum_perm π c]; exact sum_le hp S (N 0).2.2.symm (N 0).1 (N 0).2.1.symm hN
  have H := fun l : Fin 3 => cycle_heights hp S hh ha hN (N l).1 (N l).2.1 (N l).2.2 (large l) (by have := small (l + 1); rwa [succ_succ] at this) (y0 l) (y1 l) (y2 l) (tie l) rfl
  obtain ⟨V, hV⟩ : ∃ V : Fin 3 → ℝ³, ∀ l, V l = ∑ m, c m • p m + (1 - ∑ m, c m) • p l := ⟨_, fun _ => rfl⟩
  have T := weighted (y := y) hp S ha hs hV fun l => (H l).2.2.2
  have W : ∀ l, 0 < ⟪p l, p l⟫ := fun l => real_inner_self_pos.2 (hp.ne_zero l)
  have g : ∀ l, 0 < q (π l) (π (l + 2)) - c (π (l + 2)) * (∑ m, q (π l) m - 1) := fun l => sub_pos.2 (S.off _ _ (N l).2.1)
  have lt1 : ∀ l, c l < 1 := fun l => by
    have := Finset.single_le_sum (f := c) (fun m _ => (S.c_pos m).le) (Finset.mem_univ l)
    obtain ⟨m, hm⟩ : ∃ m, m ≠ l := exists_ne l
    have h2 := Finset.add_le_sum (f := c) (fun m _ => (S.c_pos m).le) (Finset.mem_univ m) (Finset.mem_univ l) hm
    linarith [S.c_pos m]
  have B : ∀ l, 0 < c (π (l + 1)) * ⟪p (π (l + 1)), p (π (l + 1))⟫ * ((1 - c (π l)) * ⟪p (π (l + 2)), p (π (l + 2))⟫ - c (π l) * ⟪p (π l), p (π l)⟫) +
      ⟪p (π (l + 2)), p (π (l + 2))⟫ * (c (π l) * ⟪p (π l), p (π l)⟫) * (1 - c (π (l + 1))) := fun l => by
    have k := (H (l + 2)).2.1
    obtain ⟨r1, -, r3⟩ := right_three hr (N (l + 2)).1 (N (l + 2)).2.1 (N (l + 2)).2.2 (c (π (l + 2 + 1))) (y (l + 2)) (1 - c (π (l + 2 + 1)) - y (l + 2))
    rw [r1, r3, succ_two] at k
    have k' := mul_pos (y0 (l + 2)) (W (π (l + 2)))
    exact add_pos (mul_pos (mul_pos (S.c_pos _) (W _)) (by linarith)) (mul_pos (mul_pos (W _) (mul_pos (S.c_pos _) (W _))) (sub_pos.2 (lt1 _)))
  simp only [fun l => right_bracket hr hV (N l).1 (N l).2.1 (N l).2.2] at T
  refine ⟨hs, fun l => ⟪V (π (l + 1)), V (π (l + 2))⟫, fun l => views_pos hp S.c_pos hs ha hV (N l).1 (N l).2.1 (N l).2.2, ?_, fun s => ?_⟩
  · have := Finset.sum_nonneg fun (l : Fin 3) (_ : l ∈ Finset.univ) => mul_nonneg (g l).le (mul_nonneg (sub_nonneg.2 hs) (B l).le)
    linarith
  · have := Finset.sum_pos (fun (l : Fin 3) (_ : l ∈ Finset.univ) => mul_pos (g l) (mul_pos (sub_pos.2 s) (B l))) Finset.univ_nonempty
    linarith

/-- If all three coefficients are large, then `∑ l, c l < 1`. -/
theorem sum_lt (S : Shape q n c) (large : c (π 1) * (∑ m, q (π 0) m - 1) ≤ q (π 0) (π 1) - 1) : ∑ l, c l < 1 := by
  have N := ne_succ π 2
  have d := S.diag (π 0)
  have o := S.off (π 2) (π 0) N.2.2.symm
  have R := Shape.R_pos S (π 0)
  have e : ∑ m, q (π 0) m = q (π 0) (π 0) + q (π 0) (π 1) + q (π 0) (π 2) := sum_perm π _
  rw [sum_perm π c]
  refine lt_of_mul_lt_mul_right (a := ∑ m, q (π 0) m - 1) ?_ R.le
  linarith

/-- **Large coefficients in a cycle, no obtuse angle at the tip**, also for lower tips. There is no condition on the lengths. -/
theorem cycle_all (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (ha : ∀ l m, 0 ≤ ⟪p l, p m⟫) (large : ∀ l, c (π (l + 1)) * (∑ m, q (π l) m - 1) ≤ q (π l) (π (l + 1)) - 1)
    (small : ∀ l, q (π (l + 1)) (π l) - 1 ≤ c (π l) * (∑ m, q (π (l + 1)) m - 1)) : Every p q := by
  by_contra hN
  have N := ne_succ π
  obtain ⟨V, hV⟩ : ∃ V : Fin 3 → ℝ³, ∀ l, V l = ∑ m, c m • p m + (1 - ∑ m, c m) • p l := ⟨_, fun _ => rfl⟩
  have hs := sum_lt S (large 0)
  have one : ∀ l, 1 ≤ q (π l) (π (l + 1)) := fun l => by linarith [large l, mul_pos (S.c_pos (π (l + 1))) (Shape.R_pos S (π l))]
  have small' : ∀ l, q (π (l + 2)) (π (l + 1)) - 1 ≤ c (π (l + 1)) * (∑ m, q (π (l + 2)) m - 1) := fun l => by have := small (l + 1); rwa [succ_succ] at this
  have H := fun l : Fin 3 => (cycle_heights hp S hh ha hN (N l).1 (N l).2.1 (N l).2.2 (one l) (small' l) (S.c_pos _) le_rfl (by have := large (l + 1); rwa [succ_succ] at this) (.inl rfl) rfl).2.2
  have T := weighted (y := fun l => c (π (l + 2))) hp S ha hs.le hV fun l => (H l).2
  simp only [sub_self, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at T
  simp only [fun l => view_eq (p := p) hV (N l).1 (N l).2.1 (N l).2.2 (c (π (l + 2))), sub_self, zero_smul, add_zero] at H
  have A : ∀ l, 0 < ⟪p (π (l + 2)) - p (π (l + 1)), ⟪V (π l), V (π (l + 1))⟫ • V (π (l + 2)) - ⟪V (π (l + 1)), V (π (l + 2))⟫ • V (π l)⟫ := fun l => by
    refine view_angle hp S ha hs hV (N l).1 (N l).2.1 (N l).2.2 (by have := one (l + 1); rwa [succ_succ] at this) (by have := small (l + 2); rwa [succ_two] at this) (H l).2 ?_
    have := (H (l + 2)).1
    rwa [succ_two] at this
  exact absurd (Finset.sum_pos (fun (l : Fin 3) _ => mul_pos (sub_pos.2 (S.off _ _ (N l).2.1)) (A l)) Finset.univ_nonempty) T.not_gt

end Order

/-! ## Coefficients close to one -/

/-- **The heights at a coefficient close to one.** This is the view through the piercing points of the edges `i` and `j`, and it exists exactly because `q i j` is close to one. All lengths and angles. -/
theorem close_rows (hp : LinearIndependent ℝ p) (S : Shape q n c) (hN : ¬ Every p q) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (small : q j i - 1 < c i * (∑ m, q j m - 1)) (close : q i j - 1 < c j * (∑ m, q i m - 1))
    (hv : v = c i • p i + c j • p j + (1 - c i - c j) • p k) : (⟪p i, v⟫ ≤ ⟪p k, v⟫ ∧ ⟪p j, v⟫ ≤ ⟪p k, v⟫) ∧ ⟪p i, v⟫ ≤ ⟪∑ m, q k m • p m, v⟫ ∧ ⟪p j, v⟫ ≤ ⟪∑ m, q k m • p m, v⟫ := by
  have di := S.diag i
  have dj := S.diag j
  have ei : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have ej : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have Ri := Shape.R_pos S i
  refine pierce_row hp S hij hjk hik hN ?_ ?_ hv <;> linarith

/-! ## The view at another corner of the cell -/

/-- The value of a plane through `A i` at the view `g • p i + q k j • p j + q k k • p k`, where the face of `p j`, `p k`, `A i` is edge-on. -/
theorem corner_value (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {F : Fin 3 → ℝ} {g : ℝ} (hF : ∑ m, F m * q i m = 1) (hg : g * (q i j + q i k - 1) = q i i * (q k j + q k k)) :
    (F i * g + F j * q k j + F k * q k k) * (q i j + q i k - 1) = (1 - F j) * (q i j * q k k + q k j * (1 - q i k)) + (1 - F k) * (q k j * q i k - q k k * (q i j - 1)) := by
  rw [sum_three hij hjk hik fun m => F m * q i m] at hF
  linear_combination F i * hg + (q k j + q k k) * hF

/-- **The corner of the cell.** If `q i j` is close to one and `q k i` is not, then there are views with the outline `p j`, `p k`, `A j`, `A k` as close as we like to `g • p i + q k j • p j + q k k • p k`. The coordinate of `p j` in these views is smaller than `q k j`. -/
theorem corner_view (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hs : c i + c j + c k ≤ 1) (small : q i k - 1 < c k * (∑ m, q i m - 1)) (close : q k k * (q i j - 1) < q i k * q k j)
    (far : c i * (∑ m, q k m - 1) ≤ q k i - 1) (hJ : c j * (∑ m, q k m - 1) < q k j) : ∃ r : Fin 3 → ℝ, View n c h i j k r ∧ 0 < r i ∧ 0 < r j ∧ r j < q k j ∧ r k = q k k := by
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have Ri := Shape.R_pos S i
  have di := S.diag i
  have dk := S.diag k
  have ei : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have ek : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  have s0 := S.pos k j
  have h0 := S.pos k k
  have G : 0 < 1 - c i := by linarith
  have E : 0 < q i j + q i k - 1 := by
    have : q i j + q i k - 1 = (1 - c i) * (∑ m, q i m - 1) := by linear_combination di - ei
    rw [this]; exact mul_pos G Ri
  obtain ⟨g, hg⟩ : ∃ g, g = c i * (q k j + q k k) / (1 - c i) := ⟨_, rfl⟩
  have hg1 : g * (1 - c i) = c i * (q k j + q k k) := by rw [hg]; exact div_mul_cancel₀ _ G.ne'
  have g0 : 0 < g := by rw [hg]; exact div_pos (mul_pos ci (add_pos s0 h0)) G
  have hg2 : g * (q i j + q i k - 1) = q i i * (q k j + q k k) := by linear_combination (∑ m, q i m - 1) * hg1 + (q k j + q k k + g) * di - g * ei
  have gR : g ≤ q k i - 1 := by
    refine le_of_mul_le_mul_right (a := 1 - c i) ?_ G
    rw [hg1]; rw [ek] at far; linarith
  have sum0 : g + q k j + q k k ≤ ∑ m, q k m - 1 := by rw [ek]; linarith
  have J : 0 < q k j - c j * (g + q k j + q k k) := by linarith [mul_le_mul_of_nonneg_left sum0 cj.le]
  have Q : c k * (g + q k j + q k k) ≤ q k k := by linarith [mul_le_mul_of_nonneg_left sum0 ck.le]
  have b1 : 0 < q k j * q i k - q k k * (q i j - 1) := by linarith
  -- the point is also on the positive side of the plane `m j`
  have b2 : 0 < q i j * q k k + q k j * (1 - q i k) := by
    have a1 : (1 - c i - c k) * (∑ m, q i m - 1) < q i j := by linarith
    have a2 : q k j ≤ (1 - c i - c k) * (∑ m, q k m - 1) := by linarith
    have Rk := Shape.R_pos S k
    have a3 : q k j * (∑ m, q i m - 1) < q i j * (∑ m, q k m - 1) := by
      have := mul_le_mul_of_nonneg_right a2 Ri.le
      have := mul_lt_mul_of_pos_right a1 Rk
      linarith
    have a4 := mul_lt_mul_of_pos_left a3 ck
    have a5 := mul_lt_mul_of_pos_left small s0
    have : c k * (q i j * (∑ m, q k m - 1)) = q i j * q k k := by linear_combination q i j * dk
    linarith
  have pos : ∀ F : Fin 3 → ℝ, ∑ m, F m * q i m = 1 → F j ≤ 1 → F k ≤ 1 → (F j < 1 ∨ F k < 1) → 0 < F i * g + F j * q k j + F k * q k k := fun F hF h1 h2 h3 => by
    refine pos_of_mul_pos_left (b := q i j + q i k - 1) ?_ E.le
    rw [corner_value hij hjk hik hF hg2]
    rcases h3 with h3 | h3
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h3) b2) (mul_nonneg (sub_nonneg.2 h2) b1.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) b2.le) (mul_pos (sub_pos.2 h3) b1)
  have p1 := pos (n j) (S.face j i hij.symm).2 (S.one j).le (S.face j k hjk).1.le (.inr (S.face j k hjk).1)
  have p2 := pos (n k) (S.face k i hik.symm).2 (S.face k j hjk.symm).1.le (S.one k).le (.inl (S.face k j hjk.symm).1)
  have p3 := pos h (hh i).2 (hh j).1.le (hh k).1.le (.inl (hh j).1)
  have fk := (S.face i k hik).2
  rw [sum_three hij hjk hik fun m => n i m * q k m, S.one] at fk
  obtain ⟨C, hC⟩ : ∃ C, C = c i / (1 - c i) + |n i j| := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; exact add_nonneg (div_pos ci G).le (abs_nonneg _)
  have C1 : c i ≤ C * (1 - c i) := by
    have : C * (1 - c i) = c i + |n i j| * (1 - c i) := by rw [hC, add_mul, div_mul_cancel₀ _ G.ne']
    rw [this]; exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) G.le)
  have C2 : 0 ≤ C + n i j := by rw [hC]; linarith [neg_abs_le (n i j), (div_pos ci G).le]
  have all : ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ r : Fin 3 → ℝ, View n c h i j k r ∧ 0 < r i ∧ 0 < r j ∧ r j < q k j ∧ r k = q k k := by
    filter_upwards [self_mem_nhdsWithin, near_pos (-C) g0, near_pos (-1) s0, near_pos (c j * (C + 1) - 1) J, near_pos (-(n j i * C) - n j j) p1, near_pos (-(n k i * C) - n k j) p2, near_pos (-(h i * C) - h j) p3] with e e0 k1 k2 k3 k4 k5 k6
    have e0 : 0 < e := e0
    obtain ⟨r, r1, r2, r3⟩ := exists_three hij hjk hik (g - C * e) (q k j - e) (q k k)
    have V : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = F i * (g - C * e) + F j * (q k j - e) + F k * q k k := fun F => by rw [sum_three hij hjk hik fun l => F l * r l, r1, r2, r3]
    have V1 : ∑ l, r l = (g - C * e) + (q k j - e) + q k k := by rw [sum_three hij hjk hik r, r1, r2, r3]
    refine ⟨r, ⟨by rw [r1]; linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [r1]; linarith, by rw [r2]; linarith, by rw [r2]; linarith, r3⟩
    · rw [r1, V1]; linarith [mul_le_mul_of_nonneg_left C1 e0.le]
    · rw [r2, V1]; linarith
    · rw [r3, V1]; linarith [mul_nonneg (mul_nonneg ck.le (add_nonneg C0 zero_le_one)) e0.le]
    · rw [V, S.one]; linarith [mul_nonneg C2 e0.le]
    · rw [V]; linarith
    · rw [V]; linarith
    · rw [V]; linarith
  exact all.exists.choose_spec

/-- **The corner `A k` is higher than the tip in the direction `p j - p k`**, if the angles at the tip are right angles and the solid is not locally Rupert. `q j k` is large. `q k i` can be close to one or not: These are the two cases of the proof. -/
theorem corner_low (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ Every p q) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (large : 1 ≤ q j k)
    (small : q i k - 1 < c k * (∑ m, q i m - 1)) (close : q k k * (q i j - 1) < q i k * q k j) : q k k * ⟪p k, p k⟫ < q k j * ⟪p j, p j⟫ := by
  have Wi : 0 < ⟪p i, p i⟫ := real_inner_self_pos.2 (hp.ne_zero i)
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have Wk : 0 < ⟪p k, p k⟫ := real_inner_self_pos.2 (hp.ne_zero k)
  have hs := sum_le hp S hij hjk hik hN
  have Rk := Shape.R_pos S k
  have dk := S.diag k
  have ek : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  rcases lt_or_ge (q k i - 1) (c i * (∑ m, q k m - 1)) with near | far
  · have k1 := (close_rows hp S hN hik.symm hij hjk.symm small near rfl).1.1
    simp only [inner_add_right, real_inner_smul_right, hr k i hik.symm, hr k j hjk.symm, hr j k hjk, hr j i hij.symm] at k1
    have k2 := mul_le_mul_of_nonneg_left k1 Rk.le
    have k3 : (∑ m, q k m - 1) * (c k * ⟪p k, p k⟫) = q k k * ⟪p k, p k⟫ := by linear_combination ⟪p k, p k⟫ * dk
    have k4 : (∑ m, q k m - 1) * (1 - c k - c i) < q k j := by linarith
    have k5 := mul_lt_mul_of_pos_right k4 Wj
    linarith
  · obtain ⟨r, V, ri, rj, rs, rk⟩ := corner_view S hh hij hjk hik hs small close far (S.off j k hjk)
    obtain ⟨u, hu⟩ : ∃ u, u = ∑ l, r l • p l := ⟨_, rfl⟩
    obtain ⟨e1, e2, e3⟩ := right_three hr hij hjk hik (r i) (r j) (r k)
    rw [← sum_vec hij hjk hik fun l => r l • p l, ← hu] at e1 e2 e3
    have up : ⟪p k, u⟫ < ⟪∑ m, q j m • p m, u⟫ := by
      rw [sum_vec hij hjk hik fun m => q j m • p m, comb', e1, e2, e3]
      have t1 := mul_pos (S.pos j i) (mul_pos ri Wi)
      have t2 := mul_pos (S.pos j j) (mul_pos rj Wj)
      have t3 := mul_nonneg (sub_nonneg.2 large) (mul_pos (rk ▸ S.pos k k) Wk).le
      linarith
    obtain ⟨k1, k2⟩ := view_row hp S hh hij hjk hik hN V ri hu
    rcases le_total (q k i * (q j k + q j j - 1)) (q j i * (q k k + q k j - 1)) with D | D
    · exact absurd up (k1 D).1.2.not_gt
    · have := (k2 D).1.1
      rw [e2, e3, rk] at this
      exact this.trans_lt (mul_lt_mul_of_pos_right rs Wj)

/-- If `q i j` is close to one, then the condition `close` of `corner_low` is true. -/
theorem close_minor (S : Shape q n c) (hik : i ≠ k) (hjk : j ≠ k) (near : q i j - 1 ≤ c j * (∑ m, q i m - 1)) : q k k * (q i j - 1) < q i k * q k j := by
  have dk := S.diag k
  have Ri := Shape.R_pos S i
  have k1 := mul_le_mul_of_nonneg_left near (S.pos k k).le
  have k2 := mul_lt_mul_of_pos_left (S.off j k hjk) (mul_pos (S.c_pos k) Ri)
  have k3 := mul_lt_mul_of_pos_right (S.off k i hik.symm) (S.pos k j)
  have k4 : c k * (∑ m, q i m - 1) * (c j * (∑ m, q k m - 1)) = q k k * (c j * (∑ m, q i m - 1)) := by linear_combination c j * (∑ m, q i m - 1) * dk
  linarith

/-! ## The statements -/

section Statement

theorem _root_.MinimalityExtra.threeLargeCoefficientsInACycleIsLocallyRupert : ThreeLargeCoefficientsInACycleIsLocallyRupert := by
  intro p q b c H π hp S hH ha large small
  exact (cycle_all hp (shape_of S) hH ha large small).self

theorem _root_.MinimalityExtra.largeCoefficientAndALowCornerIsLocallyRupert : LargeCoefficientAndALowCornerIsLocallyRupert := by
  intro p q b c H i j k hp S hH hr hij hjk hik large small close low
  by_contra hN
  exact (corner_low hp (shape_of S) hH hr (fun h => hN h.self) hij hjk hik large small close).not_ge low

/-- The second case, as an inner product. -/
theorem right_difference {π : Equiv.Perm (Fin 3)} (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (l : Fin 3) : ⟪∑ m, q (π (l + 1)) m • p m - ∑ m, q (π l) m • p m, p (π l) - p (π (l + 2))⟫ =
    ⟪p (π l), p (π l)⟫ * (q (π (l + 1)) (π l) - q (π l) (π l)) - ⟪p (π (l + 2)), p (π (l + 2))⟫ * (q (π (l + 1)) (π (l + 2)) - q (π l) (π (l + 2))) := by
  obtain ⟨n1, n2, n3⟩ := ne_succ π l
  rw [inner_sub_right, right_heights hr n1 n2 n3, right_heights hr n3 n2.symm n1]

/-- If `∑ l, c l = 1`, then every large coefficient is close to one. -/
theorem coord_lt (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hs : ∑ l, c l = 1) : coord q c i j < c j := by
  refine (min_le_right _ _).trans_lt ((div_lt_iff₀ (Shape.R_pos S i)).2 ?_)
  have d := S.diag i
  have o := S.off k i hik.symm
  have e : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  rw [sum_three hij hjk hik c] at hs
  have : (c i + c j + c k) * (∑ m, q i m - 1) = ∑ m, q i m - 1 := by rw [hs, one_mul]
  linarith

theorem _root_.MinimalityExtra.threeLargeCoefficientsInACycleWithCasesIsLocallyRupert : ThreeLargeCoefficientsInACycleWithCasesIsLocallyRupert := by
  intro p q b c H π hp S hH hr large small ne cases
  by_contra hN
  have S' := shape_of S
  have R := fun l => Shape.R_pos S' l
  have N := ne_succ π
  have big : ∀ l, 1 < q (π (l + 1)) (π (l + 2)) := fun l => by have := large (l + 1); rwa [succ_succ] at this
  have big2 : ∀ l, 1 < q (π (l + 2)) (π l) := fun l => by have := large (l + 2); rwa [succ_two] at this
  have small' : ∀ l, q (π (l + 2)) (π (l + 1)) ≤ 1 := fun l => by have := small (l + 1); rwa [succ_succ] at this
  have small2 : ∀ l, q (π l) (π (l + 2)) ≤ 1 := fun l => by have := small (l + 2); rwa [succ_two] at this
  have pos := fun l => sub_nonneg.2 (min_le_left (c (π (l + 2))) ((q (π (l + 1)) (π (l + 2)) - 1) / (∑ m, q (π (l + 1)) m - 1)))
  obtain ⟨hs, G, G0, T, T'⟩ := right_weighted (π := π) (y := fun l => coord q c (π (l + 1)) (π (l + 2))) hp S' hH hr (fun h => hN h.self) (fun l => (large l).le) (fun l => by linarith [small l, mul_pos (S'.c_pos (π l)) (R (π (l + 1)))])
    (fun l => lt_min (S'.c_pos _) (div_pos (sub_pos.2 (big l)) (R _))) (fun l => min_le_left _ _) (fun l => (le_div_iff₀ (R _)).1 (min_le_right _ _)) (fun l => by
      rcases min_choice (c (π (l + 2))) ((q (π (l + 1)) (π (l + 2)) - 1) / (∑ m, q (π (l + 1)) m - 1)) with e | e
      · exact .inl e
      · have s := face_signs S' (N l).1 (N l).2.1 (N l).2.2 (small' l) (large l)
        exact .inr ⟨by rw [coord, e, div_mul_cancel₀ _ (R _).ne'], (s.1.trans s.2).le⟩)
  have D : ∀ l, (c (π (l + 2)) - coord q c (π (l + 1)) (π (l + 2))) = 0 ∨ 0 ≤ ⟪∑ m, q (π (l + 1)) m • p m - ∑ m, q (π l) m • p m, p (π l) - p (π (l + 2))⟫ := fun l => by
    obtain ⟨n1, n2, n3⟩ := N l
    rw [right_difference hr]
    rcases cases l with a | a | high
    · exact .inl (by rw [coord, min_eq_left ((le_div_iff₀ (R _)).2 a), sub_self])
    · exact .inr (by linarith)
    · by_cases a : c (π (l + 2)) * (∑ m, q (π (l + 1)) m - 1) ≤ q (π (l + 1)) (π (l + 2)) - 1
      · exact .inl (by rw [coord, min_eq_left ((le_div_iff₀ (R _)).2 a), sub_self])
      refine .inr ?_
      by_contra! C
      have low := corner_low hp S' hH hr (fun h => hN h.self) n1 n2 n3 (big2 l).le (by linarith [small l, mul_pos (S'.c_pos (π l)) (R (π (l + 1)))]) (close_minor S' n3 n2 (not_le.1 a).le)
      exact hN (cycle_edge hp S' hH hr n1 n2 n3 (large l) (big l) (small' l) (small2 l) high low (by linarith))
  have t0 : ∀ l ∈ Finset.univ, 0 ≤ G l * ((c (π (l + 2)) - coord q c (π (l + 1)) (π (l + 2))) * ⟪∑ m, q (π (l + 1)) m • p m - ∑ m, q (π l) m • p m, p (π l) - p (π (l + 2))⟫) := fun l _ => by
    rcases D l with e | e
    · rw [e, zero_mul, mul_zero]
    · exact mul_nonneg (G0 l).le (mul_nonneg (pos l) e)
  rcases hs.lt_or_eq with s | s
  · exact absurd (T' s) (Finset.sum_nonneg t0).not_gt
  · obtain ⟨l, hl⟩ := ne s
    have z := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg t0).1 (le_antisymm T (Finset.sum_nonneg t0)) l (Finset.mem_univ l))).resolve_left (G0 l).ne'
    have z' := (mul_eq_zero.1 z).resolve_left (sub_pos.2 (coord_lt S' (N l).1 (N l).2.1 (N l).2.2 s)).ne'
    rw [right_difference hr] at z'
    exact hl (by linarith)

/-- An example for `threeLargeCoefficientsInACycleIsLocallyRupert`: no angle at the tip is obtuse, and the lengths are arbitrary. -/
theorem threeRows_all (hp : LinearIndependent ℝ p) (ha : ∀ l m, 0 ≤ ⟪p l, p m⟫) : IsLocallyRupert (tipAndTwoTriangles p threeRows) := by
  refine threeLargeCoefficientsInACycleIsLocallyRupert p threeRows _ _ _ 1 hp threeRows_faces threeRows_top ha (fun l => ?_) (fun l => ?_) <;> fin_cases l <;> norm_num [threeRows, Fin.sum_univ_three]

theorem closeRows_top (l : Fin 3) : (![0, 2 / 3, 2 / 3] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![0, 2 / 3, 2 / 3] : Fin 3 → ℝ) m * closeRows l m = 1 := by
  fin_cases l <;> norm_num [closeRows, Fin.sum_univ_three]

/-- An example for `largeCoefficientAndALowCornerIsLocallyRupert`, with `k = 1`. -/
theorem closeRows_long (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (long : 2 * ⟪p 0, p 0⟫ ≤ ⟪p 1, p 1⟫) : IsLocallyRupert (tipAndTwoTriangles p closeRows) := by
  refine largeCoefficientAndALowCornerIsLocallyRupert p closeRows _ _ _ 2 0 1 hp closeRows_faces closeRows_top hr (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_
  on_goal 4 => simp only [closeRows, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  all_goals norm_num [closeRows, Fin.sum_univ_three]

/-- An example for `threeLargeCoefficientsInACycleWithCasesIsLocallyRupert`: three perpendicular edges of any lengths. The third case is needed for `l = 1`. -/
theorem closeRows_all (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p closeRows) := by
  refine threeLargeCoefficientsInACycleWithCasesIsLocallyRupert p closeRows _ _ _ 1 hp closeRows_faces closeRows_top hr (fun l => ?_) (fun l => ?_) (fun h => ?_) fun l => ?_
  · fin_cases l <;> norm_num [closeRows]
  · fin_cases l <;> norm_num [closeRows]
  · norm_num [Fin.sum_univ_three] at h
  · fin_cases l
    · exact .inl (by norm_num [closeRows, Fin.sum_univ_three])
    · exact .inr (.inr (by norm_num))
    · exact .inl (by norm_num [closeRows, Fin.sum_univ_three])

end Statement

end MinimalityExtra.LargeCycle
