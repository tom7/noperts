module

public import MinimalityExtra.LargeCycle

/-!
# Three coefficients larger than one in a cycle: a sum with weights

The setting is that of `MinimalityExtra.LargeCycle`. Let `w = ∑ m, c m • p m`, `s = 1 - ∑ m, c m`, and `V l = w + s • p l`.

- `split`: `A i` is a multiple of `V j`, plus a point of the line through `p j` and `p k`. `weights`: if the inequality of the edge from `A l` to `A (l + 1)` has the weight `⟪V (l + 1), V (l + 2)⟫`, then the multiples cancel. `weighted`: this sum for a solid.
- `view_angle`: the remaining terms are positive if no angle at the tip is obtuse. `cycle_all`: the main result, also for lower tips (`Every`).
- `right_bracket`, `right_weighted`: the same sum for right angles, when a coefficient can be close to one.
- `edge_point`: the view over a point of the edge from `A k` to `A i`. `close_rows`: the view through two piercing points, which exists if a coefficient is close to one.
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

/-! ## A view next to the point where an edge meets the plane of `p j` -/

/-- **The view over a point of the edge from `A k` to `A i`.** At this point the coordinate of `p j` is `1`. The direction from `p j` to it has the coordinates `a` and `b` for `p i` and `p k`. Next to it the outline is `p i`, `p k`, `A i`, `A k`. So `p i` is not higher than `p k`. -/
theorem edge_point (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (ha : ∀ l m, 0 ≤ ⟪p l, p m⟫) (hN : ¬ Every p q) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l1 : 1 < q k i) (l2 : 1 < q i j) (s1 : q j i ≤ 1) (s2 : q k j ≤ 1)
    {a b : ℝ} (ea : a = (1 - q k j) * q i i + (q i j - 1) * q k i) (eb : b = (1 - q k j) * q i k + (q i j - 1) * q k k) (N : 0 < b + a * n k i) (hv : v = a • p i + b • p k) :
    ⟪p i, v⟫ ≤ ⟪p k, v⟫ ∧ ⟪∑ m, q i m • p m, v⟫ ≤ ⟪p k, v⟫ ∧ ⟪∑ m, q i m • p m, v⟫ ≤ ⟪∑ m, q k m • p m, v⟫ := by
  have ni : 0 < n i k := (face_signs S hij hjk hik s1 l1).2
  have nj : 0 < n j i := (face_signs S hjk hik.symm hij.symm s2 l2).2
  have nj1 := (S.face j i hij.symm).1
  have b0 : 0 < b := by rw [eb]; exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (S.pos i k).le) (mul_pos (by linarith) (S.pos k k))
  have a0 : 0 < a := by rw [ea]; exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (S.pos i i).le) (mul_pos (by linarith) (S.pos k i))
  have F : ∀ F : Fin 3 → ℝ, F i * a + F k * b = (1 - q k j) * ∑ m, F m * q i m + (q i j - 1) * ∑ m, F m * q k m - F j * (q i j - q k j) := fun F => by
    rw [sum_three hij hjk hik fun m => F m * q i m, sum_three hij hjk hik fun m => F m * q k m, ea, eb]; ring
  have ab : a + b = (1 - q k j) * ∑ m, q i m + (q i j - 1) * ∑ m, q k m - (q i j - q k j) := by have := F fun _ => 1; simpa only [one_mul] using this
  have fj : n j i * a + n j k * b = 0 := by rw [F, (S.face j i hij.symm).2, (S.face j k hjk).2, S.one]; ring
  have top : 0 < h i * a + h k * b := by
    rw [F, (hh i).2, (hh k).2]
    have := mul_pos (sub_pos.2 (hh j).1) (sub_pos.2 (s2.trans_lt l2)); linarith
  have mi : 0 < a - c i * (a + b) := by
    have d := S.diag i
    have o := mul_pos (sub_pos.2 l2) (sub_pos.2 (S.off i k hik))
    have : a - c i * (a + b) = (q i j - 1) * (q k i - c i * (∑ m, q k m - 1)) := by rw [ab, ea]; linear_combination -(1 - q k j) * d
    rw [this]; exact o
  have mk : 0 ≤ b - c k * (a + b) := by
    have d := S.diag k
    have o := mul_nonneg (sub_nonneg.2 s2) (sub_pos.2 (S.off k i hik.symm)).le
    have : b - c k * (a + b) = (1 - q k j) * (q i k - c k * (∑ m, q i m - 1)) := by rw [ab, eb]; linear_combination -(q i j - 1) * d
    rw [this]; exact o
  have ge : 0 < n i i * a + n i k * b := by rw [S.one]; positivity
  have gk : 0 < n k i * a + n k k * b := by rw [S.one]; linarith
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / n j i := ⟨_, rfl⟩
  have z1 : 1 < z := by rw [hz, lt_div_iff₀ nj]; linarith
  have zn : n j i * z = 1 := by rw [hz]; exact mul_one_div_cancel nj.ne'
  have all : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ ⟪p i, v + s • (p j - z • p i)⟫ ≤ ⟪p k, v + s • (p j - z • p i)⟫ ∧ ⟪∑ m, q i m • p m, v + s • (p j - z • p i)⟫ ≤ ⟪p k, v + s • (p j - z • p i)⟫ ∧
      ⟪∑ m, q i m • p m, v + s • (p j - z • p i)⟫ ≤ ⟪∑ m, q k m • p m, v + s • (p j - z • p i)⟫ := by
    filter_upwards [self_mem_nhdsWithin, near_pos (-z) a0, near_pos (-z - c i * (1 - z)) mi, near_pos (-1 - c j * (z - 1)) (mul_pos (S.c_pos j) (add_pos a0 b0)),
      near_pos (n i j - n i i * z) ge, near_pos (n k j - n k i * z) gk, near_pos (h j - h i * z) top] with s s0 e1 e2 e3 e4 e5 e6
    have s0 : 0 < s := s0
    obtain ⟨r, r1, r2, r3⟩ := exists_three hij hjk hik (a - s * z) s b
    have E : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = F i * (a - s * z) + F j * s + F k * b := fun F => by rw [sum_three hij hjk hik fun l => F l * r l, r1, r2, r3]
    have E1 : ∑ l, r l = (a - s * z) + s + b := by rw [sum_three hij hjk hik r, r1, r2, r3]
    have hz' := mul_pos s0 (sub_pos.2 z1)
    have V : View n c h j i k r := by
      refine ⟨by rw [r2]; exact s0.le, by rw [r2, E1]; linarith, by rw [r1, E1]; linarith, ?_, ?_, ?_, ?_, ?_⟩
      · rw [r3, E1]; have := mul_pos (S.c_pos k) hz'; linarith
      · rw [E, S.one]; have : n j i * (a - s * z) + 1 * s + n j k * b = 0 := by linear_combination fj - s * zn
        exact this.le
      · rw [E]; linarith
      · rw [E]; linarith
      · rw [E]; linarith
    have hu : v + s • (p j - z • p i) = ∑ l, r l • p l := by rw [sum_vec hij hjk hik fun l => r l • p l, r1, r2, r3, hv]; module
    have up : ⟪p i, v + s • (p j - z • p i)⟫ < ⟪∑ m, q k m • p m, v + s • (p j - z • p i)⟫ := by
      have e : ∑ m, q k m • p m - p i = (q k i - 1) • p i + q k j • p j + q k k • p k := by rw [sum_vec hij hjk hik fun m => q k m • p m]; module
      have e' : v + s • (p j - z • p i) = (a - s * z) • p i + s • p j + b • p k := by rw [hv]; module
      rw [← sub_pos, ← inner_sub_left, e, e']
      exact inner_pos ha (real_inner_self_pos.2 (hp.ne_zero k)) (by linarith) (S.pos k j).le (S.pos k k) (by linarith) s0.le b0
    obtain ⟨k1, k2⟩ := view_row hp S hh hij.symm hik hjk hN V (by rw [r2]; exact s0) hu
    rcases le_total (q k j * (q i k + q i i - 1)) (q i j * (q k k + q k i - 1)) with D | D
    · obtain ⟨⟨a, b⟩, -, d⟩ := k1 D
      exact ⟨s0, a, b, d⟩
    · exact absurd up (k2 D).1.2.not_gt
  exact ⟨limit (all.mono fun _ x => x.2.1), limit (all.mono fun _ x => x.2.2.1), limit (all.mono fun _ x => x.2.2.2)⟩

/-- **Two large coefficients, right angles.** If `A i` is not lower than the tip in the direction `p i - p k`, then `p i` is too high at the view of `edge_point`. -/
theorem edge_point_right (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l1 : 1 < q k i) (l2 : 1 < q i j) (s1 : q j i ≤ 1) (s2 : q k j ≤ 1)
    (N : 0 < (1 - q k j) * q i k + (q i j - 1) * q k k + ((1 - q k j) * q i i + (q i j - 1) * q k i) * n k i) (W : q i k * ⟪p k, p k⟫ ≤ q i i * ⟪p i, p i⟫) : Every p q := by
  by_contra hN
  have Wk : 0 < ⟪p k, p k⟫ := real_inner_self_pos.2 (hp.ne_zero k)
  have Wi : 0 < ⟪p i, p i⟫ := real_inner_self_pos.2 (hp.ne_zero i)
  have k1 := (edge_point hp S hh (nonobtuse hr) hN hij hjk hik l1 l2 s1 s2 rfl rfl N rfl).1
  simp only [inner_add_right, real_inner_smul_right, hr i k hik, hr k i hik.symm] at k1
  have m := mul_lt_mul_of_pos_right (minor S hik) Wi
  have k2 : q k k * ⟪p k, p k⟫ < q k i * ⟪p i, p i⟫ := by
    refine lt_of_mul_lt_mul_left (a := q i k) ?_ (S.pos i k).le
    have := mul_le_mul_of_nonneg_left W (S.pos k k).le
    linarith
  have k3 := mul_pos (sub_pos.2 l2) (sub_pos.2 k2)
  have k4 := mul_nonneg (sub_nonneg.2 s2) (sub_nonneg.2 W)
  linarith

/-- **The heights at a coefficient close to one.** This is the view through the piercing points of the edges `i` and `j`, and it exists exactly because `q i j` is close to one. All lengths and angles. -/
theorem close_rows (hp : LinearIndependent ℝ p) (S : Shape q n c) (hN : ¬ Every p q) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (small : q j i - 1 < c i * (∑ m, q j m - 1)) (close : q i j - 1 < c j * (∑ m, q i m - 1))
    (hv : v = c i • p i + c j • p j + (1 - c i - c j) • p k) : (⟪p i, v⟫ ≤ ⟪p k, v⟫ ∧ ⟪p j, v⟫ ≤ ⟪p k, v⟫) ∧ ⟪p i, v⟫ ≤ ⟪∑ m, q k m • p m, v⟫ ∧ ⟪p j, v⟫ ≤ ⟪∑ m, q k m • p m, v⟫ := by
  have di := S.diag i
  have dj := S.diag j
  have ei : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have ej : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have Ri := Shape.R_pos S i
  refine pierce_row hp S hij hjk hik hN ?_ ?_ hv <;> linarith

/-! ## The statements -/

section Statement

theorem _root_.MinimalityExtra.threeLargeCoefficientsInACycleIsLocallyRupert : ThreeLargeCoefficientsInACycleIsLocallyRupert := by
  intro p q b c H π hp S hH ha large small
  exact (cycle_all hp (shape_of S) hH ha large small).self

theorem _root_.MinimalityExtra.twoLargeCoefficientsWithAViewOverAnEdgeIsLocallyRupert : TwoLargeCoefficientsWithAViewOverAnEdgeIsLocallyRupert := by
  intro p q b c H i j k hp S hH hr hij hjk hik l1 l2 s1 s2 N W
  exact (edge_point_right hp (shape_of S) hH hr hij hjk hik l1 l2 s1 s2 N W).self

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
    rcases cases l with a | a | ⟨a1, a2⟩
    · exact .inl (by rw [coord, min_eq_left ((le_div_iff₀ (R _)).2 a), sub_self])
    · exact .inr (by linarith)
    · refine .inr ?_
      by_contra! C
      have a2 : q (π l) (π l) * ⟪p (π l), p (π l)⟫ < q (π l) (π (l + 2)) * ⟪p (π (l + 2)), p (π (l + 2))⟫ := by
        rcases a2 with a2 | a2
        · exact a2
        · by_contra! W
          exact hN (edge_point_right hp S' hH hr n3.symm n1 n2.symm (big2 l) (large l) (small l) (small' l) a2 W).self
      exact hN (cycle_edge hp S' hH hr n1 n2 n3 (large l) (big l) (small' l) (small2 l) a1 (by linarith) (by linarith))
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

/-- An example for `twoLargeCoefficientsWithAViewOverAnEdgeIsLocallyRupert`. -/
theorem closeRows_long (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (long : 2 * ⟪p 0, p 0⟫ ≤ ⟪p 1, p 1⟫) : IsLocallyRupert (tipAndTwoTriangles p closeRows) := by
  refine twoLargeCoefficientsWithAViewOverAnEdgeIsLocallyRupert p closeRows _ _ _ 1 2 0 hp closeRows_faces closeRows_top hr (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  on_goal 6 => simp only [closeRows, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  all_goals norm_num [closeRows]

/-- An example for `threeLargeCoefficientsInACycleWithCasesIsLocallyRupert`: three perpendicular edges of any lengths. The third case is needed for `l = 1`. -/
theorem closeRows_all (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p closeRows) := by
  refine threeLargeCoefficientsInACycleWithCasesIsLocallyRupert p closeRows _ _ _ 1 hp closeRows_faces closeRows_top hr (fun l => ?_) (fun l => ?_) (fun h => ?_) fun l => ?_
  · fin_cases l <;> norm_num [closeRows]
  · fin_cases l <;> norm_num [closeRows]
  · norm_num [Fin.sum_univ_three] at h
  · fin_cases l
    · exact .inl (by norm_num [closeRows, Fin.sum_univ_three])
    · exact .inr (.inr ⟨by norm_num, .inr (by norm_num [closeRows])⟩)
    · exact .inl (by norm_num [closeRows, Fin.sum_univ_three])

end Statement

end MinimalityExtra.LargeCycle
