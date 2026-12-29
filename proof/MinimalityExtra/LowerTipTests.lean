module

public import MinimalityExtra.LowerTips
public import MinimalityExtra

/-!
# Tests for tips below a right-angled point

- `level_main`, `level_test`, `level_all`: the direction `p 1 - r • p 2` and the level line of `p 0`.
- `four_main`: a view between three edge views.
- `altitude_main`: the altitude in a face at the tip, if the base has a right or obtuse angle.
- `cyclic_low`: cyclic coefficients. `turned_first` and `equal_first` look along `p 2 - p 1`.
- `seven`, `nine`, `cyclic_lower`, `wide`: the conditions can hold together. -/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LowerTips

open TipPiercing LargeCoordinates
open TipGoesDown (low low_independent low_sum image_low)

variable {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c h t v w : Fin 3 → ℝ} {i j k : Fin 3} {r : ℝ}

/-! ## The level line of a vertex next to the tip -/

/-- The determinant of three vectors in coordinates. -/
def d3 (a b v : Fin 3 → ℝ) : ℝ := a 0 * (b 1 * v 2 - b 2 * v 1) - a 1 * (b 0 * v 2 - b 2 * v 0) + a 2 * (b 0 * v 1 - b 1 * v 0)

theorem det_dir (a b v : Fin 3 → ℝ) : det3 (dir p a) (dir p b) (dir p v) = d3 a b v * det3 (p 0) (p 1) (p 2) := by
  simp only [dir, Fin.sum_univ_three, det_lin, d3]

/-- The outline goes from `p 0` over the tip or `p 1` to `p 2`, and back over `A 1`. The level line of `p 0` ends on the edge before `p 2`. -/
theorem level_main (V : Valid p q n c h t) (hD : 0 < det3 (p 0) (p 1) (p 2)) (T1 : T t 1 v < 0) (T0 : T t 0 v ≠ 0) (T2 : T t 2 v ≠ 0) (F0 : 0 < F c 0 v) (F2 : 0 < F c 2 v) (F1 : F c 1 v < 0) (G0 : 0 < G n 0 v)
    (G2 : 0 < G n 2 v ∨ G n 2 v < 0 ∧ 0 < M h v ∧ ⟪pt p q t 3 - pt p q t 0, dir p v⟫ < 0) (u6 : 0 < ⟪pt p q t 6 - pt p q t 0, dir p v⟫) (u1 : 0 < ⟪pt p q t 1 - pt p q t 0, dir p v⟫)
    (u2 : ⟪pt p q t 2 - pt p q t 0, dir p v⟫ < 0) (u4 : ⟪pt p q t 4 - pt p q t 0, dir p v⟫ < 0) (A : ∀ P : Fin 7, P = 1 ∨ P = 4 ∨ P = 6 → d3 (co q t 2 - co q t 1) (co q t P - co q t 0) v ≤ 0)
    (B : 0 < T t 0 v → ∀ P : Fin 7, P = 1 ∨ P = 4 ∨ P = 6 → d3 (co q t 2 - co q t 6) (co q t P - co q t 0) v ≤ 0) : IsLocallyRupert (univ.image (pt p q t)) := by
  have E := V.edges hD
  have hx := V.injective
  have dt : ∀ a b e, d3 (co q t b - co q t a) (co q t e - co q t 0) v ≤ 0 → det3 (pt p q t b - pt p q t a) (pt p q t e - pt p q t 0) (dir p v) ≤ 0 := fun a b e h => by
    simp only [pt, dir_sub, det_dir]; exact mul_nonpos_of_nonpos_of_nonneg h hD.le
  have z : dir p (0 : Fin 3 → ℝ) = 0 := by simp [dir]
  have s40 := (E.e40 v 0).1 (.inl G0) (.inl F1)
  have A1 := dt 1 2 1 (A 1 (.inl rfl))
  have A4 := dt 1 2 4 (A 4 (.inr (.inl rfl)))
  have A6 := dt 1 2 6 (A 6 (.inr (.inr rfl)))
  -- the side of the outline over the tip, and then the other side
  rcases T0.lt_or_gt with T0 | T0 <;> rcases T2.lt_or_gt with T2 | T2
  · have s01 := (E.e01 v 0).1 (.inl F2) (.inl T2)
    have s12 := (E.e12 v 0).1 (.inl F0) (.inl T0)
    rcases G2 with G2 | ⟨G2, M0, u3⟩
    · have s24 := (E.e24 v 0).1 (.inl G2) (.inl F1)
      rw [z] at *
      refine level_line (k := 0) (a := 1) (l := ![0, 1, 2, 4]) hx (by decide) (fun i => by fin_cases i; exacts [s01, s12, s24, s40]) (by norm_num) (by norm_num) ?_ ?_ A1 A4 <;>
        (intro i h1; fin_cases i <;> first | exact absurd h1 (by decide) | (intro h2; exact absurd h2 (by decide)) | assumption | (intro _; assumption))
    · have s23 := (E.e32 v 0).2 (.inl F0) (.inl G2)
      have s34 := (E.e34 v 0).1 (.inl M0) (.inl G2)
      rw [z] at *
      refine level_line (k := 1) (a := 1) (l := ![0, 1, 2, 3, 4]) hx (by decide) (fun i => by fin_cases i; exacts [s01, s12, s23, s34, s40]) (by norm_num) (by norm_num) ?_ ?_ A1 A4 <;>
        (intro i h1; fin_cases i <;> first | exact absurd h1 (by decide) | (intro h2; exact absurd h2 (by decide)) | assumption | (intro _; assumption))
  · have s06 := (E.e60 v 0).2 (.inl T2) (.inl T1)
    have s61 := (E.e61 v 0).1 (.inl T2) (.inl T0)
    have s12 := (E.e12 v 0).1 (.inl F0) (.inl T0)
    rcases G2 with G2 | ⟨G2, M0, u3⟩
    · have s24 := (E.e24 v 0).1 (.inl G2) (.inl F1)
      rw [z] at *
      refine level_line (k := 1) (a := 2) (l := ![0, 6, 1, 2, 4]) hx (by decide) (fun i => by fin_cases i; exacts [s06, s61, s12, s24, s40]) (by norm_num) (by norm_num) ?_ ?_ A6 A4 <;>
        (intro i h1; fin_cases i <;> first | exact absurd h1 (by decide) | (intro h2; exact absurd h2 (by decide)) | assumption | (intro _; assumption))
    · have s23 := (E.e32 v 0).2 (.inl F0) (.inl G2)
      have s34 := (E.e34 v 0).1 (.inl M0) (.inl G2)
      rw [z] at *
      refine level_line (k := 2) (a := 2) (l := ![0, 6, 1, 2, 3, 4]) hx (by decide) (fun i => by fin_cases i; exacts [s06, s61, s12, s23, s34, s40]) (by norm_num) (by norm_num) ?_ ?_ A6 A4 <;>
        (intro i h1; fin_cases i <;> first | exact absurd h1 (by decide) | (intro h2; exact absurd h2 (by decide)) | assumption | (intro _; assumption))
  all_goals
    have B1 := dt 6 2 1 (B T0 1 (.inl rfl))
    have B4 := dt 6 2 4 (B T0 4 (.inr (.inl rfl)))
    have B6 := dt 6 2 6 (B T0 6 (.inr (.inr rfl)))
    have s62 := (E.e26 v 0).2 (.inl T0) (.inl T1)
  · have s01 := (E.e01 v 0).1 (.inl F2) (.inl T2)
    have s16 := (E.e61 v 0).2 (.inl T0) (.inl T2)
    rcases G2 with G2 | ⟨G2, M0, u3⟩
    · have s24 := (E.e24 v 0).1 (.inl G2) (.inl F1)
      rw [z] at *
      refine level_line (k := 1) (a := 2) (l := ![0, 1, 6, 2, 4]) hx (by decide) (fun i => by fin_cases i; exacts [s01, s16, s62, s24, s40]) (by norm_num) (by norm_num) ?_ ?_ B1 B4 <;>
        (intro i h1; fin_cases i <;> first | exact absurd h1 (by decide) | (intro h2; exact absurd h2 (by decide)) | assumption | (intro _; assumption))
    · have s23 := (E.e32 v 0).2 (.inl F0) (.inl G2)
      have s34 := (E.e34 v 0).1 (.inl M0) (.inl G2)
      rw [z] at *
      refine level_line (k := 2) (a := 2) (l := ![0, 1, 6, 2, 3, 4]) hx (by decide) (fun i => by fin_cases i; exacts [s01, s16, s62, s23, s34, s40]) (by norm_num) (by norm_num) ?_ ?_ B1 B4 <;>
        (intro i h1; fin_cases i <;> first | exact absurd h1 (by decide) | (intro h2; exact absurd h2 (by decide)) | assumption | (intro _; assumption))
  · have s06 := (E.e60 v 0).2 (.inl T2) (.inl T1)
    rcases G2 with G2 | ⟨G2, M0, u3⟩
    · have s24 := (E.e24 v 0).1 (.inl G2) (.inl F1)
      rw [z] at *
      refine level_line (k := 0) (a := 1) (l := ![0, 6, 2, 4]) hx (by decide) (fun i => by fin_cases i; exacts [s06, s62, s24, s40]) (by norm_num) (by norm_num) ?_ ?_ B6 B4 <;>
        (intro i h1; fin_cases i <;> first | exact absurd h1 (by decide) | (intro h2; exact absurd h2 (by decide)) | assumption | (intro _; assumption))
    · have s23 := (E.e32 v 0).2 (.inl F0) (.inl G2)
      have s34 := (E.e34 v 0).1 (.inl M0) (.inl G2)
      rw [z] at *
      refine level_line (k := 1) (a := 1) (l := ![0, 6, 2, 3, 4]) hx (by decide) (fun i => by fin_cases i; exacts [s06, s62, s23, s34, s40]) (by norm_num) (by norm_num) ?_ ?_ B6 B4 <;>
        (intro i h1; fin_cases i <;> first | exact absurd h1 (by decide) | (intro h2; exact absurd h2 (by decide)) | assumption | (intro _; assumption))

theorem ev0 : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin

/-- A condition that is strict at `0` holds next to `0`. -/
theorem ev {g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g 0) : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < g a := nhdsWithin_le_nhds ((hg.tendsto 0).eventually (lt_mem_nhds h))

/-- The coordinate `0` of the direction at the new tip: Either it is positive, or the level line can end on the edge from the tip to `p 2`. -/
theorem level_zero {q0 q1 q2 t0 t1 t2 : ℝ} (r1 : r < 1) (F0 : t0 + t1 + t2 < 1) (r0 : 0 ≤ r) (h1 : 0 ≤ t1) (h2 : t2 + r * t1 < 1) (hq : q0 < 1) (p1 : 0 < q1) (p2 : 0 < q2) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, (1 - (t0 + t1 + t2)) * a - (1 - r - a) * t0 < 0 ∨ 0 < (1 - (t0 + t1 + t2)) * a - (1 - r - a) * t0 ∧
      (-t0 * (-r) - -t1 * ((-1) * (-r)) + (1 - t2) * (-1 + a) ≤ 0 ∧ -t0 * (q1 * (-r) - q2) - -t1 * ((q0 - 1) * (-r) + q2 * a) + (1 - t2) * ((q0 - 1) + q1 * a) ≤ 0 ∧
        -t0 * (t1 * (-r) - t2) - -t1 * ((t0 - 1) * (-r) + t2 * a) + (1 - t2) * ((t0 - 1) + t1 * a) ≤ 0) := by
  rcases lt_or_ge 0 t0 with h0 | h0
  · filter_upwards [ev (g := fun a => (1 - r - a) * t0 - (1 - (t0 + t1 + t2)) * a) (by fun_prop) (by simpa using mul_pos (sub_pos.2 r1) h0)] with a ha
    exact .inl (by linarith)
  · have k1 : 0 < 1 - t2 - r * t1 := by linarith
    have k2 := mul_nonneg r0 (neg_nonneg.2 h0)
    have k3 := mul_nonneg (mul_pos p1 one_pos).le k2
    have k4 := mul_nonneg p2.le (neg_nonneg.2 h0)
    have k5 := mul_pos k1 (sub_pos.2 hq)
    have k6 := mul_nonneg (sub_pos.2 r1).le h1
    filter_upwards [ev0, ev (g := fun a => 1 - r - a) (by fun_prop) (by simpa using r1), ev (g := fun a => -(-t0 * (-r) - -t1 * ((-1) * (-r)) + (1 - t2) * (-1 + a))) (by fun_prop) (by linarith),
      ev (g := fun a => -(-t0 * (q1 * (-r) - q2) - -t1 * ((q0 - 1) * (-r) + q2 * a) + (1 - t2) * ((q0 - 1) + q1 * a))) (by fun_prop) (by linarith),
      ev (g := fun a => -(-t0 * (t1 * (-r) - t2) - -t1 * ((t0 - 1) * (-r) + t2 * a) + (1 - t2) * ((t0 - 1) + t1 * a))) (by fun_prop) (by linarith)] with a a0 a1 a2 a3 a4
    exact .inr ⟨by linarith [mul_pos (sub_pos.2 F0) (a0), mul_nonneg a1.le (neg_nonneg.2 h0)], by linarith, by linarith, by linarith⟩

/-- The coordinate `2` of the direction at the new tip is not zero. -/
theorem level_two {f t2 : ℝ} (f0 : 0 < f) (r0 : 0 < r) : ∀ᶠ a : ℝ in 𝓝[>] 0, f * r - (1 - r - a) * t2 ≠ 0 := by
  rcases lt_trichotomy (f * r - (1 - r) * t2) 0 with e | e | e
  · filter_upwards [ev (g := fun a => (1 - r - a) * t2 - f * r) (by fun_prop) (by linarith)] with a ha h
    linarith
  · have t0 : t2 ≠ 0 := fun h => by rw [h] at e; linarith [mul_pos f0 r0]
    filter_upwards [ev0] with a ha h
    exact mul_ne_zero ha.ne' t0 (by linarith)
  · filter_upwards [ev (g := fun a => f * r - (1 - r - a) * t2) (by fun_prop) (by linarith)] with a ha h
    linarith

/-- **The test with the direction `p 1 - r • p 2`**, for `r < 1`. -/
theorem level_test (V : Valid p q n c h t) (hD : 0 < det3 (p 0) (p 1) (p 2)) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (r0 : 0 < r) (r1 : r < 1) (h0 : t 0 < 1) (h1 : 0 ≤ t 1) (h2 : t 2 + r * t 1 < 1) (hc : c 1 * (1 - r) < 1)
    (hq : q 1 0 < 1) (g0 : 0 < n 0 1 - r * n 0 2) (a4 : q 1 1 * ‖p 1‖ ^ 2 - r * (q 1 2 * ‖p 2‖ ^ 2) < 0)
    (e : 0 < n 2 1 - r ∨ n 2 1 - r < 0 ∧ 0 < h 1 - r * h 2 ∧ q 0 1 * ‖p 1‖ ^ 2 - r * (q 0 2 * ‖p 2‖ ^ 2) < 0) (lev : r * (t 2 * ‖p 2‖ ^ 2) ≤ t 1 * ‖p 1‖ ^ 2) : IsLocallyRupert (univ.image (pt p q t)) := by
  have W : ∀ l, 0 < ‖p l‖ ^ 2 := fun l => pow_pos (norm_pos_iff.2 (V.ind.ne_zero l)) 2
  have S := V.shape
  have F0 := V.F0
  rw [Fin.sum_univ_three] at F0
  have e' : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < n 2 1 - r - a * n 2 0 ∨ n 2 1 - r - a * n 2 0 < 0 ∧ 0 < h 1 - r * h 2 - a * h 0 ∧ q 0 1 * ‖p 1‖ ^ 2 - r * (q 0 2 * ‖p 2‖ ^ 2) - a * ((q 0 0 - 1) * ‖p 0‖ ^ 2) < 0 := by
    rcases e with e | ⟨e1, e2, e3⟩
    · filter_upwards [ev (g := fun a => n 2 1 - r - a * n 2 0) (by fun_prop) (by simpa using e)] with a ha
      exact .inl ha
    · filter_upwards [ev (g := fun a => -(n 2 1 - r - a * n 2 0)) (by fun_prop) (by linarith), ev (g := fun a => h 1 - r * h 2 - a * h 0) (by fun_prop) (by linarith),
        ev (g := fun a => -(q 0 1 * ‖p 1‖ ^ 2 - r * (q 0 2 * ‖p 2‖ ^ 2) - a * ((q 0 0 - 1) * ‖p 0‖ ^ 2))) (by fun_prop) (by linarith)] with a h1 h2 h3
      exact .inr ⟨by linarith, h2, by linarith⟩
  obtain ⟨a, a0, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2⟩ := (ev0.and ((ev (g := fun a => 1 - r - a) (by fun_prop) (by simpa using r1)).and
    ((ev (g := fun a => 1 - c 1 * (1 - r - a)) (by fun_prop) (by linarith)).and ((ev (g := fun a => n 0 1 - r * n 0 2 - a) (by fun_prop) (by linarith)).and
    (e'.and ((ev (g := fun a => -(q 1 1 * ‖p 1‖ ^ 2 - r * (q 1 2 * ‖p 2‖ ^ 2) - a * ((q 1 0 - 1) * ‖p 0‖ ^ 2))) (by fun_prop) (by linarith)).and
    ((ev (g := fun a => r * ‖p 2‖ ^ 2 - a * ‖p 0‖ ^ 2) (by fun_prop) (by simpa using mul_pos r0 (W 2))).and
    ((level_zero (q0 := q 1 0) (q1 := q 1 1) (q2 := q 1 2) (t0 := t 0) (t1 := t 1) (t2 := t 2) r1 F0 r0.le h1 h2 hq (S.pos 1 1) (S.pos 1 2)).and
    ((level_two (f := 1 - (t 0 + t 1 + t 2)) (t2 := t 2) (sub_pos.2 F0) r0).and
    ((ev (g := fun a => (1 - r) * (1 - q 1 0) - a * (q 1 1 + q 1 2)) (by fun_prop) (by simpa using mul_pos (sub_pos.2 r1) (sub_pos.2 hq))).and
    ((ev (g := fun a => (1 - r) * (1 - t 0) - a * (t 1 + t 2)) (by fun_prop) (by simpa using mul_pos (sub_pos.2 r1) (sub_pos.2 h0))).and
    (ev (g := fun a => (1 - (t 0 + t 1 + t 2)) + (1 - r - a) * t 1) (by fun_prop) (by linarith [mul_nonneg (sub_pos.2 r1).le h1]))))))))))))).exists
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, v = ![-a, 1, -r] := ⟨_, rfl⟩
  have v0 : v 0 = -a := by rw [hv]; rfl
  have v1 : v 1 = 1 := by rw [hv]; rfl
  have v2 : v 2 = -r := by rw [hv]; rfl
  have eT0 : T t 0 v = (1 - (t 0 + t 1 + t 2)) * a - (1 - r - a) * t 0 := by rw [T, Fin.sum_univ_three, Fin.sum_univ_three, v0, v1, v2]; ring
  have eT2 : T t 2 v = (1 - (t 0 + t 1 + t 2)) * r - (1 - r - a) * t 2 := by rw [T, Fin.sum_univ_three, Fin.sum_univ_three, v0, v1, v2]; ring
  have H : ∀ b, ⟪pt p q t b - pt p q t 0, dir p v⟫ = (co q t b 0 - 1) * -a * ‖p 0‖ ^ 2 + co q t b 1 * ‖p 1‖ ^ 2 - r * (co q t b 2 * ‖p 2‖ ^ 2) := fun b => by
    rw [height hr, Fin.sum_univ_three, v0, v1, v2, show co q t 0 0 = 1 from rfl, show co q t 0 1 = 0 from rfl, show co q t 0 2 = 0 from rfl]; ring
  refine level_main (v := v) V hD ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [T, Fin.sum_univ_three, Fin.sum_univ_three, v0, v1, v2]; linarith
  · rw [eT0]; exact b7.elim (fun h => h.ne) fun h => h.1.ne'
  · rw [eT2]; exact b8
  · rw [F, Fin.sum_univ_three, v0, v1, v2]; linarith [mul_pos (S.c_pos 0) b1]
  · rw [F, Fin.sum_univ_three, v0, v1, v2]; linarith [mul_pos (S.c_pos 2) b1]
  · rw [F, Fin.sum_univ_three, v0, v1, v2]; linarith
  · rw [G, Fin.sum_univ_three, v0, v1, v2, S.one]; linarith
  · rw [G, M, Fin.sum_univ_three, Fin.sum_univ_three, v0, v1, v2, S.one, H]
    change _ ∨ _ ∧ _ ∧ (q 0 0 - 1) * -a * _ + q 0 1 * _ - r * (q 0 2 * _) < 0
    exact b4.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
  · rw [H]; change 0 < (t 0 - 1) * -a * _ + t 1 * _ - r * (t 2 * _)
    linarith [mul_pos (mul_pos (sub_pos.2 h0) a0) (W 0)]
  · rw [H]; change 0 < (0 - 1) * -a * _ + 1 * _ - r * (0 * _)
    linarith [mul_pos a0 (W 0), W 1]
  · rw [H]; change (0 - 1) * -a * _ + 0 * _ - r * (1 * _) < 0
    linarith
  · rw [H]; change (q 1 0 - 1) * -a * _ + q 1 1 * _ - r * (q 1 2 * _) < 0
    linarith
  · rintro P (rfl | rfl | rfl)
    · change (0 - 0) * ((1 - 0) * v 2 - (0 - 0) * v 1) - (0 - 1) * ((0 - 1) * v 2 - (0 - 0) * v 0) + (1 - 0) * ((0 - 1) * v 1 - (1 - 0) * v 0) ≤ 0
      rw [v0, v1, v2]; linarith
    · change (0 - 0) * ((q 1 1 - 0) * v 2 - (q 1 2 - 0) * v 1) - (0 - 1) * ((q 1 0 - 1) * v 2 - (q 1 2 - 0) * v 0) + (1 - 0) * ((q 1 0 - 1) * v 1 - (q 1 1 - 0) * v 0) ≤ 0
      rw [v0, v1, v2]; linarith
    · change (0 - 0) * ((t 1 - 0) * v 2 - (t 2 - 0) * v 1) - (0 - 1) * ((t 0 - 1) * v 2 - (t 2 - 0) * v 0) + (1 - 0) * ((t 0 - 1) * v 1 - (t 1 - 0) * v 0) ≤ 0
      rw [v0, v1, v2]; linarith
  · intro k0
    rw [eT0] at k0
    obtain ⟨-, k1, k2, k3⟩ := b7.resolve_left (by linarith)
    rintro P (rfl | rfl | rfl)
    · change (0 - t 0) * ((1 - 0) * v 2 - (0 - 0) * v 1) - (0 - t 1) * ((0 - 1) * v 2 - (0 - 0) * v 0) + (1 - t 2) * ((0 - 1) * v 1 - (1 - 0) * v 0) ≤ 0
      rw [v0, v1, v2]; linarith
    · change (0 - t 0) * ((q 1 1 - 0) * v 2 - (q 1 2 - 0) * v 1) - (0 - t 1) * ((q 1 0 - 1) * v 2 - (q 1 2 - 0) * v 0) + (1 - t 2) * ((q 1 0 - 1) * v 1 - (q 1 1 - 0) * v 0) ≤ 0
      rw [v0, v1, v2]; linarith
    · change (0 - t 0) * ((t 1 - 0) * v 2 - (t 2 - 0) * v 1) - (0 - t 1) * ((t 0 - 1) * v 2 - (t 2 - 0) * v 0) + (1 - t 2) * ((t 0 - 1) * v 1 - (t 1 - 0) * v 0) ≤ 0
      rw [v0, v1, v2]; linarith

/-- The case `r = 1`, and the case that the face `p 2`, `A 0`, `A 1` is edge-on: Take a smaller number `r`. -/
theorem level_all (V : Valid p q n c h t) (hD : 0 < det3 (p 0) (p 1) (p 2)) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (r0 : 0 < r) (r1 : r ≤ 1) (h0 : t 0 < 1) (h1 : 0 ≤ t 1) (h2 : t 2 + r * t 1 < 1) (hc : c 1 * (1 - r) < 1)
    (hq : q 1 0 < 1) (g0 : 0 < n 0 1 - r * n 0 2) (a4 : q 1 1 * ‖p 1‖ ^ 2 - r * (q 1 2 * ‖p 2‖ ^ 2) < 0)
    (e : 0 < n 2 1 - r ∨ 0 < h 1 - r * h 2 ∧ q 0 1 * ‖p 1‖ ^ 2 - r * (q 0 2 * ‖p 2‖ ^ 2) < 0) (lev : r * (t 2 * ‖p 2‖ ^ 2) ≤ t 1 * ‖p 1‖ ^ 2) : IsLocallyRupert (univ.image (pt p q t)) := by
  have W : ∀ l, 0 < ‖p l‖ ^ 2 := fun l => pow_pos (norm_pos_iff.2 (V.ind.ne_zero l)) 2
  have e' : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < n 2 1 - (r - a) ∨ n 2 1 - (r - a) < 0 ∧ 0 < h 1 - (r - a) * h 2 ∧ q 0 1 * ‖p 1‖ ^ 2 - (r - a) * (q 0 2 * ‖p 2‖ ^ 2) < 0 := by
    rcases le_or_gt r (n 2 1) with k | k
    · filter_upwards [ev0] with a ha
      exact .inl (by linarith [ha])
    · obtain ⟨e1, e2⟩ := e.resolve_left (by linarith)
      filter_upwards [ev (g := fun a => -(n 2 1 - (r - a))) (by fun_prop) (by linarith), ev (g := fun a => h 1 - (r - a) * h 2) (by fun_prop) (by linarith),
        ev (g := fun a => -(q 0 1 * ‖p 1‖ ^ 2 - (r - a) * (q 0 2 * ‖p 2‖ ^ 2))) (by fun_prop) (by linarith)] with a h1 h2 h3
      exact .inr ⟨by linarith, h2, by linarith⟩
  obtain ⟨a, a0, b1, b2, b3, b4, b5⟩ := (ev0.and ((ev (g := fun a => r - a) (by fun_prop) (by simpa using r0)).and
    ((ev (g := fun a => 1 - c 1 * (1 - (r - a))) (by fun_prop) (by linarith)).and ((ev (g := fun a => n 0 1 - (r - a) * n 0 2) (by fun_prop) (by linarith)).and
    ((ev (g := fun a => -(q 1 1 * ‖p 1‖ ^ 2 - (r - a) * (q 1 2 * ‖p 2‖ ^ 2))) (by fun_prop) (by linarith)).and e'))))).exists
  refine level_test V hD hr b1 (by linarith) h0 h1 (by linarith [mul_nonneg a0.le h1]) (by linarith) hq b3 (by linarith) b5 ?_
  rcases le_or_gt 0 (t 2) with k | k
  · linarith [mul_nonneg a0.le (mul_nonneg k (W 2).le)]
  · linarith [mul_nonneg b1.le (mul_nonneg (neg_pos.2 k).le (W 2).le), mul_nonneg h1 (W 1).le]

/-! ## The outline `p 0`, `A 1`, `A 0`, `p 1` with or without the tip -/

/-- The coordinates of `x 3`, `x 4`, `x 5` at the new tip are positive, up to the factor `1 - ∑ m, t m`. -/
theorem Valid.pos_low (V : Valid p q n c h t) (i l : Fin 3) : 0 < (1 - ∑ m, t m) * q i l + (∑ m, q i m - 1) * t l := by
  have R := Shape.R_pos V.shape i
  have a := mul_pos R (V.c0 l)
  by_cases e : l = i
  · subst e; rw [← V.shape.diag l]; linarith
  · linarith [mul_lt_mul_of_pos_left (V.shape.off l i e) (sub_pos.2 V.F0)]

theorem ne_line {f y : ℝ} (f0 : 0 < f) : ∀ᶠ a : ℝ in 𝓝[>] 0, f * a - y ≠ 0 := by
  rcases lt_trichotomy y 0 with e | e | e
  · filter_upwards [ev0] with a ha h
    linarith [mul_pos f0 ha]
  · filter_upwards [ev0] with a ha h
    linarith [mul_pos f0 ha]
  · filter_upwards [ev (g := fun a => y - f * a) (by fun_prop) (by linarith)] with a ha h
    linarith

/-- The view is a combination of the directions from `p 2` to `p 1`, `A 0`, `A 1` with the weights `x`, `y`, `z`. -/
theorem four_main (V : Valid p q n c h t) (hD : 0 < det3 (p 0) (p 1) (p 2)) {x y z : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (hv : v = ![y * q 0 0 + z * q 1 0, x + y * q 0 1 + z * q 1 1, y * q 0 2 + z * q 1 2 - (x + y + z)])
    (hk : y * q 0 2 + z * q 1 2 < x + y + z) (g0 : 0 ≤ x * n 0 1 + y * (∑ m, n 0 m * q 0 m) + z - (x + y + z) * n 0 2) (m0 : 0 ≤ x * h 1 + y + z - (x + y + z) * h 2)
    (g1 : z = 0 ∨ 0 < x + y + z * (∑ m, n 1 m * q 1 m) - (x + y + z) * n 1 2) (u1 : 0 < ⟪pt p q t 4 - pt p q t 0, dir p v⟫) (u2 : 0 < ⟪pt p q t 3 - pt p q t 4, dir p v⟫)
    (tip : 0 < (1 - ∑ m, t m) * v 2 + (∑ m, v m) * t 2 ∨ 0 < ⟪pt p q t 0 - pt p q t 6, dir p v⟫ ∨ 0 < ⟪pt p q t 1 - pt p q t 6, dir p v⟫) : IsLocallyRupert (univ.image (pt p q t)) := by
  have S := V.shape
  have E := V.edges hD
  have f0 := sub_pos.2 V.F0
  have R : ∀ i, ∑ m, q i m = q i 0 + q i 1 + q i 2 := fun i => Fin.sum_univ_three _
  have R0 := Shape.R_pos S 0
  have R1 := Shape.R_pos S 1
  obtain ⟨a, a0, b1, b2, b3⟩ := (ev0.and ((ev (g := fun a => 1 - n 0 2 + a * (n 0 1 - n 0 2)) (by fun_prop) (by linarith [(S.face 0 2 (by decide)).1])).and
    ((ev (g := fun a => 1 - h 2 + a * (h 1 - h 2)) (by fun_prop) (by linarith [(V.top 2).1])).and (ne_line (y := (1 - ∑ m, t m) * (q 1 2 - 1) + (∑ m, q 1 m - 1) * t 2) f0)))).exists
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = ![q 1 0, q 1 1 + a, q 1 2 - 1 - a] := ⟨_, rfl⟩
  have v0 : v 0 = y * q 0 0 + z * q 1 0 := by rw [hv]; rfl
  have v1 : v 1 = x + y * q 0 1 + z * q 1 1 := by rw [hv]; rfl
  have v2 : v 2 = y * q 0 2 + z * q 1 2 - (x + y + z) := by rw [hv]; rfl
  have w0 : w 0 = q 1 0 := by rw [hw]; rfl
  have w1 : w 1 = q 1 1 + a := by rw [hw]; rfl
  have w2 : w 2 = q 1 2 - 1 - a := by rw [hw]; rfl
  have sv : ∑ m, v m = y * (∑ m, q 0 m - 1) + z * (∑ m, q 1 m - 1) := by rw [Fin.sum_univ_three, v0, v1, v2, R, R]; ring
  have sw : ∑ m, w m = ∑ m, q 1 m - 1 := by rw [Fin.sum_univ_three, w0, w1, w2, R]; ring
  have xyz : 0 < x + y + z := by
    have := mul_nonneg y0 (S.pos 0 2).le
    have := mul_nonneg z0 (S.pos 1 2).le
    linarith
  have d0 := S.diag 0
  have d1 := S.diag 1
  have o01 := S.off 0 1 (by decide)
  have o10 := S.off 1 0 (by decide)
  have o20 := S.off 2 0 (by decide)
  have o21 := S.off 2 1 (by decide)
  have T0 : Hid (T t 0) v w := by
    have e : T t 0 v = -(y * ((1 - ∑ m, t m) * q 0 0 + (∑ m, q 0 m - 1) * t 0) + z * ((1 - ∑ m, t m) * q 1 0 + (∑ m, q 1 m - 1) * t 0)) := by rw [T, sv, v0]; ring
    have e' : T t 0 w < 0 := by rw [T, sw, w0]; linarith [V.pos_low 1 0]
    have : T t 0 v ≤ 0 := by rw [e]; linarith [mul_nonneg y0 (V.pos_low 0 0).le, mul_nonneg z0 (V.pos_low 1 0).le]
    exact this.lt_or_eq.imp id fun h => ⟨h, e'⟩
  have T1 : Hid (T t 1) v w := by
    have e : T t 1 v = -(x * (1 - ∑ m, t m) + y * ((1 - ∑ m, t m) * q 0 1 + (∑ m, q 0 m - 1) * t 1) + z * ((1 - ∑ m, t m) * q 1 1 + (∑ m, q 1 m - 1) * t 1)) := by rw [T, sv, v1]; ring
    have e' : T t 1 w < 0 := by rw [T, sw, w1]; linarith [V.pos_low 1 1, mul_pos f0 a0]
    have : T t 1 v ≤ 0 := by rw [e]; linarith [mul_nonneg x0 f0.le, mul_nonneg y0 (V.pos_low 0 1).le, mul_nonneg z0 (V.pos_low 1 1).le]
    exact this.lt_or_eq.imp id fun h => ⟨h, e'⟩
  have F0 : Hid (F c 0) v w := by
    have e : F c 0 v = -(z * (q 1 0 - c 0 * (∑ m, q 1 m - 1))) := by rw [F, sv, v0]; linear_combination y * d0
    have e' : F c 0 w < 0 := by rw [F, sw, w0]; linarith
    have : F c 0 v ≤ 0 := by rw [e]; linarith [mul_nonneg z0 (sub_pos.2 o01).le]
    exact this.lt_or_eq.imp id fun h => ⟨h, e'⟩
  have F1 : Hid (F c 1) v w := by
    have e : F c 1 v = -(x + y * (q 0 1 - c 1 * (∑ m, q 0 m - 1))) := by rw [F, sv, v1]; linear_combination z * d1
    have e' : F c 1 w < 0 := by rw [F, sw, w1]; linarith
    have : F c 1 v ≤ 0 := by rw [e]; linarith [mul_nonneg y0 (sub_pos.2 o10).le]
    exact this.lt_or_eq.imp id fun h => ⟨h, e'⟩
  have F2 : Vis (F c 2) v w := by
    left; rw [F, sv, v2]
    linarith [mul_nonneg (S.c_pos 2).le (add_nonneg (mul_nonneg y0 R0.le) (mul_nonneg z0 R1.le))]
  have fa01 := (S.face 0 1 (by decide)).2
  have fa10 := (S.face 1 0 (by decide)).2
  have fa20 := (S.face 2 0 (by decide)).2
  have fa21 := (S.face 2 1 (by decide)).2
  have n12 := (S.face 1 2 (by decide)).1
  have n21 := (S.face 2 1 (by decide)).1
  have to0 := (V.top 0).2
  have to1 := (V.top 1).2
  simp only [Fin.sum_univ_three, S.one] at fa01 fa10 fa20 fa21 to0 to1 g0 g1
  have G0 : Vis (G n 0) v w := by
    have e : 0 ≤ G n 0 v := by rw [G, Fin.sum_univ_three, S.one, v0, v1, v2]; linarith [congrArg (z * ·) fa01]
    have e' : 0 < G n 0 w := by rw [G, Fin.sum_univ_three, S.one, w0, w1, w2]; linarith
    exact e.lt_or_eq.imp id fun h => ⟨h.symm, e'⟩
  have G1 : Vis (G n 1) v w := by
    left; rw [G, Fin.sum_univ_three, S.one, v0, v1, v2]
    rcases g1 with g1 | g1
    · rw [g1] at xyz ⊢; linarith [congrArg (y * ·) fa10, mul_pos xyz (sub_pos.2 n12)]
    · linarith [congrArg (y * ·) fa10]
  have G2 : Hid (G n 2) v w := by
    have e : G n 2 v = -(x * (1 - n 2 1)) := by rw [G, Fin.sum_univ_three, S.one, v0, v1, v2]; linear_combination y * fa20 + z * fa21
    have e' : G n 2 w < 0 := by rw [G, Fin.sum_univ_three, S.one, w0, w1, w2]; linarith [mul_pos a0 (sub_pos.2 n21)]
    have : G n 2 v ≤ 0 := by rw [e]; linarith [mul_nonneg x0 (sub_pos.2 n21).le]
    exact this.lt_or_eq.imp id fun h => ⟨h, e'⟩
  have M0 : Vis (M h) v w := by
    have e : 0 ≤ M h v := by rw [M, Fin.sum_univ_three, v0, v1, v2]; linarith [congrArg (y * ·) to0, congrArg (z * ·) to1]
    have e' : 0 < M h w := by rw [M, Fin.sum_univ_three, w0, w1, w2]; linarith
    exact e.lt_or_eq.imp id fun h => ⟨h.symm, e'⟩
  have s13 := (E.e13 v w).1 G1 F0
  have s34 := (E.e34 v w).1 M0 G2
  have s40 := (E.e40 v w).1 G0 F1
  by_cases T2 : Hid (T t 2) v w
  · have s01 := (E.e01 v w).1 F2 T2
    refine unimodal (k := 1) (l := ![0, 1, 3, 4]) (by decide) (fun i => by fin_cases i; exacts [s01, s13, s34, s40]) 1 fun i h1 h2 => ?_
    fin_cases i
    exacts [.inl (.inl u1), absurd rfl h1, absurd rfl h2, .inl (.inl u2)]
  · have T2' : Vis (T t 2) v w := by
      have e' : T t 2 w ≠ 0 := by rw [T, sw, w2]; intro h; exact b3 (by linarith)
      rw [not_or, not_and_or] at T2
      rcases (not_lt.1 T2.1).lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h.symm, lt_of_le_of_ne (not_lt.1 (T2.2.resolve_left fun k => k h.symm)) e'.symm⟩
    have low := tip.resolve_left fun h => by
      have : T t 2 v < 0 := by rw [T]; linarith
      exact T2 (.inl this)
    have s06 := (E.e60 v w).2 T2' T1
    have s61 := (E.e61 v w).1 T2' T0
    refine unimodal (k := 2) (l := ![0, 6, 1, 3, 4]) (by decide) (fun i => by fin_cases i; exacts [s06, s61, s13, s34, s40]) 2 fun i h1 h2 => ?_
    fin_cases i
    exacts [.inl (.inl u1), low.imp .inl .inl, absurd rfl h1, absurd rfl h2, .inl (.inl u2)]

/-! ## The altitude in a face at the tip, if the base is not acute -/

/-- The view has the coordinates `1 - a` and `a`. -/
theorem altitude_main (V : Valid p q n c h t) (ht : t = 0) (hD : 0 < det3 (p 0) (p 1) (p 2)) {a : ℝ} (a0 : 0 < a) (a1 : a < 1) (hv : v = ![1 - a, a, 0]) (hc : c 0 + c 1 + c 2 ≤ 1)
    (g0 : 0 < (1 - a) + a * n 0 1) (g1 : 0 < (1 - a) * n 1 0 + a) (g2 : 0 < (1 - a) * n 2 0 + a * n 2 1) (u01 : ⟪p 0, dir p v⟫ = ⟪p 1, dir p v⟫)
    (u3 : ⟪p 2, dir p v⟫ < ⟪pt p q t 3, dir p v⟫) (u4 : c 1 ≤ a → ⟪pt p q t 4, dir p v⟫ < ⟪p 0, dir p v⟫) : IsLocallyRupert (univ.image (pt p q t)) := by
  have S := V.shape
  have E := V.edges hD
  obtain ⟨e0, e1, e2⟩ := pt_first (p := p) (q := q) (t := t)
  have ne : p 1 - p 0 ≠ 0 := sub_ne_zero.2 (V.ind.injective.ne (by decide))
  obtain ⟨b, b0, b1, b2⟩ := (ev0.and ((ev (g := fun b => 1 - c 1 * b) (by fun_prop) (by linarith)).and
    (ev (g := fun b => ⟪p 1 - p 0, p 1 - p 0⟫ + b * ⟪p 1 - p 0, p 2⟫) (by fun_prop) (by simpa using real_inner_self_pos.2 ne)))).exists
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = ![-1, 1, b] := ⟨_, rfl⟩
  have v0 : v 0 = 1 - a := by rw [hv]; rfl
  have v1 : v 1 = a := by rw [hv]; rfl
  have v2 : v 2 = 0 := by rw [hv]; rfl
  have w0 : w 0 = -1 := by rw [hw]; rfl
  have w1 : w 1 = 1 := by rw [hw]; rfl
  have w2 : w 2 = b := by rw [hw]; rfl
  have t0 : ∀ l, t l = 0 := fun l => by rw [ht]; rfl
  have T0 : Hid (T t 0) v w := by left; simp only [T, Fin.sum_univ_three, t0, v0, v1, v2]; linarith
  have T1 : Hid (T t 1) v w := by left; simp only [T, Fin.sum_univ_three, t0, v0, v1, v2]; linarith
  have T2 : Hid (T t 2) v w := by right; simp only [T, Fin.sum_univ_three, t0, v0, v1, v2, w0, w1, w2]; constructor <;> linarith
  have F2 : Vis (F c 2) v w := by left; rw [F, Fin.sum_univ_three, v0, v1, v2]; linarith [S.c_pos 2]
  have G0 : Vis (G n 0) v w := by left; rw [G, Fin.sum_univ_three, S.one, v0, v1, v2]; linarith
  have G1 : Vis (G n 1) v w := by left; rw [G, Fin.sum_univ_three, S.one, v0, v1, v2]; linarith
  have G2 : Vis (G n 2) v w := by left; rw [G, Fin.sum_univ_three, S.one, v0, v1, v2]; linarith
  have eF0 : F c 0 v = c 0 - (1 - a) := by rw [F, Fin.sum_univ_three, v0, v1, v2]; ring
  have eF1 : F c 1 v = c 1 - a := by rw [F, Fin.sum_univ_three, v0, v1, v2]; ring
  have s01 := (E.e01 v w).1 F2 T2
  have l01 : Lower p q t v w 0 1 := by
    right; rw [e0, e1]
    refine ⟨by rw [inner_sub_left, u01, sub_self], ?_⟩
    rw [dir, Fin.sum_univ_three, w0, w1, w2, show (-1 : ℝ) • p 0 + (1 : ℝ) • p 1 + b • p 2 = (p 1 - p 0) + b • p 2 by module, inner_add_right, real_inner_smul_right]
    exact b2
  have l23 : Lower p q t v w 2 3 := by left; rw [e2, inner_sub_left]; linarith
  rcases lt_or_ge a (c 1) with k | k
  · have F1 : Vis (F c 1) v w := .inl (by rw [eF1]; linarith)
    have F0 : Hid (F c 0) v w := .inl (by rw [eF0]; linarith [S.c_pos 2])
    have s13 := (E.e13 v w).1 G1 F0
    have s32 := (E.e32 v w).1 G2 F0
    have s20 := (E.e20 v w).1 F1 T1
    refine unimodal (k := 1) (l := ![0, 1, 3, 2]) (by decide) (fun i => by fin_cases i; exacts [s01, s13, s32, s20]) 1 fun i h1 h2 => ?_
    fin_cases i
    exacts [.inr l01, absurd rfl h1, absurd rfl h2, .inl l23]
  · have F1 : Hid (F c 1) v w := by
      rcases k.lt_or_eq with k | k
      · exact .inl (by rw [eF1]; linarith)
      · refine .inr ⟨by rw [eF1]; linarith, ?_⟩
        rw [F, Fin.sum_univ_three, w0, w1, w2]; linarith
    have s24 := (E.e24 v w).1 G2 F1
    have s40 := (E.e40 v w).1 G0 F1
    have l40 : Lower p q t v w 4 0 := by left; rw [e0, inner_sub_left]; linarith [u4 k]
    rcases lt_or_ge (F c 0 v) 0 with k0 | k0
    · have s13 := (E.e13 v w).1 G1 (.inl k0)
      have s32 := (E.e32 v w).1 G2 (.inl k0)
      refine unimodal (k := 2) (l := ![0, 1, 3, 2, 4]) (by decide) (fun i => by fin_cases i; exacts [s01, s13, s32, s24, s40]) 1 fun i h1 h2 => ?_
      fin_cases i
      exacts [.inr l01, absurd rfl h1, absurd rfl h2, .inl l23, .inr l40]
    · have F0 : Vis (F c 0) v w := k0.lt_or_eq.imp id fun h => ⟨h.symm, by rw [F, Fin.sum_univ_three, w0, w1, w2]; linarith [mul_pos (S.c_pos 0) b0]⟩
      have s12 := (E.e12 v w).1 F0 T0
      refine unimodal (k := 1) (l := ![0, 1, 2, 4]) (by decide) (fun i => by fin_cases i; exacts [s01, s12, s24, s40]) 1 fun i h1 h2 => ?_
      fin_cases i
      exacts [.inr l01, absurd rfl h1, absurd rfl h2, .inr l40]

/-- The three strips at the new tip. -/
theorem strips (V : Valid p q n c h t) (hs : 1 < ∑ i, ((1 - ∑ m, t m) * c i + t i)) : IsLocallyRupert (univ.image (pt p q t)) := by
  have hD := DistortedTriangle.det3_ne_zero_of_distinct (low_independent V.ind V.F0) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨τ, f, g, H, -⟩ := V.shape_low.solid (p := fun m => p m - ∑ l, t l • p l) hD
  rw [image_pt]
  refine TipGoesDown.image_low V.F0 ?_
  rw [← image_pts]
  refine H.triangle ?_
  have e : ∀ i, low q t i i / (low q t i 0 + low q t i 1 + low q t i 2 - 1) = (1 - ∑ m, t m) * c i + t i := fun i => by
    have R := Shape.R_pos V.shape_low i
    have := V.shape_low.diag i
    rw [Fin.sum_univ_three (low q t i)] at R this
    rw [div_eq_iff R.ne', this]
  rw [e, e, e, ← Fin.sum_univ_three fun i => (1 - ∑ m, t m) * c i + t i]; exact hs

/-! ## Cyclic coefficients -/

section Cyclic

local notation "cyc" => TipPiercing.cyc

variable {d a b m m' η γ : ℝ}

/-- The two numbers in the normals of a cyclic matrix. -/
theorem cyc_normals (S : Shape (cyc d a b) (cyc 1 m m') c) : m < 1 ∧ m' < 1 ∧ (1 - m) * (b - d) = (1 - m') * (a - d) := by
  have f1 := S.face 0 1 (by decide)
  have f2 := S.face 0 2 (by decide)
  rw [Fin.sum_univ_three] at f1 f2
  change m < 1 ∧ 1 * b + m * d + m' * a = 1 at f1
  change m' < 1 ∧ 1 * a + m * b + m' * d = 1 at f2
  exact ⟨f1.1, f2.1, by linarith [f1.2, f2.2]⟩

theorem cyc_order (S : Shape (cyc d a b) (cyc 1 m m') c) (ha : d < a) (hab : a < b) : m' < m := by
  obtain ⟨m1, m2, m3⟩ := cyc_normals S
  by_contra! k
  linarith [mul_le_mul_of_nonneg_right (by linarith : 1 - m' ≤ 1 - m) (by linarith : 0 ≤ b - d), mul_pos (sub_pos.2 m2) (sub_pos.2 hab)]

/-- The heights in the direction from `p 1` to `p 2`. -/
theorem height_edge {q : Fin 3 → Fin 3 → ℝ} (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (e e' : Fin 7) :
    ⟪pt p q t e' - pt p q t e, dir p ![0, -1, 1]⟫ = (co q t e' 2 - co q t e 2) * ‖p 2‖ ^ 2 - (co q t e' 1 - co q t e 1) * ‖p 1‖ ^ 2 := by
  rw [height hr, Fin.sum_univ_three]
  change _ * 0 * _ + _ * -1 * _ + _ * 1 * _ = _
  ring

/-- The direction from `p 1` to `p 2`, and the outline tip, `p 0`, `A 1`, `A 0`, `p 2`. -/
theorem turned_first (V : Valid p (cyc d a b) (cyc 1 m m') (fun _ => γ) (fun _ => η) t) (η0 : 0 < η) (hD : 0 < det3 (p 0) (p 1) (p 2)) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : ∀ l, 0 ≤ t l)
    (hd : 0 < d) (ha : d < a) (hab : 2 * a < b + d) (hW : ‖p 1‖ ^ 2 ≤ ‖p 2‖ ^ 2) : IsLocallyRupert (univ.image (pt p (cyc d a b) t)) := by
  have E := V.edges hD
  have f0 := sub_pos.2 V.F0
  rw [Fin.sum_univ_three] at f0
  have W : ∀ l, 0 < ‖p l‖ ^ 2 := fun l => pow_pos (norm_pos_iff.2 (V.ind.ne_zero l)) 2
  obtain ⟨m1, m2, m3⟩ := cyc_normals V.shape
  have γ0 : 0 < γ := V.shape.c_pos 0
  have mm := cyc_order V.shape ha (by linarith)
  have T1 : Vis (T t 1) ![0, -1, 1] ![1, 0, -1 - (1 - (t 0 + t 1 + t 2))] := by
    left; simp only [T, Fin.sum_univ_three]; change 0 < -(_ * -1 + (0 + -1 + 1) * _); linarith
  have T2 : Hid (T t 2) ![0, -1, 1] ![1, 0, -1 - (1 - (t 0 + t 1 + t 2))] := by
    left; simp only [T, Fin.sum_univ_three]; change -(_ * 1 + (0 + -1 + 1) * _) < 0; linarith
  have T0 : Hid (T t 0) ![0, -1, 1] ![1, 0, -1 - (1 - (t 0 + t 1 + t 2))] := by
    right; simp only [T, Fin.sum_univ_three]
    change -(_ * 0 + (0 + -1 + 1) * _) = 0 ∧ -(_ * 1 + (1 + 0 + (-1 - (1 - (t 0 + t 1 + t 2)))) * _) < 0
    exact ⟨by ring, by linarith [mul_pos f0 (by linarith [h0 1, h0 2] : 0 < 1 - t 0)]⟩
  have F0 : Hid (F (fun _ => γ) 0) ![0, -1, 1] ![1, 0, -1 - (1 - (t 0 + t 1 + t 2))] := by
    right; simp only [F, Fin.sum_univ_three]
    change γ * (0 + -1 + 1) - 0 = 0 ∧ γ * (1 + 0 + (-1 - (1 - (t 0 + t 1 + t 2)))) - 1 < 0
    exact ⟨by ring, by linarith [mul_pos γ0 f0]⟩
  have F1 : Vis (F (fun _ => γ) 1) ![0, -1, 1] ![1, 0, -1 - (1 - (t 0 + t 1 + t 2))] := by
    left; simp only [F, Fin.sum_univ_three]; change 0 < γ * (0 + -1 + 1) - -1; linarith
  have G0 : Hid (G (cyc 1 m m') 0) ![0, -1, 1] ![1, 0, -1 - (1 - (t 0 + t 1 + t 2))] := by
    left; rw [G, Fin.sum_univ_three]; change 1 * 0 + m * -1 + m' * 1 < 0; linarith
  have G2 : Vis (G (cyc 1 m m') 2) ![0, -1, 1] ![1, 0, -1 - (1 - (t 0 + t 1 + t 2))] := by
    left; rw [G, Fin.sum_univ_three]; change 0 < m * 0 + m' * -1 + 1 * 1; linarith
  have M0 : Hid (M fun _ => η) ![0, -1, 1] ![1, 0, -1 - (1 - (t 0 + t 1 + t 2))] := by
    right; simp only [M, Fin.sum_univ_three]
    change η * 0 + η * -1 + η * 1 = 0 ∧ η * 1 + η * 0 + η * (-1 - (1 - (t 0 + t 1 + t 2))) < 0
    exact ⟨by ring, by linarith [mul_pos η0 f0]⟩
  have X := mul_le_mul_of_nonneg_left hW (sub_pos.2 ha).le
  refine unimodal (k := 2) (l := ![6, 0, 4, 3, 2]) (by decide)
    (fun i => by fin_cases i; exacts [(E.e60 _ _).1 T1 T2, (E.e40 _ _).2 F1 G0, (E.e34 _ _).2 G2 M0, (E.e32 _ _).1 G2 F0, (E.e26 _ _).1 T1 T0]) 3 fun i h1 h2 => ?_
  fin_cases i
  · refine .inl (.inl ?_)
    change 0 < ⟪pt p (cyc d a b) t 2 - pt p (cyc d a b) t 6, _⟫
    rw [height_edge hr]; change 0 < (1 - t 2) * _ - (0 - t 1) * _
    linarith [mul_pos (by linarith [h0 0, h0 1] : 0 < 1 - t 2) (W 2), mul_nonneg (h0 1) (W 1).le]
  · refine .inr (.inl ?_)
    change 0 < ⟪pt p (cyc d a b) t 4 - pt p (cyc d a b) t 0, _⟫
    rw [height_edge hr]; change 0 < (a - 0) * _ - (d - 0) * _
    linarith [mul_pos (sub_pos.2 ha) (W 2), mul_le_mul_of_nonneg_left hW hd.le]
  · refine .inr (.inl ?_)
    change 0 < ⟪pt p (cyc d a b) t 3 - pt p (cyc d a b) t 4, _⟫
    rw [height_edge hr]; change 0 < (b - a) * _ - (a - d) * _
    linarith [mul_pos (by linarith : 0 < b + d - 2 * a) (W 2)]
  · exact absurd rfl h1
  · exact absurd rfl h2

/-- The same direction with another tilt, and the outline tip, `p 0`, `A 1`, `A 0`, `p 1`. The three edges have the same length. -/
theorem equal_first (V : Valid p (cyc d a b) (cyc 1 m m') (fun _ => γ) (fun _ => η) t) (η0 : 0 < η) (γ1 : γ < 1) (hD : 0 < det3 (p 0) (p 1) (p 2)) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : ∀ l, 0 ≤ t l)
    (ha : d < a) (hab : a < b) (hW : ‖p 1‖ ^ 2 = ‖p 2‖ ^ 2) (ht : t 2 < t 1) : IsLocallyRupert (univ.image (pt p (cyc d a b) t)) := by
  have E := V.edges hD
  have f0 := sub_pos.2 V.F0
  rw [Fin.sum_univ_three] at f0
  have W : ∀ l, 0 < ‖p l‖ ^ 2 := fun l => pow_pos (norm_pos_iff.2 (V.ind.ne_zero l)) 2
  obtain ⟨m1, m2, m3⟩ := cyc_normals V.shape
  have mm := cyc_order V.shape ha hab
  have T1 : Vis (T t 1) ![0, -1, 1] ![-1, 0, 0] := by
    left; simp only [T, Fin.sum_univ_three]; change 0 < -(_ * -1 + (0 + -1 + 1) * _); linarith
  have T2 : Hid (T t 2) ![0, -1, 1] ![-1, 0, 0] := by
    left; simp only [T, Fin.sum_univ_three]; change -(_ * 1 + (0 + -1 + 1) * _) < 0; linarith
  have T0 : Vis (T t 0) ![0, -1, 1] ![-1, 0, 0] := by
    right; simp only [T, Fin.sum_univ_three]
    change -(_ * 0 + (0 + -1 + 1) * _) = 0 ∧ 0 < -(_ * -1 + (-1 + 0 + 0) * _)
    exact ⟨by ring, by linarith [h0 0]⟩
  have F0 : Vis (F (fun _ => γ) 0) ![0, -1, 1] ![-1, 0, 0] := by
    right; simp only [F, Fin.sum_univ_three]
    change γ * (0 + -1 + 1) - 0 = 0 ∧ 0 < γ * (-1 + 0 + 0) - -1
    exact ⟨by ring, by linarith⟩
  have F1 : Vis (F (fun _ => γ) 1) ![0, -1, 1] ![-1, 0, 0] := by
    left; simp only [F, Fin.sum_univ_three]; change 0 < γ * (0 + -1 + 1) - -1; linarith
  have G0 : Hid (G (cyc 1 m m') 0) ![0, -1, 1] ![-1, 0, 0] := by
    left; rw [G, Fin.sum_univ_three]; change 1 * 0 + m * -1 + m' * 1 < 0; linarith
  have G1 : Hid (G (cyc 1 m m') 1) ![0, -1, 1] ![-1, 0, 0] := by
    left; rw [G, Fin.sum_univ_three]; change m' * 0 + 1 * -1 + m * 1 < 0; linarith
  have G2 : Vis (G (cyc 1 m m') 2) ![0, -1, 1] ![-1, 0, 0] := by
    left; rw [G, Fin.sum_univ_three]; change 0 < m * 0 + m' * -1 + 1 * 1; linarith
  have M0 : Hid (M fun _ => η) ![0, -1, 1] ![-1, 0, 0] := by
    right; simp only [M, Fin.sum_univ_three]
    change η * 0 + η * -1 + η * 1 = 0 ∧ η * -1 + η * 0 + η * 0 < 0
    exact ⟨by ring, by linarith⟩
  refine unimodal (k := 2) (l := ![6, 0, 4, 3, 1]) (by decide)
    (fun i => by fin_cases i; exacts [(E.e60 _ _).1 T1 T2, (E.e40 _ _).2 F1 G0, (E.e34 _ _).2 G2 M0, (E.e13 _ _).2 F0 G1, (E.e61 _ _).2 T0 T2]) 2 fun i h1 h2 => ?_
  fin_cases i
  · refine .inr (.inl ?_)
    change 0 < ⟪pt p (cyc d a b) t 0 - pt p (cyc d a b) t 6, _⟫
    rw [height_edge hr, hW]; change 0 < (0 - t 2) * _ - (0 - t 1) * _
    linarith [mul_pos (sub_pos.2 ht) (W 2)]
  · refine .inr (.inl ?_)
    change 0 < ⟪pt p (cyc d a b) t 4 - pt p (cyc d a b) t 0, _⟫
    rw [height_edge hr, hW]; change 0 < (a - 0) * _ - (d - 0) * _
    linarith [mul_pos (sub_pos.2 ha) (W 2)]
  · exact absurd rfl h1
  · exact absurd rfl h2
  · refine .inl (.inl ?_)
    change 0 < ⟪pt p (cyc d a b) t 3 - pt p (cyc d a b) t 1, _⟫
    rw [height_edge hr, hW]; change 0 < (b - 0) * _ - (a - 1) * _
    linarith [mul_pos (sub_pos.2 hab) (W 2), W 2]

/-- One of the three cyclic orders has a given strict inequality, or the numbers are equal. -/
theorem rotation (W : Fin 3 → ℝ) : (∃ π : Equiv.Perm (Fin 3), (∀ (d a b : ℝ) i j, cyc d a b (π i) (π j) = cyc d a b i j) ∧ W (π 2) < W (π 1)) ∨ W 0 = W 1 ∧ W 1 = W 2 := by
  rcases lt_or_ge (W 2) (W 1) with h1 | h1
  · exact .inl ⟨1, fun _ _ _ _ _ => rfl, h1⟩
  rcases lt_or_ge (W 0) (W 2) with h2 | h2
  · exact .inl ⟨.ofBijective ![1, 2, 0] (by decide), fun _ _ _ i j => by fin_cases i <;> fin_cases j <;> rfl, h2⟩
  rcases lt_or_ge (W 1) (W 0) with h3 | h3
  · exact .inl ⟨.ofBijective ![2, 0, 1] (by decide), fun _ _ _ i j => by fin_cases i <;> fin_cases j <;> rfl, h3⟩
  · exact .inr ⟨by linarith, by linarith⟩

/-- One of the three cyclic orders makes a sum negative. -/
theorem rotation_sum (W z : Fin 3 → ℝ) (W0 : ∀ l, 0 < W l) (hz : z 0 + z 1 + z 2 < 0) :
    ∃ π : Equiv.Perm (Fin 3), (∀ (d a b : ℝ) i j, cyc d a b (π i) (π j) = cyc d a b i j) ∧ z 0 * W (π 0) + z 1 * W (π 1) + z 2 * W (π 2) < 0 := by
  by_contra! k
  have h1 := k 1 fun _ _ _ _ _ => rfl
  have h2 := k (.ofBijective ![1, 2, 0] (by decide)) fun _ _ _ i j => by fin_cases i <;> fin_cases j <;> rfl
  have h3 := k (.ofBijective ![2, 0, 1] (by decide)) fun _ _ _ i j => by fin_cases i <;> fin_cases j <;> rfl
  change 0 ≤ z 0 * W 0 + z 1 * W 1 + z 2 * W 2 at h1
  change 0 ≤ z 0 * W 1 + z 1 * W 2 + z 2 * W 0 at h2
  change 0 ≤ z 0 * W 2 + z 1 * W 0 + z 2 * W 1 at h3
  linarith [mul_neg_of_neg_of_pos hz (add_pos (add_pos (W0 0) (W0 1)) (W0 2))]

/-- The solid in another cyclic order. -/
theorem of_rotation {π : Equiv.Perm (Fin 3)} (e : ∀ (d a b : ℝ) i j, cyc d a b (π i) (π j) = cyc d a b i j) (h : IsLocallyRupert (univ.image (pt (p ∘ π) (cyc d a b) (t ∘ π)))) :
    IsLocallyRupert (univ.image (pt p (cyc d a b) t)) := by
  rw [← image_perm p _ t π]
  rwa [show (fun i j => cyc d a b (π i) (π j)) = cyc d a b from funext fun i => funext fun j => e d a b i j]

theorem cyc_valid (hp : LinearIndependent ℝ p) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ l, t l < 1) (hd : 0 < d) (ha : d < a) (hb : d < b) (hR : 1 < d + a + b) :
    ∃ m m' : ℝ, Valid p (cyc d a b) (cyc 1 m m') (fun _ => d / (d + a + b - 1)) (fun _ => 1 / (d + a + b)) t := by
  obtain ⟨m, m', S⟩ := LargeCoordinates.cyc_shape hd ha hb hR
  exact ⟨m, m', .of_nonneg hp S (cyc_top hd ha hb hR) h0 ht⟩

/-- The sum of the piercing numbers is `1`: Then the edges have the same length, or the solid is locally Rupert. -/
theorem equal_lengths (V : Valid p q n (fun _ => 1 / 3) h t) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (univ.image (pt p q t))) : ‖p 0‖ ^ 2 = ‖p 1‖ ^ 2 ∧ ‖p 1‖ ^ 2 = ‖p 2‖ ^ 2 := by
  have hD := DistortedTriangle.det3_ne_zero_of_distinct (low_independent V.ind V.F0) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨τ, f, g, H, -⟩ := V.shape_low.solid (p := fun m => p m - ∑ l, t l • p l) hD
  have hN' : ¬ IsLocallyRupert (univ.image (pts (fun m => p m - ∑ l, t l • p l) (low q t))) := fun k => hN (by rw [image_pt]; exact image_low V.F0 (by rwa [← image_pts]))
  have f0 := sub_pos.2 V.F0
  have D := fun i => V.shape_low.diag i
  simp only [Fin.sum_univ_three] at D f0
  obtain ⟨k1, k2⟩ := H.equal_heights hN' D (by ring) rfl
  have e : ∀ l, pts (fun m => p m - ∑ l, t l • p l) (low q t) l - pts (fun m => p m - ∑ l, t l • p l) (low q t) 6 = pts (fun m => p m - ∑ l, t l • p l) (low q t) l := fun l => sub_zero _
  rw [e, e, e] at k1 k2
  change ⟪p 0 - ∑ l, t l • p l, _ • (p 0 - ∑ l, t l • p l) + _ • (p 1 - ∑ l, t l • p l) + _ • (p 2 - ∑ l, t l • p l)⟫ = ⟪p 1 - ∑ l, t l • p l, _ • (p 0 - ∑ l, t l • p l) + _ • (p 1 - ∑ l, t l • p l) + _ • (p 2 - ∑ l, t l • p l)⟫ at k1
  change ⟪p 1 - ∑ l, t l • p l, _ • (p 0 - ∑ l, t l • p l) + _ • (p 1 - ∑ l, t l • p l) + _ • (p 2 - ∑ l, t l • p l)⟫ = ⟪p 2 - ∑ l, t l • p l, _ • (p 0 - ∑ l, t l • p l) + _ • (p 1 - ∑ l, t l • p l) + _ • (p 2 - ∑ l, t l • p l)⟫ at k2
  have u : ((1 - (t 0 + t 1 + t 2)) * (1 / 3) + t 0) • (p 0 - ∑ l, t l • p l) + ((1 - (t 0 + t 1 + t 2)) * (1 / 3) + t 1) • (p 1 - ∑ l, t l • p l) + ((1 - (t 0 + t 1 + t 2)) * (1 / 3) + t 2) • (p 2 - ∑ l, t l • p l) =
      ((1 - (t 0 + t 1 + t 2)) / 3) • (p 0 + p 1 + p 2) := by rw [Fin.sum_univ_three]; module
  rw [u] at k1 k2
  have g0 : (1 - (t 0 + t 1 + t 2)) / 3 ≠ 0 := by linarith
  simp only [inner_sub_left, sub_left_inj, real_inner_smul_right] at k1 k2
  have k1 := mul_left_cancel₀ g0 k1
  have k2 := mul_left_cancel₀ g0 k2
  simp only [inner_add_right, hr 0 1 (by decide), hr 1 0 (by decide), hr 0 2 (by decide), hr 2 0 (by decide), hr 1 2 (by decide), hr 2 1 (by decide), real_inner_self_eq_norm_sq] at k1 k2
  exact ⟨by linarith, by linarith⟩

theorem perp_neg (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : ∀ l m, l ≠ m → ⟪-p l, -p m⟫ = 0 := fun l m hlm => by rw [inner_neg_neg]; exact hr l m hlm

/-- **Cyclic coefficients with `1 ≤ b`, for every lower tip.** -/
theorem cyclic_low (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ l, t l < 1) (hd : 0 < d) (ha : d < a) (hab : a ≤ b) (hb : 1 ≤ b) :
    IsLocallyRupert (univ.image (pt p (cyc d a b) t)) := by
  have hR : 1 < d + a + b := by linarith
  have R0 := sub_pos.2 hR
  have η0 : 0 < 1 / (d + a + b) := one_div_pos.2 (by linarith)
  have W : ∀ l, 0 < ‖p l‖ ^ 2 := fun l => pow_pos (norm_pos_iff.2 (hp.ne_zero l)) 2
  have rot : ∀ π : Equiv.Perm (Fin 3), LinearIndependent ℝ (p ∘ π) ∧ (∀ l m, l ≠ m → ⟪(p ∘ π) l, (p ∘ π) m⟫ = 0) ∧ (∀ l, 0 ≤ (t ∘ π) l) ∧ ∑ l, (t ∘ π) l < 1 := fun π =>
    ⟨hp.comp _ π.injective, fun l m h => hr _ _ (π.injective.ne h), fun l => h0 _, (Equiv.sum_comp π t).trans_lt ht⟩
  obtain ⟨m, m', V⟩ := cyc_valid hp h0 ht hd ha (ha.trans_le hab) hR
  -- the three strips
  rcases lt_or_ge (a + b) (1 + 2 * d) with h1 | h1
  · refine strips V ?_
    have c3 : 1 < 3 * (d / (d + a + b - 1)) := by rw [← mul_div_assoc, lt_div_iff₀ R0]; linarith
    have := mul_pos (sub_pos.2 ht) (sub_pos.2 c3)
    rw [Fin.sum_univ_three t] at this ⊢
    rw [Fin.sum_univ_three]; linarith
  -- a pentagon
  rcases lt_or_ge (2 * a) (b + d) with h2 | h2
  · obtain ⟨π, e, le⟩ : ∃ π : Equiv.Perm (Fin 3), (∀ (d a b : ℝ) i j, cyc d a b (π i) (π j) = cyc d a b i j) ∧ ‖p (π 1)‖ ^ 2 ≤ ‖p (π 2)‖ ^ 2 := by
      rcases rotation fun l => -‖p l‖ ^ 2 with ⟨π, e, k⟩ | ⟨-, k⟩
      · exact ⟨π, e, by linarith⟩
      · exact ⟨1, fun _ _ _ _ _ => rfl, le_of_eq (neg_inj.1 k)⟩
    refine of_rotation e ?_
    obtain ⟨g1, g2, g3, g4⟩ := rot π
    obtain ⟨m, m', V⟩ := cyc_valid g1 g3 g4 hd ha (ha.trans_le hab) hR
    refine of_det (fun p => (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) ∧ ‖p 1‖ ^ 2 ≤ ‖p 2‖ ^ 2) (fun p h => ⟨perp_neg h.1, by simpa only [norm_neg] using h.2⟩) V ⟨g2, le⟩ fun p h V hD => ?_
    exact turned_first V η0 hD h.1 g3 hd ha h2 h.2
  -- a quadrilateral
  by_cases h3 : a + b = 1 + 2 * d ∧ b + d = 2 * a
  swap
  · obtain ⟨r, B, -, hF⟩ := exists_view hd ha hab hb h2 h1 h3
    obtain ⟨π, e, neg⟩ := rotation_sum (fun l => ‖p l‖ ^ 2) ![r 0 * (a - b), r 1 * (b - d), r 2 * (d - a)] W hF
    change r 0 * (a - b) * ‖p (π 0)‖ ^ 2 + r 1 * (b - d) * ‖p (π 1)‖ ^ 2 + r 2 * (d - a) * ‖p (π 2)‖ ^ 2 < 0 at neg
    refine of_rotation e ?_
    obtain ⟨g1, g2, g3, g4⟩ := rot π
    obtain ⟨m, m', V⟩ := cyc_valid g1 g3 g4 hd ha (ha.trans_le hab) hR
    have S := V.shape
    have r1 : 0 < r 1 := (P_pos S 1 1).trans_le (by have := B.l1; linarith)
    have r2 : 0 < r 2 := (P_pos S 1 2).trans_le (by have := B.l2; linarith)
    rw [image_pt]
    refine TipGoesDown.unimodal_low g1 S V.top (by decide) (by decide) (by decide) g3 g4 B rfl (higher (by decide) (by decide) (by decide) g1 g2 B.n0 r1 r2 S.pos hb rfl) (.inr ?_)
    have k := height (q := cyc d a b) (t := t ∘ π) g2 5 4 r
    rw [Fin.sum_univ_three] at k
    change ⟪∑ m, cyc d a b 1 m • (p ∘ π) m - ∑ m, cyc d a b 2 m • (p ∘ π) m, ∑ l, r l • (p ∘ π) l⟫ = (b - a) * r 0 * ‖p (π 0)‖ ^ 2 + (d - b) * r 1 * ‖p (π 1)‖ ^ 2 + (a - d) * r 2 * ‖p (π 2)‖ ^ 2 at k
    rw [inner_sub_left] at k
    linarith
  -- the exception
  obtain ⟨h3, h4⟩ := h3
  have ea : a = d + 1 / 3 := by linarith
  have eb : b = d + 2 / 3 := by linarith
  have c3 : d / (d + a + b - 1) = 1 / 3 := by rw [div_eq_div_iff R0.ne' (by norm_num)]; linarith
  by_contra hN
  rw [c3] at V
  obtain ⟨w1, w2⟩ := equal_lengths V hr hN
  have w : ∀ i j, ‖p i‖ ^ 2 = ‖p j‖ ^ 2 := by
    have w' : ∀ i, ‖p i‖ ^ 2 = ‖p 0‖ ^ 2 := fun i => by fin_cases i; exacts [rfl, w1.symm, (w1.trans w2).symm]
    exact fun i j => (w' i).trans (w' j).symm
  rcases rotation t with ⟨π, e, lt⟩ | ⟨t1, t2⟩
  · refine hN (of_rotation e ?_)
    obtain ⟨g1, g2, g3, g4⟩ := rot π
    obtain ⟨m, m', V⟩ := cyc_valid g1 g3 g4 hd ha (ha.trans_le hab) hR
    refine of_det (fun p => (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) ∧ ‖p 1‖ ^ 2 = ‖p 2‖ ^ 2) (fun p h => ⟨perp_neg h.1, by simpa only [norm_neg] using h.2⟩) V ⟨g2, w _ _⟩ fun p h V hD => ?_
    exact equal_first V η0 (by rw [c3]; norm_num) hD h.1 g3 ha (by linarith) h.2 lt
  · refine hN ?_
    rw [image_pt]
    refine image_low ht ?_
    obtain ⟨E, hE⟩ : ∃ E, E = (d + a + b - 1) / (1 - ∑ m, t m) := ⟨_, rfl⟩
    have E0 : 0 < E := by rw [hE]; exact div_pos R0 (sub_pos.2 ht)
    have e : low (cyc d a b) t = cyc (d + E * t 0) (a + E * t 0) (b + E * t 0) := by
      ext i j
      rw [low, sum_cyc, ← hE]
      have ej : t j = t 0 := by fin_cases j; exacts [rfl, t1.symm, (t1.trans t2).symm]
      rw [ej]
      fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    exact TipPiercing.cyclic (low_independent hp ht) (by linarith [mul_nonneg E0.le (h0 0)]) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The same if one of the two numbers is at least `1`. -/
theorem cyclic_low_or (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ l, t l < 1) (hd : 0 < d) (ha : d < a) (hb : d < b) (h : 1 ≤ a ∨ 1 ≤ b) :
    IsLocallyRupert (univ.image (pt p (cyc d a b) t)) := by
  rcases le_total a b with k | k
  · exact cyclic_low hp hr h0 ht hd ha k (h.elim (fun h => h.trans k) id)
  · rw [← image_perm p _ t (Equiv.swap 1 2), show (fun i j => cyc d a b (Equiv.swap 1 2 i) (Equiv.swap 1 2 j)) = cyc d b a by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    exact cyclic_low (hp.comp _ (Equiv.injective _)) (fun l m h => hr _ _ ((Equiv.injective _).ne h)) (fun l => h0 _) ((Equiv.sum_comp (Equiv.swap 1 2) t).trans_lt ht) hd hb k (h.elim id fun h => h.trans k)

end Cyclic

/-! ## The statements -/

section Statements

theorem exists_order (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j ∧ π 2 = k := by
  refine ⟨.ofBijective ![i, j, k] ?_, rfl, rfl, rfl⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, rfl⟩
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd e hij | exact absurd e hjk | exact absurd e hik | exact absurd e.symm hij | exact absurd e.symm hjk | exact absurd e.symm hik

theorem level_order (V : Valid p q n c h t) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (r0 : 0 < r) (r1 : r ≤ 1) (h0 : t i < 1) (h1 : 0 ≤ t j) (h2 : t k + r * t j < 1)
    (hc : c j * (1 - r) < 1) (hq : q j i < 1) (g0 : r * n i k < n i j) (a4 : q j j * ‖p j‖ ^ 2 < r * (q j k * ‖p k‖ ^ 2))
    (e : r < n k j ∨ r * h k < h j ∧ q i j * ‖p j‖ ^ 2 < r * (q i k * ‖p k‖ ^ 2)) (lev : r * (t k * ‖p k‖ ^ 2) ≤ t j * ‖p j‖ ^ 2) : IsLocallyRupert (univ.image (pt p q t)) := by
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_order hij hjk hik
  rw [← image_perm p q t π]
  refine of_det (fun p => (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) ∧ q (π 1) (π 1) * ‖p 1‖ ^ 2 - r * (q (π 1) (π 2) * ‖p 2‖ ^ 2) < 0 ∧
      (0 < n (π 2) (π 1) - r ∨ 0 < h (π 1) - r * h (π 2) ∧ q (π 0) (π 1) * ‖p 1‖ ^ 2 - r * (q (π 0) (π 2) * ‖p 2‖ ^ 2) < 0) ∧ r * (t (π 2) * ‖p 2‖ ^ 2) ≤ t (π 1) * ‖p 1‖ ^ 2)
    (fun p h => ⟨perp_neg h.1, by simpa only [norm_neg] using h.2⟩) (V.perm π)
    ⟨fun l m hlm => hr _ _ (π.injective.ne hlm), sub_neg.2 a4, e.imp sub_pos.2 fun e => ⟨sub_pos.2 e.1, sub_neg.2 e.2⟩, lev⟩ fun p H V hD => ?_
  exact level_all V hD H.1 r0 r1 h0 h1 h2 hc hq (sub_pos.2 g0) H.2.1 H.2.2.1 H.2.2.2

theorem four_order (V : Valid p q n c h t) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {x y z : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (vi : v i = y * q i i + z * q j i) (vj : v j = x + y * q i j + z * q j j)
    (vk : v k = y * q i k + z * q j k - (x + y + z)) (hk : v k < 0) (g0 : 0 ≤ ∑ m, n i m * v m) (m0 : 0 ≤ ∑ m, h m * v m) (g1 : z = 0 ∨ 0 < ∑ m, n j m * v m)
    (u1 : ⟪p i, dir p v⟫ < ⟪dir p (q j), dir p v⟫) (u2 : ⟪dir p (q j), dir p v⟫ < ⟪dir p (q i), dir p v⟫)
    (tip : 0 < (1 - ∑ m, t m) * v k + (∑ m, v m) * t k ∨ ⟪dir p t, dir p v⟫ < ⟪p i, dir p v⟫ ∨ ⟪dir p t, dir p v⟫ < ⟪p j, dir p v⟫) : IsLocallyRupert (univ.image (pt p q t)) := by
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_order hij hjk hik
  rw [← image_perm p q t π]
  have sm : ∀ f : Fin 3 → ℝ, ∑ m, f m = f (π 0) + f (π 1) + f (π 2) := fun f => (Equiv.sum_comp π f).symm.trans (Fin.sum_univ_three _)
  refine of_det (fun p => ⟪p 0, dir p (v ∘ π)⟫ < ⟪dir p (q (π 1) ∘ π), dir p (v ∘ π)⟫ ∧ ⟪dir p (q (π 1) ∘ π), dir p (v ∘ π)⟫ < ⟪dir p (q (π 0) ∘ π), dir p (v ∘ π)⟫ ∧
      (0 < (1 - ∑ m, t m) * v (π 2) + (∑ m, v m) * t (π 2) ∨ ⟪dir p (t ∘ π), dir p (v ∘ π)⟫ < ⟪p 0, dir p (v ∘ π)⟫ ∨ ⟪dir p (t ∘ π), dir p (v ∘ π)⟫ < ⟪p 1, dir p (v ∘ π)⟫))
    (fun p h => by simpa only [dir_neg', inner_neg_neg] using h) (V.perm π) (by simp only [dir_perm]; exact ⟨u1, u2, tip⟩) fun p H V' hD => ?_
  have S := V'.shape
  have f1 := (S.face 0 1 (by decide)).2
  have f2 := (S.face 1 0 (by decide)).2
  have f3 := (V'.top 0).2
  have f4 := (V'.top 1).2
  have o0 := S.one 0
  have o1 := S.one 1
  simp only [Fin.sum_univ_three, Function.comp_apply] at f1 f2 f3 f4 o0 o1
  rw [sm, vi, vj, vk] at g0 m0 g1
  simp only [o0, o1] at f1 f2 g0 g1
  obtain ⟨e0, e1, -⟩ := pt_first (p := p) (q := fun i j => q (π i) (π j)) (t := t ∘ π)
  refine four_main (v := v ∘ π) V' hD x0 y0 z0 ?_ (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
  · ext l; fin_cases l; exacts [vi, vj, vk]
  · simp only [Fin.sum_univ_three, o0]; linarith [congrArg (z * ·) f1]
  · simp only [Function.comp_apply]; linarith [congrArg (y * ·) f3, congrArg (z * ·) f4]
  · refine g1.imp id fun g1 => ?_
    simp only [Fin.sum_univ_three, o1]; linarith [congrArg (y * ·) f2]
  · rw [e0, inner_sub_left]; exact sub_pos.2 H.1
  · rw [inner_sub_left]; exact sub_pos.2 H.2.1
  · rw [e0, e1, inner_sub_left, inner_sub_left, show ∑ m, (t ∘ π) m = ∑ m, t m from Equiv.sum_comp π t, show ∑ m, (v ∘ π) m = ∑ m, v m from Equiv.sum_comp π v]
    exact H.2.2.imp id (.imp sub_pos.2 sub_pos.2)

/-- The product of two vectors with perpendicular edges. -/
theorem inner_dir (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (v w : Fin 3 → ℝ) : ⟪dir p v, dir p w⟫ = ∑ l, v l * w l * ‖p l‖ ^ 2 := by
  rw [dir, dir]
  simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hr 0 1 (by decide), hr 1 0 (by decide), hr 0 2 (by decide), hr 2 0 (by decide), hr 1 2 (by decide), hr 2 1 (by decide),
    real_inner_self_eq_norm_sq]
  ring

theorem inner_edge (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (v : Fin 3 → ℝ) (l : Fin 3) : ⟪p l, dir p v⟫ = v l * ‖p l‖ ^ 2 := by
  rw [show p l = dir p (Pi.single l 1) by simp [dir, Pi.single_apply], inner_dir hr, Finset.sum_eq_single l (fun m _ hm => by rw [Pi.single_eq_of_ne hm]; ring) (fun h => absurd (mem_univ _) h), Pi.single_eq_same, one_mul]
  simp [dir, Pi.single_apply]

theorem inner_edge' (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (v : Fin 3 → ℝ) (l : Fin 3) : ⟪p l, ∑ m, v m • p m⟫ = v l * ‖p l‖ ^ 2 := inner_edge hr v l

/-- The tip is lower than one of its two neighbors. -/
theorem tip_low (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ l, t l < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (vi : 0 ≤ v i) (vj : 0 < v j) (vk : v k < 0) :
    ⟪dir p t, dir p v⟫ < ⟪p i, dir p v⟫ ∨ ⟪dir p t, dir p v⟫ < ⟪p j, dir p v⟫ := by
  have W : ∀ l, 0 < ‖p l‖ ^ 2 := fun l => pow_pos (norm_pos_iff.2 (hp.ne_zero l)) 2
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_order hij hjk hik
  have sm : ∀ f : Fin 3 → ℝ, ∑ m, f m = f (π 0) + f (π 1) + f (π 2) := fun f => (Equiv.sum_comp π f).symm.trans (Fin.sum_univ_three _)
  rw [inner_edge hr, inner_edge hr, inner_dir hr, sm]
  rw [sm] at ht
  have a1 := mul_nonneg (h0 (π 2)) (mul_pos (neg_pos.2 vk) (W (π 2))).le
  have a2 := mul_nonneg vi (W (π 0)).le
  have a3 := mul_pos vj (W (π 1))
  rcases le_total (v (π 0) * ‖p (π 0)‖ ^ 2) (v (π 1) * ‖p (π 1)‖ ^ 2) with k | k
  · right; linarith [mul_le_mul_of_nonneg_left k (h0 (π 0)), mul_pos (by linarith [h0 (π 2)] : 0 < 1 - t (π 0) - t (π 1)) a3]
  · left; linarith [mul_le_mul_of_nonneg_left k (h0 (π 1)), mul_pos (by linarith [h0 (π 2)] : 0 < 1 - t (π 0) - t (π 1)) (a3.trans_le k)]

theorem altitude_order (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (g1 : ⟪p i, p j⟫ ≤ 0) (g2 : ⟪p i, p k⟫ ≤ 0)
    (g3 : ⟪p j - p i, p k - p i⟫ ≤ 0) {a : ℝ} (ha : a * ‖p i - p j‖ ^ 2 = ⟪p i, p i - p j⟫) (b1 : 0 < (1 - a) + a * n i j) (b2 : 0 < (1 - a) * n j i + a) (b3 : 0 < (1 - a) * n k i + a * n k j) (hq : q j i < 1)
    (hA : ⟪p k, (1 - a) • p i + a • p j⟫ < ⟪dir p (q i), (1 - a) • p i + a • p j⟫) : IsLocallyRupert (univ.image (pt p q 0)) := by
  have V : Valid p q n c h 0 := .of_nonneg hp S hh (fun _ => le_rfl) (by simp)
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_order hij hjk hik
  have sm : ∀ f : Fin 3 → ℝ, ∑ m, f m = f (π 0) + f (π 1) + f (π 2) := fun f => (Equiv.sum_comp π f).symm.trans (Fin.sum_univ_three _)
  rcases lt_or_ge 1 (∑ i, c i) with hc | hc
  · exact strips V (by simpa using hc)
  have N : 0 < ‖p (π 0) - p (π 1)‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hp.injective.ne hij))) 2
  have W : ∀ l, 0 < ‖p l‖ ^ 2 := fun l => pow_pos (norm_pos_iff.2 (hp.ne_zero l)) 2
  have a0 : 0 < a := by
    refine pos_of_mul_pos_left ?_ N.le
    rw [ha, inner_sub_right, real_inner_self_eq_norm_sq]; linarith [W (π 0)]
  have eN : ‖p (π 0) - p (π 1)‖ ^ 2 = ‖p (π 0)‖ ^ 2 - 2 * ⟪p (π 0), p (π 1)⟫ + ‖p (π 1)‖ ^ 2 := norm_sub_sq_real _ _
  have a1 : a < 1 := by
    refine lt_of_mul_lt_mul_right (a := ‖p (π 0) - p (π 1)‖ ^ 2) ?_ N.le
    rw [ha, eN, inner_sub_right, real_inner_self_eq_norm_sq]; linarith [W (π 1)]
  have ed : ∀ p : Fin 3 → ℝ³, dir p ![1 - a, a, 0] = (1 - a) • p 0 + a • p 1 := fun p => by
    rw [dir, Fin.sum_univ_three]; change _ + _ + (0 : ℝ) • _ = _; rw [zero_smul, add_zero]; rfl
  obtain ⟨u, hu⟩ : ∃ u, u = (1 - a) • p (π 0) + a • p (π 1) := ⟨_, rfl⟩
  rw [← hu] at hA
  have G : ∀ y, ⟪y, u⟫ = (1 - a) * ⟪y, p (π 0)⟫ + a * ⟪y, p (π 1)⟫ := fun y => by rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have D01 : ⟪p (π 0), u⟫ = ⟪p (π 1), u⟫ := by
    rw [G, G, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (p (π 0)) (p (π 1))]
    rw [eN, inner_sub_right, real_inner_self_eq_norm_sq] at ha
    linarith
  -- the height of `A j`
  have low : c (π 1) ≤ a → ⟪dir p (q (π 1)), u⟫ < ⟪p (π 0), u⟫ := fun ca => by
    have R := Shape.R_pos S (π 1)
    have d := S.diag (π 1)
    rw [sm] at R d
    have eA : ⟪dir p (q (π 1)), u⟫ = (q (π 1) (π 0) + q (π 1) (π 1)) * ⟪p (π 0), u⟫ + q (π 1) (π 2) * ⟪p (π 2), u⟫ := by
      rw [dir, sum_inner, sm]; simp only [real_inner_smul_left]; rw [← D01]; ring
    have hD : ⟪p (π 0), u⟫ = (1 - a) * ‖p (π 0)‖ ^ 2 + a * ⟪p (π 0), p (π 1)⟫ := by rw [G, real_inner_self_eq_norm_sq]
    have hZ : ⟪p (π 2), u⟫ = (1 - a) * ⟪p (π 0), p (π 2)⟫ + a * ⟪p (π 1), p (π 2)⟫ := by rw [G, real_inner_comm (p (π 0)), real_inner_comm (p (π 1))]
    have g3' : ⟪p (π 1), p (π 2)⟫ - ⟪p (π 0), p (π 1)⟫ - ⟪p (π 0), p (π 2)⟫ + ‖p (π 0)‖ ^ 2 ≤ 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (p (π 0)) (p (π 1))] at g3; linarith
    have k1 : ‖p (π 0)‖ ^ 2 - ⟪p (π 0), p (π 2)⟫ ≤ ⟪p (π 0), u⟫ - ⟪p (π 2), u⟫ := by rw [hD, hZ]; linarith [mul_le_mul_of_nonneg_left g3' a0.le]
    have k2 : ⟪p (π 0), u⟫ ≤ (1 - a) * (‖p (π 0)‖ ^ 2 - ⟪p (π 0), p (π 2)⟫) := by rw [hD]; linarith [mul_nonneg a0.le (neg_nonneg.2 g1), mul_nonneg (sub_pos.2 a1).le (neg_nonneg.2 g2)]
    have k3 := mul_le_mul_of_nonneg_left k1 (sub_pos.2 a1).le
    have k4 : 0 < ⟪p (π 0), u⟫ - ⟪p (π 2), u⟫ := by linarith [W (π 0)]
    have k5 : (q (π 1) (π 0) + q (π 1) (π 1) + q (π 1) (π 2) - 1) * (1 - a) < q (π 1) (π 2) := by linarith [mul_le_mul_of_nonneg_right ca R.le]
    rw [eA]
    linarith [mul_lt_mul_of_pos_right k5 k4, mul_le_mul_of_nonneg_left (k2.trans k3) R.le]
  rw [← image_perm p q 0 π]
  refine of_det (fun p => ⟪p 0, dir p ![1 - a, a, 0]⟫ = ⟪p 1, dir p ![1 - a, a, 0]⟫ ∧ ⟪p 2, dir p ![1 - a, a, 0]⟫ < ⟪dir p (q (π 0) ∘ π), dir p ![1 - a, a, 0]⟫ ∧ (c (π 1) ≤ a → ⟪dir p (q (π 1) ∘ π), dir p ![1 - a, a, 0]⟫ < ⟪p 0, dir p ![1 - a, a, 0]⟫))
    (fun p h => by simpa only [dir_neg', inner_neg_neg] using h) (V.perm π) ?_ fun p H V' hD => ?_
  · simp only [dir_perm, ed]
    change ⟪p (π 0), (1 - a) • p (π 0) + a • p (π 1)⟫ = ⟪p (π 1), (1 - a) • p (π 0) + a • p (π 1)⟫ ∧ ⟪p (π 2), (1 - a) • p (π 0) + a • p (π 1)⟫ < ⟪_, (1 - a) • p (π 0) + a • p (π 1)⟫ ∧ (_ → ⟪_, (1 - a) • p (π 0) + a • p (π 1)⟫ < ⟪p (π 0), (1 - a) • p (π 0) + a • p (π 1)⟫)
    rw [← hu]; exact ⟨D01, hA, low⟩
  · exact altitude_main V' rfl hD a0 a1 rfl (by rw [sm] at hc; exact hc) b1 b2 b3 H.1 H.2.1 H.2.2

theorem _root_.MinimalityExtra.edgeDifferenceNextToRightAnglesIsLocallyRupert : EdgeDifferenceNextToRightAnglesIsLocallyRupert := by
  intro p q b c H t i j k r hp hF hh hr ht hc0 hn0 hH0 hij hjk hik r0 r1 h0 h1 h2 hc hq g0 a4 e lev
  rw [← image_pt]
  exact level_order ⟨hp, shape_of hF, hh, ht, hc0, hn0, hH0⟩ hij hjk hik hr r0 r1 h0 h1 h2 hc hq g0 a4 e lev

theorem _root_.MinimalityExtra.edgeDifferenceBelowRightAnglesIsLocallyRupert : EdgeDifferenceBelowRightAnglesIsLocallyRupert := by
  intro p q b c H t i j k r hp hF hh hr h0 ht hij hjk hik r0 r1 hc hq g0 a4 e lev
  have V := Valid.of_nonneg hp (shape_of hF) hh h0 ht
  have lt1 : t i < 1 := (single_le_sum (fun l _ => h0 l) (mem_univ i)).trans_lt ht
  have lt2 : t k + t j < 1 := by
    have := sum_le_sum_of_subset_of_nonneg (subset_univ {k, j}) (f := t) fun l _ _ => h0 l
    rw [sum_pair hjk.symm] at this; exact this.trans_lt ht
  rw [← image_pt]
  exact level_order V hij hjk hik hr r0 r1 lt1 (h0 j) (by linarith [mul_nonneg (sub_nonneg.2 r1) (h0 j)]) hc hq g0 a4 e lev

theorem _root_.MinimalityExtra.weightedViewNextToTheTipIsLocallyRupert : WeightedViewNextToTheTipIsLocallyRupert := by
  intro p q b c H t i j k x y z v hp hF hh ht hc0 hn0 hH0 hij hjk hik x0 y0 z0 A u vi vj vk hk g0 m0 g1 u1 u2 tip
  rw [← image_pt]
  exact four_order ⟨hp, shape_of hF, hh, ht, hc0, hn0, hH0⟩ hij hjk hik x0 y0 z0 vi vj vk hk g0 m0 g1 u1 u2 tip

theorem _root_.MinimalityExtra.weightedViewBelowRightAnglesIsLocallyRupert : WeightedViewBelowRightAnglesIsLocallyRupert := by
  intro p q b c H t i j k x y z v hp hF hh hr h0 ht hij hjk hik x0 y0 z0 A u vi vj vk hk g0 m0 g1 u1 u2
  have S := shape_of hF
  have a1 := mul_nonneg y0 (S.pos i i).le
  have a2 := mul_nonneg z0 (S.pos j i).le
  have a3 := mul_nonneg y0 (S.pos i k).le
  have a4 := mul_nonneg z0 (S.pos j k).le
  have a5 := mul_nonneg y0 (S.pos i j).le
  have a6 := mul_nonneg z0 (S.pos j j).le
  have vj0 : 0 < v j := by
    rcases x0.lt_or_eq with x0 | x0
    · linarith
    rcases y0.lt_or_eq with y0 | y0
    · linarith [mul_pos y0 (S.pos i j)]
    · have z0 : 0 < z := by linarith
      linarith [mul_pos z0 (S.pos j j)]
  rw [← image_pt]
  exact four_order (.of_nonneg hp S hh h0 ht) hij hjk hik x0 y0 z0 vi vj vk hk g0 m0 g1 u1 u2 (.inr (tip_low hp hr h0 ht hij hjk hik (by linarith) vj0 hk))

theorem _root_.MinimalityExtra.cyclicTriangleBelowRightAnglesIsLocallyRupert : CyclicTriangleBelowRightAnglesIsLocallyRupert := by
  intro p d a b t hp hr h0 ht hd ha hb h
  have := cyclic_low_or hp hr h0 ht hd ha hb h
  rwa [image_pt] at this

theorem _root_.MinimalityExtra.altitudeWithObtuseBaseIsLocallyRupert : AltitudeWithObtuseBaseIsLocallyRupert := by
  intro p q b c H i j k a hp hF hh hij hjk hik g1 g2 g3 ha b1 b2 b3 hq hA
  have := altitude_order hp (shape_of hF) hh hij hjk hik g1 g2 g3 ha b1 b2 b3 hq hA
  rw [image_pt] at this
  simpa [tipAndTwoTriangles] using this

end Statements

/-! ## Examples -/

section Examples

/-- The numbers of the first example. -/
noncomputable def seven : Fin 3 → Fin 3 → ℝ := ![![1 / 5, 7 / 10, 7 / 10], ![7 / 10, 1 / 5, 7 / 10], ![7 / 10, 7 / 10, 1 / 5]]

theorem seven_faces : HasFacesAroundTheTip seven ![![1, 1 / 3, 1 / 3], ![1 / 3, 1, 1 / 3], ![1 / 3, 1 / 3, 1]] ![1 / 3, 1 / 3, 1 / 3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [seven]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [seven, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [seven, Fin.sum_univ_three]
  · intro i; fin_cases i <;> rfl
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [seven, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [seven, Fin.sum_univ_three]

theorem seven_top (l : Fin 3) : (5 / 8 : ℝ) < 1 ∧ ∑ m, 5 / 8 * seven l m = 1 := by
  fin_cases l <;> norm_num [seven, Fin.sum_univ_three]

/-- The numbers of the second example. -/
noncomputable def nine : Fin 3 → Fin 3 → ℝ := ![![1 / 5, 9 / 10, 9 / 10], ![9 / 10, 1 / 5, 9 / 10], ![9 / 10, 9 / 10, 1 / 5]]

theorem nine_faces : HasFacesAroundTheTip nine ![![1, 1 / 11, 1 / 11], ![1 / 11, 1, 1 / 11], ![1 / 11, 1 / 11, 1]] ![1 / 5, 1 / 5, 1 / 5] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [nine]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [nine, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [nine, Fin.sum_univ_three]
  · intro i; fin_cases i <;> rfl
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [nine, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [nine, Fin.sum_univ_three]

theorem nine_top (l : Fin 3) : (1 / 2 : ℝ) < 1 ∧ ∑ m, 1 / 2 * nine l m = 1 := by
  fin_cases l <;> norm_num [nine, Fin.sum_univ_three]

/-- The conditions of `EdgeDifferenceBelowRightAnglesIsLocallyRupert` can be satisfied. -/
theorem seven_lower (hp : Orthonormal ℝ p) : IsLocallyRupert ({∑ l, (1 / 4 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, seven l m • p m) :=
  MinimalityExtra.edgeDifferenceBelowRightAnglesIsLocallyRupert p _ _ _ (fun _ => 5 / 8) (fun _ => 1 / 4) 0 1 2 (3 / 10) hp.linearIndependent seven_faces seven_top (fun _ _ h => hp.2 h) (fun _ => by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [seven]) (by norm_num) (by norm_num [seven, hp.1]) (.inl (by norm_num)) (by norm_num [hp.1])

/-- The conditions of `EdgeDifferenceNextToRightAnglesIsLocallyRupert` can be satisfied with a negative coordinate. -/
theorem seven_next (hp : Orthonormal ℝ p) : IsLocallyRupert ({∑ l, (![-(1 / 10), 1 / 10, 0] : Fin 3 → ℝ) l • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, seven l m • p m) := by
  refine MinimalityExtra.edgeDifferenceNextToRightAnglesIsLocallyRupert p _ _ _ (fun _ => 5 / 8) _ 0 1 2 (3 / 10) hp.linearIndependent seven_faces seven_top (fun _ _ h => hp.2 h) (by norm_num [Fin.sum_univ_three]) (fun l => ?_) (fun l => ?_) ?_
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [seven]) (by norm_num) (by norm_num [seven, hp.1]) (.inl (by norm_num)) (by norm_num [hp.1])
  · fin_cases l <;> norm_num [Fin.sum_univ_three]
  · fin_cases l <;> norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]

/-- The conditions of `WeightedViewBelowRightAnglesIsLocallyRupert` can be satisfied. -/
theorem nine_lower (hp : Orthonormal ℝ p) : IsLocallyRupert ({∑ l, (1 / 4 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, nine l m • p m) := by
  have hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0 := fun _ _ h => hp.2 h
  refine MinimalityExtra.weightedViewBelowRightAnglesIsLocallyRupert p _ _ _ (fun _ => 1 / 2) (fun _ => 1 / 4) 0 1 2 0 1 0 ![1 / 5, 9 / 10, -(1 / 10)] hp.linearIndependent nine_faces nine_top hr (fun _ => by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) le_rfl zero_le_one le_rfl (by norm_num [nine]) (by norm_num [nine]) (by norm_num [nine]) (by norm_num) (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three]) (.inl rfl) ?_ ?_
  · rw [inner_edge' hr]; change _ < ⟪dir p (nine 1), dir p _⟫; rw [inner_dir hr]; norm_num [nine, Fin.sum_univ_three, hp.1]
  · change ⟪dir p (nine 1), dir p _⟫ < ⟪dir p (nine 0), dir p _⟫; rw [inner_dir hr, inner_dir hr]; norm_num [nine, Fin.sum_univ_three, hp.1]

/-- The conditions of `WeightedViewNextToTheTipIsLocallyRupert` can be satisfied with a negative coordinate. -/
theorem nine_next (hp : Orthonormal ℝ p) : IsLocallyRupert ({∑ l, (![-(1 / 10), 1 / 10, 0] : Fin 3 → ℝ) l • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, nine l m • p m) := by
  have hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0 := fun _ _ h => hp.2 h
  refine MinimalityExtra.weightedViewNextToTheTipIsLocallyRupert p _ _ _ (fun _ => 1 / 2) _ 0 1 2 0 1 0 ![1 / 5, 9 / 10, -(1 / 10)] hp.linearIndependent nine_faces nine_top (by norm_num [Fin.sum_univ_three]) (fun l => ?_) (fun l => ?_) ?_
    (by decide) (by decide) (by decide) le_rfl zero_le_one le_rfl (by norm_num [nine]) (by norm_num [nine]) (by norm_num [nine]) (by norm_num) (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three]) (.inl rfl) ?_ ?_ (.inr (.inl ?_))
  · fin_cases l <;> norm_num [Fin.sum_univ_three]
  · fin_cases l <;> norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
  · rw [inner_edge' hr]; change _ < ⟪dir p (nine 1), dir p _⟫; rw [inner_dir hr]; norm_num [nine, Fin.sum_univ_three, hp.1]
  · change ⟪dir p (nine 1), dir p _⟫ < ⟪dir p (nine 0), dir p _⟫; rw [inner_dir hr, inner_dir hr]; norm_num [nine, Fin.sum_univ_three, hp.1]
  · rw [inner_edge' hr]; change ⟪dir p ![-(1 / 10), 1 / 10, 0], dir p _⟫ < _; rw [inner_dir hr]; norm_num [Fin.sum_univ_three, hp.1]

/-- The conditions of `CyclicTriangleBelowRightAnglesIsLocallyRupert` can be satisfied. -/
theorem cyclic_lower (hp : Orthonormal ℝ p) : IsLocallyRupert ({∑ l, (1 / 4 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, (![![1 / 2, 1, 1], ![1, 1 / 2, 1], ![1, 1, 1 / 2]] : Fin 3 → Fin 3 → ℝ) l m • p m) :=
  MinimalityExtra.cyclicTriangleBelowRightAnglesIsLocallyRupert p (1 / 2) 1 1 (fun _ => 1 / 4) hp.linearIndependent (fun _ _ h => hp.2 h) (fun _ => by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (.inl le_rfl)

/-- The edges of an example with a right angle in the base. -/
noncomputable def wide : Fin 3 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 1]]

/-- The conditions of `AltitudeWithObtuseBaseIsLocallyRupert` can be satisfied. -/
theorem wide_isLocallyRupert : IsLocallyRupert (tipAndTwoTriangles wide seven) := by
  have hp : LinearIndependent ℝ wide := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e := fun l => congrFun (congrArg WithLp.ofLp hg) l
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp [wide, Fin.sum_univ_three] at e0 e1 e2
    intro i; fin_cases i
    exacts [e0, by simpa [e2] using e1, e2]
  refine MinimalityExtra.altitudeWithObtuseBaseIsLocallyRupert wide seven _ _ (fun _ => 5 / 8) 0 1 2 (1 / 2) hp seven_faces seven_top (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num [seven]) ?_
  · norm_num [wide, PiLp.inner_apply, Fin.sum_univ_three]
  · norm_num [wide, PiLp.inner_apply, Fin.sum_univ_three]
  · norm_num [wide, PiLp.inner_apply, Fin.sum_univ_three]
  · norm_num [wide, PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq]
  · norm_num [wide, seven, PiLp.inner_apply, Fin.sum_univ_three]

end Examples

end MinimalityExtra.LowerTips
