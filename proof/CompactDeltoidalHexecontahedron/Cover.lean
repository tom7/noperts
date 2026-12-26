module

public import CompactDeltoidalHexecontahedron.Frame

@[expose] public section

/-!
# How the charts cover the poses near a tie

`near_cover`: the poses with `|W₁|, |W₂| ≤ S`, `|a₂|, |a₃| ≤ K₁ S` and `|a₁| ≤ K₂ S²`, where `W₂ ≥ 0`. Here `a₁` counts as a square: turning around the view moves the vertices much
more than the other two rotations. Let `v` be the larger of `|W₁|`, `|W₂|`, and `z` the largest of `|a₂| / K₁`, `|a₃| / K₁` and `√(|a₁| / K₂)`. If `z ≤ v`, a pose is in a chart with
`s = v`, and else in a chart with `s = z`. Each kind of chart has one chart for each face of the domains of `W` and of `a`.

`tube_cover`: the poses near those where two pairs of edges stay pinned (`InTube`).
-/

namespace CompactDeltoidalHexecontahedron

open Compact Compact.Field

/-- A face of `[-1, 1] × [0, 1]`; the face `y₂ = 0` isn't needed. -/
def Side (y1 y2 : ℝ) : Prop := (-1 ≤ y1 ∧ y1 ≤ 1) ∧ (0 ≤ y2 ∧ y2 ≤ 1) ∧ (y1 = 1 ∨ y1 = -1 ∨ y2 = 1)

/-- A face of the cube. -/
def Face (c1 c2 c3 : ℝ) : Prop :=
  (-1 ≤ c1 ∧ c1 ≤ 1) ∧ (-1 ≤ c2 ∧ c2 ≤ 1) ∧ (-1 ≤ c3 ∧ c3 ≤ 1) ∧ ((c1 = 1 ∨ c1 = -1) ∨ (c2 = 1 ∨ c2 = -1) ∨ (c3 = 1 ∨ c3 = -1))

/-- Three numbers in `[-1, 1]` are a multiple of a point on a face. -/
theorem exists_face {A1 A2 A3 : ℝ} (h1 : |A1| ≤ 1) (h2 : |A2| ≤ 1) (h3 : |A3| ≤ 1) :
    ∃ r c1 c2 c3, 0 ≤ r ∧ r ≤ 1 ∧ Face c1 c2 c3 ∧ A1 = r * c1 ∧ A2 = r * c2 ∧ A3 = r * c3 := by
  obtain ⟨r, c, hr, hr', h, i, hi⟩ := polar ![A1, A2, A3] (m := 1) (by intro i; fin_cases i <;> assumption)
  refine ⟨r, c 0, c 1, c 2, hr, hr', ⟨(h 0).2.1, (h 1).2.1, (h 2).2.1, ?_⟩, (h 0).1, (h 1).1, (h 2).1⟩
  fin_cases i
  exacts [.inl hi, .inr (.inl hi), .inr (.inr hi)]

theorem near_cover {P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {K1 K2 S : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2) (h0 : ∀ W1 W2, P W1 W2 0 0 0)
    (hid : ∀ {v y1 y2 r c1 c2 c3 : ℝ}, 0 < v → v ≤ S → Side y1 y2 → 0 ≤ r → r ≤ 1 → Face c1 c2 c3 → P (v * y1) (v * y2) (K2 * v ^ 2 * (r * c1)) (K1 * v * (r * c2)) (K1 * v * (r * c3)))
    (hfar : ∀ {z t y1 y2 c1 c2 c3 : ℝ}, 0 < z → z ≤ S → 0 ≤ t → t ≤ 1 → Side y1 y2 → Face c1 c2 c3 → P (z * (t * y1)) (z * (t * y2)) (K2 * z ^ 2 * c1) (K1 * z * c2) (K1 * z * c3))
    {W1 W2 a1 a2 a3 : ℝ} (hS : 0 ≤ S) (h1 : |W1| ≤ S) (h2 : 0 ≤ W2) (h2' : W2 ≤ S) (g1 : |a1| ≤ K2 * S ^ 2) (g2 : |a2| ≤ K1 * S) (g3 : |a3| ≤ K1 * S) : P W1 W2 a1 a2 a3 := by
  obtain ⟨v, y, hv, hv', hy, i, hi⟩ := polar ![W1, W2] (m := S) (by intro i; fin_cases i; exacts [h1, (abs_of_nonneg h2).trans_le h2'])
  have e1 : W1 = v * y 0 := (hy 0).1
  have e2 : W2 = v * y 1 := (hy 1).1
  have y1 : 0 ≤ y 1 := (hy 1).2.2 h2
  have side : Side (y 0) (y 1) := ⟨(hy 0).2.1, ⟨y1, (hy 1).2.1.2⟩, by
    fin_cases i
    · exact hi.imp_right .inl
    · exact .inr (.inr (hi.resolve_right fun h => by have : y 1 = -1 := h; linarith))⟩
  -- the size of the rotation
  let q : ℝ := √(|a1| / K2)
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q2 : |a1| = K2 * q ^ 2 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  set z := Max.max q (Max.max (|a2| / K1) (|a3| / K1)) with hz
  have z1 : q ≤ z := le_max_left _ _
  have z2 : |a2| / K1 ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have z3 : |a3| / K1 ≤ z := (le_max_right _ _).trans (le_max_right _ _)
  have z0 : 0 ≤ z := q0.trans z1
  have zS : z ≤ S := by
    refine max_le ?_ (max_le ?_ ?_)
    · refine Real.sqrt_le_iff.mpr ⟨hS, ?_⟩; rw [div_le_iff₀ hK2]; linarith
    · rw [div_le_iff₀ hK1]; linarith
    · rw [div_le_iff₀ hK1]; linarith
  have b1 : ∀ {s : ℝ}, 0 < s → z ≤ s → |a1 / (K2 * s ^ 2)| ≤ 1 := fun {s} hs h => by
    rw [abs_div, abs_of_pos (by positivity : 0 < K2 * s ^ 2), div_le_one (by positivity), q2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 (z1.trans h) 2) hK2.le
  have b2 : ∀ {a s : ℝ}, 0 < s → |a| / K1 ≤ z → z ≤ s → |a / (K1 * s)| ≤ 1 := fun {a s} hs h h' => by
    rw [abs_div, abs_of_pos (by positivity : 0 < K1 * s), div_le_one (by positivity)]
    have := (div_le_iff₀ hK1).mp (h.trans h')
    linarith
  rcases le_or_gt z v with h | h
  · rcases hv.eq_or_lt with rfl | hv
    · have hz0 : z = 0 := le_antisymm h z0
      have n1 : a1 = 0 := by rw [← abs_eq_zero, q2, le_antisymm (z1.trans hz0.le) q0]; ring
      have n2 : ∀ {a : ℝ}, |a| / K1 ≤ z → a = 0 := fun {a} h => by
        rw [hz0, div_le_iff₀ hK1, zero_mul] at h; exact abs_nonpos_iff.mp h
      rw [n1, n2 z2, n2 z3]; exact h0 _ _
    · obtain ⟨r, c1, c2, c3, hr, hr', hc, f1, f2, f3⟩ := exists_face (b1 hv h) (b2 hv z2 h) (b2 hv z3 h)
      have := hid hv hv' side hr hr' hc
      rw [← f1, ← f2, ← f3, ← e1, ← e2] at this
      convert this using 1 <;> field_simp
  · have hz' : 0 < z := hv.trans_lt h
    have pm : ∀ {x y : ℝ}, |x| = y → 0 < y → x / y = 1 ∨ x / y = -1 := fun {x y} h hy => by
      rcases abs_choice x with e | e
      · left; rw [← h, e, div_self]; rw [e] at h; rw [h]; exact hy.ne'
      · right; rw [div_eq_iff hy.ne', ← h, e]; ring
    have pm2 : ∀ {a : ℝ}, |a| / K1 = z → a / (K1 * z) = 1 ∨ a / (K1 * z) = -1 := fun h => pm (by rw [← h]; field_simp) (by positivity)
    have := hfar (t := v / z) hz' zS (by positivity) ((div_le_one hz').mpr h.le) side ⟨abs_le.mp (b1 hz' le_rfl), abs_le.mp (b2 hz' z2 le_rfl), abs_le.mp (b2 hz' z3 le_rfl), by
      rcases max_choice q (Max.max (|a2| / K1) (|a3| / K1)) with g | g
      · exact .inl (pm (by rw [q2, hz, g]) (by positivity))
      · rcases max_choice (|a2| / K1) (|a3| / K1) with g' | g'
        · exact .inr (.inl (pm2 (g'.symm.trans g.symm)))
        · exact .inr (.inr (pm2 (g'.symm.trans g.symm)))⟩
    convert this using 1 <;> (try rw [e1]) <;> (try rw [e2]) <;> field_simp

/-! ### The tube -/

/-- The poses near those where two pairs of edges stay pinned. For the quaternion `h + a₁ e₁ + a₂ e₂ + a₃ e₃`, the numbers `D₀`, …, `D₃` are the coordinates of its product with
`N - W₁ e₃ - W₂ e₂`. -/
structure InTube (N W1 W2 h a1 a2 a3 : ℝ) : Prop where
  N_pos : 0 < N
  W1_pos : 0 < W1
  W1_le : 64 * W1 ≤ 5 * N
  W2_le : 8 * |W2| ≤ 3 * W1
  D0_pos : 0 < N * h + E2 * (W2 * a2) + E3 * (W1 * a3)
  D1_le : |N * a1 - k1 * (W1 * a2 - W2 * a3)| * N ^ 2 ≤ 16 * W1 ^ 2 * (N * h + E2 * (W2 * a2) + E3 * (W1 * a3))
  D2_le : 16 * |N * a2 - W2 * h + k2 * (W1 * a1)| * N ≤ 5 * W1 * (N * h + E2 * (W2 * a2) + E3 * (W1 * a3))
  D3_le : 16 * |N * a3 - W1 * h - k3 * (W2 * a1)| * N ≤ 5 * W1 * (N * h + E2 * (W2 * a2) + E3 * (W1 * a3))

theorem Frame.NoPassage.scale {f : Frame} {N W1 W2 q a1 a2 a3 : ℝ} (h : f.NoPassage N W1 W2 q a1 a2 a3) {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) :
    f.NoPassage (c * N) (c * W1) (c * W2) (k * q) (k * a1) (k * a2) (k * a3) := fun hp => h (by
  have := passage_scale (inv_ne_zero hc) (inv_ne_zero hk) hp
  have e1 : c⁻¹ • f.view (c * N) (c * W1) (c * W2) = f.view N W1 W2 := by
    funext i; simp only [view, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; field_simp
  have e2 : k⁻¹ • f.rot (k * a1) (k * a2) (k * a3) = f.rot a1 a2 a3 := by
    funext i; simp only [rot, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; field_simp
  rwa [e1, e2, inv_mul_cancel_left₀ hk] at this)

theorem tube_cover (htube : ∀ {s x r c1 c2 c3 : ℝ}, 0 < s → s ≤ 5 / 64 → 0 ≤ x → x ≤ 3 / 8 → 0 ≤ r → r ≤ 1 → Face c1 c2 c3 → ∀ {W2 d1 d2 d3 : ℝ}, W2 = s * x →
      d1 = 16 * s ^ 2 * (r * c1) → d2 = 5 / 16 * s * (r * c2) → d3 = 5 / 16 * s * (r * c3) →
      tie.NoPassage 1 s W2 (1 - E2 * (W2 * d2) - E3 * (s * d3)) (d1 + k1 * (s * d2 - W2 * d3)) (d2 + W2 - k2 * (s * d1)) (d3 + s + k3 * (W2 * d1)))
    {N W1 W2 h a1 a2 a3 : ℝ} (H : InTube N W1 W2 h a1 a2 a3) (h2 : 0 ≤ W2) : tie.NoPassage N W1 W2 h a1 a2 a3 := by
  obtain ⟨hN, hW, hW', hW2, h0, h1, h3, h4⟩ := H
  rw [abs_of_nonneg h2] at hW2
  set D0 := N * h + E2 * (W2 * a2) + E3 * (W1 * a3) with e0
  set D1 := N * a1 - k1 * (W1 * a2 - W2 * a3) with e1
  set D2 := N * a2 - W2 * h + k2 * (W1 * a1) with e2
  set D3 := N * a3 - W1 * h - k3 * (W2 * a1) with e3
  have b1 : |D1 / D0 / (16 * (W1 / N) ^ 2)| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos h0, abs_of_pos (by positivity : 0 < 16 * (W1 / N) ^ 2), div_le_one (by positivity), div_le_iff₀ h0, div_pow, mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    exact h1
  have b2 : ∀ {D : ℝ}, 16 * |D| * N ≤ 5 * W1 * D0 → |D / D0 / (5 / 16 * (W1 / N))| ≤ 1 := fun {D} h => by
    rw [abs_div, abs_div, abs_of_pos h0, abs_of_pos (by positivity : 0 < 5 / 16 * (W1 / N)), div_le_one (by positivity), div_le_iff₀ h0, mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨r, c1, c2, c3, hr, hr', hc, f1, f2, f3⟩ := exists_face b1 (b2 h3) (b2 h4)
  have hN' := hN.ne'
  have hW'' := hW.ne'
  have h0' := h0.ne'
  have := htube (s := W1 / N) (x := W2 / W1) (by positivity) (by rw [div_le_iff₀ hN]; linarith) (by positivity) (by rw [div_le_iff₀ hW]; linarith) hr hr' hc
    (W2 := W2 / N) (d1 := D1 / D0) (d2 := D2 / D0) (d3 := D3 / D0) (by field_simp) (by rw [← f1]; field_simp) (by rw [← f2]; field_simp) (by rw [← f3]; field_simp)
  -- the product of the quaternions is a multiple of the given one
  have pK : 0 < E3 * W1 ^ 2 + E2 * W2 ^ 2 + N ^ 2 := by have := golden_pos; unfold E2 E3; positivity
  have := this.scale hN' (k := N * D0 / (E3 * W1 ^ 2 + E2 * W2 ^ 2 + N ^ 2)) (by positivity)
  have c2' := k1_k2
  have c3' := k1_k3
  have c4 : k3 * E3 = k2 * E2 := by rw [← c2', ← c3']; ring
  have pK' := pK.ne'
  convert this using 1
  · ring
  · field_simp
  · field_simp
  · rw [eq_comm, div_mul_eq_mul_div, div_eq_iff pK']
    have : N * D0 * (1 - E2 * (W2 / N * (D2 / D0)) - E3 * (W1 / N * (D3 / D0))) = N * D0 - E2 * (W2 * D2) - E3 * (W1 * D3) := by field_simp
    rw [this, e0, e2, e3]
    linear_combination (W1 * W2 * a1) * c4
  · rw [eq_comm, div_mul_eq_mul_div, div_eq_iff pK']
    have : N * D0 * (D1 / D0 + k1 * (W1 / N * (D2 / D0) - W2 / N * (D3 / D0))) = N * D1 + k1 * (W1 * D2 - W2 * D3) := by field_simp
    rw [this, e1, e2, e3]
    linear_combination (W1 ^ 2 * a1) * c2' + (W2 ^ 2 * a1) * c3'
  · rw [eq_comm, div_mul_eq_mul_div, div_eq_iff pK']
    have : N * D0 * (D2 / D0 + W2 / N - k2 * (W1 / N * (D1 / D0))) = N * D2 + W2 * D0 - k2 * (W1 * D1) := by field_simp
    rw [this, e0, e1, e2]
    linear_combination (W1 ^ 2 * a2 - W1 * W2 * a3) * c2'
  · rw [eq_comm, div_mul_eq_mul_div, div_eq_iff pK']
    have : N * D0 * (D3 / D0 + W1 / N + k3 * (W2 / N * (D1 / D0))) = N * D3 + W1 * D0 + k3 * (W2 * D1) := by field_simp
    rw [this, e0, e1, e3]
    linear_combination (W2 ^ 2 * a3 - W1 * W2 * a2) * c3'

end CompactDeltoidalHexecontahedron

end
