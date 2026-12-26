module

public import CompactSevenFaces.Sound
public import MinimalityExtra.ThreefoldFaces

@[expose] public section

/-!
# Solids with seven faces and a symmetry of order three: from the trees to the witnesses

If the boxes of a chart pass the test, then there are a view and a motion for all solids of the chart.
-/

namespace CompactSevenFaces

open Compact.Local MinimalityExtra MinimalityExtra.ThreefoldBoxes

section Values
variable {x : V5 ℝ} {u : ℕ → ℝ}

theorem par_val (first : Bool) : parVal x u (par first (.var 0) (.var 1) (.var 2)) = par first x.x0 x.x1 x.x2 := by
  cases first <;> simp [parVal, par, mkPar, V5.at]

theorem vert_val (P : Par Expr) (v : ℕ) : val4 x u (vert P v) = vert (parVal x u P) v := by
  unfold vert; split <;> simp [val4, val3, parVal]

theorem hexPar_val : parVal x u (ThreefoldHexagon.par (.var 0) (.var 1) (.var 2)) = ThreefoldHexagon.par x.x0 x.x1 x.x2 := by
  simp [parVal, ThreefoldHexagon.par, ThreefoldHexagon.hexPar, V5.at]

theorem hexVert_val (P : Par Expr) (v : ℕ) : val4 x u (ThreefoldHexagon.vert P v) = ThreefoldHexagon.vert (parVal x u P) v := by
  unfold ThreefoldHexagon.vert; dsimp only; split <;> simp [val4, val3, parVal]

end Values

/-- The solids in these boxes are small. -/
theorem le_of_smallSum {k c : V5 ℕ} (h : smallSum k c = true) {x : V5 ℝ} (hx : InBox k c x) (h2 : 0 ≤ x.x2) :
    x.x0 + x.x1 * (1 + x.x2) ≤ 3 / 8 := by
  have hs : (8 * ((c.x0 + 1) * (2 ^ k.x1 * 2 ^ k.x2) + 2 ^ k.x0 * ((c.x1 + 1) * (2 ^ k.x2 + (c.x2 + 1)))) : ℝ) ≤ 3 * (2 ^ k.x0 * (2 ^ k.x1 * 2 ^ k.x2)) := by
    have := Nat.le_of_ble_eq_true h
    exact_mod_cast this
  have b0 : (2 : ℝ) ^ k.x0 * x.x0 ≤ c.x0 + 1 := by simpa [pows, high, V5.at] using (hx 0).2
  have b1 : (2 : ℝ) ^ k.x1 * x.x1 ≤ c.x1 + 1 := by simpa [pows, high, V5.at] using (hx 1).2
  have b2 : (2 : ℝ) ^ k.x2 * x.x2 ≤ c.x2 + 1 := by simpa [pows, high, V5.at] using (hx 2).2
  have p0 : (0 : ℝ) < 2 ^ k.x0 := by positivity
  have p1 : (0 : ℝ) < 2 ^ k.x1 := by positivity
  have p2 : (0 : ℝ) < 2 ^ k.x2 := by positivity
  generalize (2 : ℝ) ^ k.x0 = a at *
  generalize (2 : ℝ) ^ k.x1 = b at *
  generalize (2 : ℝ) ^ k.x2 = d at *
  have q0 : a * x.x0 * (b * d) ≤ (c.x0 + 1) * (b * d) := mul_le_mul_of_nonneg_right b0 (by positivity)
  have q1 : a * (b * x.x1 * (d + d * x.x2)) ≤ a * ((c.x1 + 1) * (d + (c.x2 + 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul b1 (by linarith) (by positivity) (by positivity)) p0.le
  refine le_of_mul_le_mul_right ?_ (mul_pos p0 (mul_pos p1 p2))
  nlinarith

theorem hasWitness_triangle {first : Bool} {x : V5 ℝ} (h : Covered (triangle first) x) (h2 : 0 ≤ x.x2) :
    (first = true ∧ x.x0 + x.x1 * (1 + x.x2) ≤ 3 / 8) ∨ HasWitness first x.x0 x.x1 x.x2 x.x3 := by
  rcases h with ⟨k, c, hs, hx⟩ | ⟨t, u, h⟩
  · cases first
    · exact absurd hs Bool.false_ne_true
    · exact Or.inl ⟨rfl, le_of_smallSum hs hx h2⟩
  · refine Or.inr ⟨witOf u, front t, ?_⟩
    have := free_of_ineqs h
    simp only [triangle, vert_val, par_val] at this
    exact this

theorem hasWitness_hexagon {x : V5 ℝ} (h : Covered hexagon x) : ThreefoldHexagon.HasWitness x.x0 x.x1 x.x2 x.x3 := by
  rcases h with ⟨k, c, hs, -⟩ | ⟨t, u, h⟩
  · exact absurd hs Bool.false_ne_true
  · refine ⟨witOf u, ThreefoldHexagon.front t, ?_⟩
    have := free_of_ineqs h
    simp only [hexagon, hexVert_val, hexPar_val] at this
    exact this

/-- A point is in a box of the size 1 in all variables but the first one. -/
theorem inBox {k c : ℕ} {x y s l : ℝ} (hx : c ≤ 2 ^ k * x) (hx1 : 2 ^ k * x ≤ c + 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) : InBox ⟨k, 0, 0, 0, 0⟩ ⟨c, 0, 0, 0, 0⟩ ⟨x, y, s, l, 0⟩ := by
  intro i
  fin_cases i <;> simp [pows, low, high, V5.at, *]

theorem hasWitnesses_first (h : Ok (triangle true) ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩) : HasWitnesses true :=
  fun _ _ _ _ hx hx1 hy hy1 hs hs1 hl hl1 =>
    hasWitness_triangle (h.sound rfl (inBox (by simpa using hx) (by simpa using hx1) hy hy1 hs hs1 hl hl1)) hs

theorem hasWitnesses_second (h₁ : Ok (triangle false) ⟨2, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩) (h₂ : Ok (triangle false) ⟨3, 0, 0, 0, 0⟩ ⟨2, 0, 0, 0, 0⟩) :
    HasWitnesses false := by
  intro x y s l hx hx1 hy hy1 hs hs1 hl hl1
  simp only [Bool.false_eq_true, ite_false] at hx1
  rcases le_total x (1 / 4) with hq | hq
  · exact hasWitness_triangle (h₁.sound rfl (inBox (by push_cast; linarith) (by push_cast; linarith) hy hy1 hs hs1 hl hl1)) hs
  · exact hasWitness_triangle (h₂.sound rfl (inBox (by push_cast; linarith) (by push_cast; linarith) hy hy1 hs hs1 hl hl1)) hs

theorem hasWitnesses_hexagon (h : Ok hexagon ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩) : ThreefoldHexagon.HasWitnesses :=
  fun _ _ _ _ hx hx1 hy hy1 hs hs1 hl hl1 =>
    hasWitness_hexagon (h.sound rfl (inBox (by simpa using hx) (by simpa using hx1) hy hy1 hs hs1 hl hl1))

end CompactSevenFaces

end
