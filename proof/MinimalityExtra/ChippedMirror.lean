module

public import MinimalityExtra.ChippedFamily
public import MinimalityExtra.MirrorCap

/-!
# The Chipped M18 at the normals of its mirrors

The shadow along the normal of a mirror is a polygon with 6 corners. Each corner is one vertex in the plane of the mirror, or a mirror pair. The rows
of its corners and sides leave only the zero motion (`rigidAlong_chipped`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ChippedRigid

open MinimalityExtra MirrorView

/-- The solid in the frame of the mirror that exchanges the edges `p₀` and `p₂`: the third axis is the normal. For `c² = h² = 1 / 2` the three
points `(c, 0, h)`, `(0, 1, 0)`, `(c, 0, -h)` are orthonormal. -/
noncomputable def turned (c h : ℝ) (i : Fin 19) : ℝ³ :=
  atEdges ![!₂[c, 0, h], !₂[0, 1, 0], !₂[c, 0, -h]] (chippedCoord (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) i)

/-- `X + H`, `Y` and `X - H` for the coordinates `(X, Y, H)` of the vertices, times 3564. -/
def shadow : Fin 19 → ℤ × ℤ × ℤ := ![(3498, 0, 3498), (3487, 77, 3487), (3564, 0, 3410), (3634, 896, 3018), (4222, 308, 2430), (0, 0, 0), (3784, 2816, 1848), (5632, 968, 0), (1204, 3326, 588), (4222, 308, -2430),
  (77, 3487, 77), (3564, 0, -3410), (0, 3498, 0), (3498, 0, -3498), (77, 3487, -77), (3487, 77, -3487), (1204, 3326, -588), (3634, 896, -3018), (3784, 2816, -1848)]

theorem turned_eq (c h : ℝ) (i : Fin 19) : turned c h i 0 = c * ((shadow i).1 / 3564) ∧ turned c h i 1 = (shadow i).2.1 / 3564 ∧
    turned c h i 2 = h * ((shadow i).2.2 / 3564) := by
  simp only [turned, chippedCoord, chipY_published, chipS_published, chipH_published, atEdges]
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases i <;> simp [shadow] <;> ring

/-- The rows at the corner `i`: only this corner is extreme in the direction `ν`, and it is extreme in the direction `μ`. -/
theorem row {c h a β γ d ε φ : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) (hc2 : c ^ 2 = 1 / 2)
    (K : ∀ m0 m1 : ℝ, ∃ i, (∀ j, m0 * turned c h j 0 + m1 * turned c h j 1 ≤ m0 * turned c h i 0 + m1 * turned c h i 1) ∧
      (turned c h i 2 = 0 → m0 * (c * ε + a * turned c h i 0 + c * β * turned c h i 1)
        + m1 * (φ + 2 * c * γ * turned c h i 0 + d * turned c h i 1) ≤ 0) ∧
      (turned c h i 2 ≠ 0 → 0 ≤ a * m0 ^ 2 + (c * β + 2 * c * γ) * m0 * m1 + d * m1 ^ 2))
    (i : Fin 19) (μ0 μ1 ν0 ν1 : ℤ)
    (hm : ∀ j, μ0 * (shadow j).1 + μ1 * (shadow j).2.1 ≤ μ0 * (shadow i).1 + μ1 * (shadow i).2.1)
    (hn : ∀ j, ((shadow j).1 = (shadow i).1 ∧ (shadow j).2.1 = (shadow i).2.1 ∧ ((shadow i).2.2 = 0 ↔ (shadow j).2.2 = 0)) ∨
      ν0 * (shadow j).1 + ν1 * (shadow j).2.1 < ν0 * (shadow i).1 + ν1 * (shadow i).2.1) :
    ((shadow i).2.2 = 0 → μ0 * (ε + a * ((shadow i).1 / 3564) + β * ((shadow i).2.1 / 3564)) +
      μ1 * (φ + γ * ((shadow i).1 / 3564) + d * ((shadow i).2.1 / 3564)) ≤ 0) ∧
    ((shadow i).2.2 ≠ 0 → 0 ≤ 2 * a * (μ0 : ℝ) ^ 2 + (β + 2 * γ) * μ0 * μ1 + d * (μ1 : ℝ) ^ 2) := by
  have z : ∀ j, turned c h j 2 = 0 ↔ (shadow j).2.2 = 0 := by
    intro j
    rw [(turned_eq c h j).2.2]
    simp [hh]
  have e : ∀ (x y : ℤ) j, (x : ℝ) / c * turned c h j 0 + y * turned c h j 1 = ((x * (shadow j).1 + y * (shadow j).2.1 : ℤ) : ℝ) / 3564 := by
    intro x y j
    rw [(turned_eq c h j).1, (turned_eq c h j).2.1]
    push_cast
    field_simp
  have C := MirrorCap.corner K i (μ0 / c) μ1 (ν0 / c) ν1 (fun j => by
    rw [e, e]
    have : ((μ0 * (shadow j).1 + μ1 * (shadow j).2.1 : ℤ) : ℝ) ≤ (μ0 * (shadow i).1 + μ1 * (shadow i).2.1 : ℤ) := by exact_mod_cast hm j
    linarith) (fun j => by
    rcases hn j with ⟨h0, h1, h2⟩ | h1
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · rw [(turned_eq c h j).1, (turned_eq c h i).1, h0]
      · rw [(turned_eq c h j).2.1, (turned_eq c h i).2.1, h1]
      · rw [z, z]; exact h2.1
      · rw [ne_eq, ne_eq, z, z]; exact mt h2.2
    · right
      rw [e, e]
      have : ((ν0 * (shadow j).1 + ν1 * (shadow j).2.1 : ℤ) : ℝ) < (ν0 * (shadow i).1 + ν1 * (shadow i).2.1 : ℤ) := by exact_mod_cast h1
      linarith)
  rw [ne_eq, z, (turned_eq c h i).1, (turned_eq c h i).2.1] at C
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have h1 := C.1 h0
    have h2 : (μ0 : ℝ) / c * (c * ε + a * (c * ((shadow i).1 / 3564)) + c * β * ((shadow i).2.1 / 3564)) =
        μ0 * (ε + a * ((shadow i).1 / 3564) + β * ((shadow i).2.1 / 3564)) := by field_simp
    have h3 : 2 * c * γ * (c * ((shadow i).1 / 3564 : ℝ)) = γ * ((shadow i).1 / 3564) := by linear_combination 2 * γ * ((shadow i).1 / 3564) * hc2
    rw [h2, h3] at h1
    exact h1
  · have h1 := C.2 h0
    have h2 : a * (μ0 / c) ^ 2 = 2 * a * (μ0 : ℝ) ^ 2 := by rw [div_pow, hc2]; ring
    have h3 : (c * β + 2 * c * γ) * (μ0 / c) * μ1 = (β + 2 * γ) * μ0 * μ1 := by field_simp
    rw [h2, h3] at h1
    exact h1

/-- **The Chipped M18 is rigid at the normals of its mirrors.** -/
theorem rigidAlong_chipped {c h : ℝ} (hc2 : c ^ 2 = 1 / 2) (hh : h ≠ 0) : RigidAlong (turned c h) := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at hc2
  intro a b γ' d e φ K
  obtain ⟨β, rfl⟩ : ∃ β, b = c * β := ⟨b / c, by field_simp⟩
  obtain ⟨ε, rfl⟩ : ∃ ε, e = c * ε := ⟨e / c, by field_simp⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, γ' = 2 * c * γ := ⟨γ' / (2 * c), by field_simp⟩
  have r1 := (row hc hh hc2 K (5) (-1) (0) (-1) (-1) (by decide) (by decide)).1 (by decide)
  have r2 := (row hc hh hc2 K (5) (0) (-1) (-1) (-1) (by decide) (by decide)).1 (by decide)
  have r3 := (row hc hh hc2 K (2) (0) (-1) (22) (-48) (by decide) (by decide)).2 (by decide)
  have r4 := (row hc hh hc2 K (2) (22) (-47) (22) (-48) (by decide) (by decide)).2 (by decide)
  have r5 := (row hc hh hc2 K (7) (22) (-47) (23) (-46) (by decide) (by decide)).1 (by decide)
  have r6 := (row hc hh hc2 K (7) (1) (1) (23) (-46) (by decide) (by decide)).1 (by decide)
  have r7 := (row hc hh hc2 K (6) (1) (1) (18) (87) (by decide) (by decide)).2 (by decide)
  have r8 := (row hc hh hc2 K (6) (17) (86) (18) (87) (by decide) (by decide)).2 (by decide)
  have r9 := (row hc hh hc2 K (8) (17) (86) (18) (93) (by decide) (by decide)).2 (by decide)
  have r10 := (row hc hh hc2 K (8) (1) (7) (18) (93) (by decide) (by decide)).2 (by decide)
  have r11 := (row hc hh hc2 K (12) (1) (7) (0) (7) (by decide) (by decide)).1 (by decide)
  have r12 := (row hc hh hc2 K (12) (-1) (0) (0) (7) (by decide) (by decide)).1 (by decide)
  clear K
  simp only [shadow, Matrix.cons_val] at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  norm_num at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  have ha : a = 0 := by linarith
  have hd : d = 0 := by linarith
  have hβ : β = 0 := by linarith
  have hγ : γ = 0 := by linarith
  have hε : ε = 0 := by linarith
  have hφ : φ = 0 := by linarith
  simp [ha, hd, hβ, hγ, hε, hφ]

end ChippedRigid
