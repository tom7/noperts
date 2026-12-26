module

public import CompactDeltoidalHexecontahedron.Golden
public import CompactDeltoidalHexecontahedron.Cover
public import CompactDeltoidalHexecontahedron.Tile

@[expose] public section

/-!
# The boxes that are left to the charts

The cover of the deltoidal hexecontahedron leaves boxes near four views. Around `(1, 0, 0)` there is one region (`axisRegion`). Around the three images of `b₁` in the domain of the views
there are the regions `InCap` and `InTube`. They aren't given by linear inequalities, so the cover has a list of boxes, and `Tile.ok` tests that a box is in one of them.

All conditions of the test are of the form `0 ≤ f` where `f` is linear in the view and linear in the rotation, so it is enough to test the corners of a box. For the tube, `N` is replaced
by its largest value and `W₁` by its smallest one first.
-/

namespace CompactDeltoidalHexecontahedron

open Compact Compact.Field
open scoped Matrix

local notation "φ" => Compact.golden

/-! ### Linear functions on a box -/

/-- The point `(x, y, z)` is between the points of the list: a function `A + B x + C y + D z` that isn't negative on the list isn't negative there. -/
def Between3 (V : List (ℝ × ℝ × ℝ)) (x y z : ℝ) : Prop := ∀ A B C D : ℝ, (∀ v ∈ V, 0 ≤ A + B * v.1 + C * v.2.1 + D * v.2.2) → 0 ≤ A + B * x + C * y + D * z

theorem ends {A B x l r : ℝ} (hl : l ≤ x) (hr : x ≤ r) (h1 : 0 ≤ A + B * l) (h2 : 0 ≤ A + B * r) : 0 ≤ A + B * x := by
  rcases le_total 0 B with h | h
  · linarith [mul_le_mul_of_nonneg_left hl h]
  · linarith [mul_le_mul_of_nonpos_left hr h]

/-- The corners of a box. -/
def corners {α : Type*} (x0 x1 y0 y1 z0 z1 : α) : List (α × α × α) :=
  [(x0, y0, z0), (x1, y0, z0), (x0, y1, z0), (x1, y1, z0), (x0, y0, z1), (x1, y0, z1), (x0, y1, z1), (x1, y1, z1)]

theorem between_corners {x y z x0 x1 y0 y1 z0 z1 : ℝ} (hx : x0 ≤ x ∧ x ≤ x1) (hy : y0 ≤ y ∧ y ≤ y1) (hz : z0 ≤ z ∧ z ≤ z1) : Between3 (corners x0 x1 y0 y1 z0 z1) x y z := by
  intro A B C D h
  simp only [corners, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e : ∀ {y' z'}, 0 ≤ A + B * x0 + C * y' + D * z' → 0 ≤ A + B * x1 + C * y' + D * z' → 0 ≤ A + B * x + C * y' + D * z' := fun {y' z'} h h' => by
    have := ends (A := A + C * y' + D * z') (B := B) hx.1 hx.2 (by linarith) (by linarith)
    linarith
  have f : ∀ {z'}, 0 ≤ A + B * x + C * y0 + D * z' → 0 ≤ A + B * x + C * y1 + D * z' → 0 ≤ A + B * x + C * y + D * z' := fun {z'} h h' => by
    have := ends (A := A + B * x + D * z') (B := C) hy.1 hy.2 (by linarith) (by linarith)
    linarith
  exact ends hz.1 hz.2 (f (e h1 h2) (e h3 h4)) (f (e h5 h6) (e h7 h8))

/-- The same after a linear map. -/
theorem Between3.map {V : List (ℝ × ℝ × ℝ)} {x y z : ℝ} (h : Between3 V x y z) (a b c : ℝ × ℝ × ℝ) :
    Between3 (V.map fun v => (dot a v.1 v.2.1 v.2.2, dot b v.1 v.2.1 v.2.2, dot c v.1 v.2.1 v.2.2)) (dot a x y z) (dot b x y z) (dot c x y z) := by
  intro A B C D H
  have := h A (B * a.1 + C * b.1 + D * c.1) (B * a.2.1 + C * b.2.1 + D * c.2.1) (B * a.2.2 + C * b.2.2 + D * c.2.2) fun v hv => by
    refine (H _ (List.mem_map_of_mem hv)).trans_eq ?_
    simp only [dot]; ring
  refine this.trans_eq ?_
  simp only [dot]; ring

/-! ### The regions in coordinates -/

/-- The poses near the view `b₁` with a small rotation, for the quaternion `h + a₁ e₁ + a₂ e₂ + a₃ e₃`: `|W₁|, |W₂| ≤ S N`, `|a₂|, |a₃| ≤ 3 / 2 S` and `|a₁| ≤ 12 S²`, where `S = 5 / 256`. -/
structure InCap (N W1 W2 h a1 a2 a3 : ℝ) : Prop where
  N_pos : 0 < N
  h_pos : 0 < h
  W1_le : 256 * |W1| ≤ 5 * N
  W2_le : 256 * |W2| ≤ 5 * N
  a1_le : 16384 * |a1| ≤ 75 * h
  a2_le : 512 * |a2| ≤ 15 * h
  a3_le : 512 * |a3| ≤ 15 * h

/-- `|x| ≤ y` -/
def within (x y : Gold) : Bool := (y - x).nonneg && (y + x).nonneg

theorem val_within {x y : Gold} (h : within x y = true) : 0 ≤ y.val - x.val ∧ 0 ≤ y.val + x.val := by
  simp only [within, Bool.and_eq_true] at h
  have h1 := Gold.val_nonneg h.1
  have h2 := Gold.val_nonneg h.2
  simp only [Gold.val_sub, Gold.val_add] at h1 h2
  exact ⟨h1, h2⟩

/-- The test for the cap at the corners of the view and at those of the rotation. -/
def capTest (V U : List Vec) (h : Gold) : Bool :=
  V.all (fun v => ((2 : ℤ) * v.1 - h).nonneg && (within ((256 : ℤ) * v.2.1) ((5 : ℤ) * v.1) && within ((256 : ℤ) * v.2.2) ((5 : ℤ) * v.1))) &&
    U.all fun u => within ((16384 : ℤ) * u.1) ((75 : ℤ) * h) && (within ((512 : ℤ) * u.2.1) ((15 : ℤ) * h) && within ((512 : ℤ) * u.2.2) ((15 : ℤ) * h))

/-- The product of the quaternion with `N - W₁ e₃ - W₂ e₂`: `D₀`, `11 D₁`, `D₂` and `2 D₃`. -/
def D0 (h : Gold) (v u : Vec) : Gold := v.1 * h + ⟨3, 4⟩ * (v.2.2 * u.2.1) + ⟨4, 4⟩ * (v.2.1 * u.2.2)
def D1 (v u : Vec) : Gold := (11 : ℤ) * (v.1 * u.1) + ⟨24, 38⟩ * (v.2.1 * u.2.1 - v.2.2 * u.2.2)
def D2 (h : Gold) (v u : Vec) : Gold := v.1 * u.2.1 - v.2.2 * h + ⟨-24, 14⟩ * (v.2.1 * u.1)
def D3 (h : Gold) (v u : Vec) : Gold := (2 : ℤ) * (v.1 * u.2.2) - (2 : ℤ) * (v.2.1 * h) + ⟨17, -9⟩ * (v.2.2 * u.1)

/-- The test for the tube; `hi` is the largest `N`, and `lo` the smallest `W₁`. -/
def tubeTest (V U : List Vec) (h hi lo : Gold) : Bool :=
  lo.pos && (V.all (fun v => ((2 : ℤ) * v.1 - h).nonneg && ((hi - v.1).nonneg && ((v.2.1 - lo).nonneg && (((5 : ℤ) * v.1 - (64 : ℤ) * v.2.1).nonneg &&
    within ((8 : ℤ) * v.2.2) ((3 : ℤ) * v.2.1))))) &&
  U.all fun u => V.all fun v => ((2 : ℤ) * D0 h v u - v.1 * h).nonneg && (within (hi * hi * D1 v u) ((176 : ℤ) * (lo * lo) * D0 h v u) &&
    (within ((16 : ℤ) * hi * D2 h v u) ((5 : ℤ) * lo * D0 h v u) && within ((8 : ℤ) * hi * D3 h v u) ((5 : ℤ) * lo * D0 h v u))))

/-! ### The tests are correct -/

noncomputable def val3 (v : Vec) : ℝ × ℝ × ℝ := (v.1.val, v.2.1.val, v.2.2.val)

section
variable {V U : List Vec} {h hi lo : Gold} {N W1 W2 a1 a2 a3 : ℝ}

theorem Between3.of_val (H : Between3 (V.map val3) N W1 W2) (A B C D : ℝ) (h : ∀ v ∈ V, 0 ≤ A + B * v.1.val + C * v.2.1.val + D * v.2.2.val) : 0 ≤ A + B * N + C * W1 + D * W2 :=
  H A B C D fun v hv => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv; exact h w hw

theorem capTest_sound (ht : capTest V U h = true) (hh : 0 < h.val) (hV : Between3 (V.map val3) N W1 W2) (hU : Between3 (U.map val3) a1 a2 a3) : InCap N W1 W2 h.val a1 a2 a3 := by
  simp only [capTest, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨h1, h2⟩ := ht
  have n := hV.of_val (-h.val) 2 0 0 fun v hv => by have := Gold.val_nonneg (h1 v hv).1; simp at this; linarith
  have p1 := hV.of_val 0 5 (-256) 0 fun v hv => by have := (val_within (h1 v hv).2.1).1; simp at this; linarith
  have p2 := hV.of_val 0 5 256 0 fun v hv => by have := (val_within (h1 v hv).2.1).2; simp at this; linarith
  have p3 := hV.of_val 0 5 0 (-256) fun v hv => by have := (val_within (h1 v hv).2.2).1; simp at this; linarith
  have p4 := hV.of_val 0 5 0 256 fun v hv => by have := (val_within (h1 v hv).2.2).2; simp at this; linarith
  have q1 := hU.of_val (75 * h.val) (-16384) 0 0 fun v hv => by have := (val_within (h2 v hv).1).1; simp at this; linarith
  have q2 := hU.of_val (75 * h.val) 16384 0 0 fun v hv => by have := (val_within (h2 v hv).1).2; simp at this; linarith
  have q3 := hU.of_val (15 * h.val) 0 (-512) 0 fun v hv => by have := (val_within (h2 v hv).2.1).1; simp at this; linarith
  have q4 := hU.of_val (15 * h.val) 0 512 0 fun v hv => by have := (val_within (h2 v hv).2.1).2; simp at this; linarith
  have q5 := hU.of_val (15 * h.val) 0 0 (-512) fun v hv => by have := (val_within (h2 v hv).2.2).1; simp at this; linarith
  have q6 := hU.of_val (15 * h.val) 0 0 512 fun v hv => by have := (val_within (h2 v hv).2.2).2; simp at this; linarith
  constructor
  · linarith
  · exact hh
  · rcases abs_cases W1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · rcases abs_cases W2 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · rcases abs_cases a1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · rcases abs_cases a2 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · rcases abs_cases a3 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- A sum of multiples of `N h`, `D₀`, …, `D₃`. -/
noncomputable def sumD (c c0 c1 c2 c3 h N W1 W2 a1 a2 a3 : ℝ) : ℝ :=
  c * (N * h) + c0 * (N * h + E2 * (W2 * a2) + E3 * (W1 * a3)) + c1 * (N * a1 - k1 * (W1 * a2 - W2 * a3)) + c2 * (N * a2 - W2 * h + k2 * (W1 * a1)) +
    c3 * (N * a3 - W1 * h - k3 * (W2 * a1))

/-- It is linear in the view and linear in the rotation. -/
theorem sumD_nonneg (hV : Between3 (V.map val3) N W1 W2) (hU : Between3 (U.map val3) a1 a2 a3) (c c0 c1 c2 c3 h : ℝ)
    (H : ∀ u ∈ U, ∀ v ∈ V, 0 ≤ sumD c c0 c1 c2 c3 h v.1.val v.2.1.val v.2.2.val u.1.val u.2.1.val u.2.2.val) : 0 ≤ sumD c c0 c1 c2 c3 h N W1 W2 a1 a2 a3 := by
  have h1 : ∀ u ∈ U, 0 ≤ sumD c c0 c1 c2 c3 h N W1 W2 u.1.val u.2.1.val u.2.2.val := fun u hu => by
    refine (hV.of_val 0 (c * h + c0 * h + c1 * u.1.val + c2 * u.2.1.val + c3 * u.2.2.val) (c0 * E3 * u.2.2.val - c1 * k1 * u.2.1.val + c2 * k2 * u.1.val - c3 * h)
      (c0 * E2 * u.2.1.val + c1 * k1 * u.2.2.val - c2 * h - c3 * k3 * u.1.val) fun v hv => (H u hu v hv).trans_eq ?_).trans_eq ?_ <;> unfold sumD <;> ring
  refine (hU.of_val (c * N * h + c0 * N * h - c2 * W2 * h - c3 * W1 * h) (c1 * N + c2 * k2 * W1 - c3 * k3 * W2) (c0 * E2 * W2 - c1 * k1 * W1 + c2 * N) (c0 * E3 * W1 + c1 * k1 * W2 + c3 * N)
    fun u hu => (h1 u hu).trans_eq ?_).trans_eq ?_ <;> unfold sumD <;> ring

theorem tubeTest_sound (ht : tubeTest V U h hi lo = true) (hh : 0 < h.val) (hV : Between3 (V.map val3) N W1 W2) (hU : Between3 (U.map val3) a1 a2 a3) :
    InTube N W1 W2 h.val a1 a2 a3 := by
  simp only [tubeTest, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨h0, h1, h2⟩ := ht
  have l0 := Gold.val_pos h0
  have n := hV.of_val (-h.val) 2 0 0 fun v hv => by have := Gold.val_nonneg (h1 v hv).1; simp at this; linarith
  have n1 := hV.of_val hi.val (-1) 0 0 fun v hv => by have := Gold.val_nonneg (h1 v hv).2.1; simp at this; linarith
  have w1 := hV.of_val (-lo.val) 0 1 0 fun v hv => by have := Gold.val_nonneg (h1 v hv).2.2.1; simp at this; linarith
  have w2 := hV.of_val 0 5 (-64) 0 fun v hv => by have := Gold.val_nonneg (h1 v hv).2.2.2.1; simp at this; linarith
  have w3 := hV.of_val 0 0 3 (-8) fun v hv => by have := (val_within (h1 v hv).2.2.2.2).1; simp at this; linarith
  have w4 := hV.of_val 0 0 3 8 fun v hv => by have := (val_within (h1 v hv).2.2.2.2).2; simp at this; linarith
  have hN : 0 < N := by linarith
  have hN' : N ≤ hi.val := by linarith
  have hW : lo.val ≤ W1 := by linarith
  -- the values of the forms
  have e0 : ∀ u v, (D0 h v u).val = v.1.val * h.val + E2 * (v.2.2.val * u.2.1.val) + E3 * (v.2.1.val * u.2.2.val) := fun u v => by
    simp only [D0, E2, E3, Gold.val_add, Gold.val_mul, Gold.val_mk]; push_cast; rfl
  have e1 : ∀ u v, (D1 v u).val = 11 * (v.1.val * u.1.val - k1 * (v.2.1.val * u.2.1.val - v.2.2.val * u.2.2.val)) := fun u v => by
    simp only [D1, Gold.val_add, Gold.val_sub, Gold.val_mul, Gold.val_int, k1]
    have : (⟨24, 38⟩ : Gold).val = 24 + 38 * φ := by simp [Gold.val]
    rw [this]; push_cast; ring
  have e2 : ∀ u v, (D2 h v u).val = v.1.val * u.2.1.val - v.2.2.val * h.val + k2 * (v.2.1.val * u.1.val) := fun u v => by
    simp only [D2, k2, Gold.val_add, Gold.val_sub, Gold.val_mul, Gold.val_mk]; push_cast; rfl
  have e3 : ∀ u v, (D3 h v u).val = 2 * (v.1.val * u.2.2.val - v.2.1.val * h.val - k3 * (v.2.2.val * u.1.val)) := fun u v => by
    simp only [D3, Gold.val_add, Gold.val_sub, Gold.val_mul, Gold.val_int, k3]
    have : (⟨17, -9⟩ : Gold).val = 17 - 9 * φ := by simp [Gold.val]; ring
    rw [this]; push_cast; ring
  have f := sumD_nonneg hV hU
  have d0 := f (-1) 2 0 0 0 h.val fun u hu v hv => by
    have := Gold.val_nonneg (h2 u hu v hv).1
    simp only [Gold.val_sub, Gold.val_mul, Gold.val_int, e0] at this
    push_cast at this; unfold sumD; linarith
  have d1 : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ sumD 0 (16 * lo.val ^ 2) (s * hi.val ^ 2) 0 0 h.val N W1 W2 a1 a2 a3 := fun s hs => f _ _ _ _ _ _ fun u hu v hv => by
    have := val_within (h2 u hu v hv).2.1
    simp only [Gold.val_mul, Gold.val_int, e0, e1] at this
    push_cast at this; unfold sumD
    rcases hs with rfl | rfl <;> linarith [this.1, this.2]
  have d2 : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ sumD 0 (5 * lo.val) 0 (s * (16 * hi.val)) 0 h.val N W1 W2 a1 a2 a3 := fun s hs => f _ _ _ _ _ _ fun u hu v hv => by
    have := val_within (h2 u hu v hv).2.2.1
    simp only [Gold.val_mul, Gold.val_int, e0, e2] at this
    push_cast at this; unfold sumD
    rcases hs with rfl | rfl <;> linarith [this.1, this.2]
  have d3 : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ sumD 0 (5 * lo.val) 0 0 (s * (16 * hi.val)) h.val N W1 W2 a1 a2 a3 := fun s hs => f _ _ _ _ _ _ fun u hu v hv => by
    have := val_within (h2 u hu v hv).2.2.2
    simp only [Gold.val_mul, Gold.val_int, e0, e3] at this
    push_cast at this; unfold sumD
    rcases hs with rfl | rfl <;> linarith [this.1, this.2]
  unfold sumD at d0 d1 d2 d3
  set X := N * h.val + E2 * (W2 * a2) + E3 * (W1 * a3)
  have hX : 0 < X := by nlinarith [mul_pos hN hh]
  have ab : ∀ {y b : ℝ}, 0 ≤ b + 1 * y → 0 ≤ b + (-1) * y → |y| ≤ b := fun h h' => abs_le.mpr ⟨by linarith, by linarith⟩
  have li : ∀ {y : ℝ}, 16 * hi.val * |y| ≤ 5 * lo.val * X → 16 * |y| * N ≤ 5 * W1 * X := fun {y} h => by
    have g1 := mul_le_mul_of_nonneg_left hN' (abs_nonneg y)
    have g2 := mul_le_mul_of_nonneg_right hW hX.le
    linarith
  have hi0 : 0 < hi.val := hN.trans_le hN'
  refine ⟨hN, by linarith, by linarith, ?_, hX, ?_, li ?_, li ?_⟩
  · rcases abs_cases W2 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · have g := ab (y := hi.val ^ 2 * (N * a1 - k1 * (W1 * a2 - W2 * a3))) (b := 16 * lo.val ^ 2 * X) (by linarith [d1 1 (.inl rfl)]) (by linarith [d1 (-1) (.inr rfl)])
    rw [abs_mul, abs_of_pos (by positivity : 0 < hi.val ^ 2)] at g
    have g1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN.le hN' 2) (abs_nonneg (N * a1 - k1 * (W1 * a2 - W2 * a3)))
    have g2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l0.le hW 2) hX.le
    linarith
  · have g := ab (y := 16 * hi.val * (N * a2 - W2 * h.val + k2 * (W1 * a1))) (b := 5 * lo.val * X) (by linarith [d2 1 (.inl rfl)]) (by linarith [d2 (-1) (.inr rfl)])
    rwa [abs_mul, abs_of_pos (by positivity : 0 < 16 * hi.val)] at g
  · have g := ab (y := 16 * hi.val * (N * a3 - W1 * h.val - k3 * (W2 * a1))) (b := 5 * lo.val * X) (by linarith [d3 1 (.inl rfl)]) (by linarith [d3 (-1) (.inr rfl)])
    rwa [abs_mul, abs_of_pos (by positivity : 0 < 16 * hi.val)] at g
end

/-! ### The tiles -/

/-- Coordinate `i`. -/
def crd {α : Type*} (v : α × α × α) (i : Fin 3) : α := match i with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2

/-- For each vector `n`, 220 times `m n` is the sum of the vectors `b` times the products of the rows with `n`. -/
def Rows (m b r : Vec × Vec × Vec) : Prop :=
  ∀ i j : Fin 3, (220 : ℤ) * crd (crd m i) j = dot (crd b.1 i, crd b.2.1 i, crd b.2.2 i) (crd r.1 j) (crd r.2.1 j) (crd r.2.2 j)

instance (m b r : Vec × Vec × Vec) : Decidable (Rows m b r) := by unfold Rows; infer_instance

theorem Rows.eq {g : Move} {b1 b2 b3 : Field.Pt} (h1 : Short b1) (h2 : Short b2) (h3 : Short b3) {r : Vec × Vec × Vec} (h : Rows g.m (ofPt b1, ofPt b2, ofPt b3) r) (x y z : ℝ) :
    ((2 : ℕ) : ℝ)⁻¹ • (dot (val3 r.1) x y z • Pt.val φ b1 + dot (val3 r.2.1) x y z • Pt.val φ b2 + dot (val3 r.2.2) x y z • Pt.val φ b3) = (220 : ℝ) • g.mat *ᵥ ![x, y, z] := by
  rw [← val_ofPt h1, ← val_ofPt h2, ← val_ofPt h3, g.mat_mulVec]
  have h := fun i j => congrArg Gold.val (h i j)
  simp only [Gold.val_mul, Gold.val_int, dot, Gold.val_add] at h
  push_cast at h
  funext i
  have a0 := h i 0
  have a1 := h i 1
  have a2 := h i 2
  fin_cases i <;> simp [crd, Vec.val, dot, val3, dotProduct, Fin.sum_univ_three] at a0 a1 a2 ⊢ <;> linear_combination (-1 / 2 * x) * a0 + (-1 / 2 * y) * a1 + (-1 / 2 * z) * a2

/-- An image of the basis `tie` in the domain of the views. The rows give 220 times the coordinates `N`, `W₁`, `W₂` of a view and `a₁`, `a₂`, `a₃` of a rotation, and `g` moves the
image to `tie`. -/
structure Image where
  g : Move
  view : Vec × Vec × Vec
  rot : Vec × Vec × Vec
  rotation : g.e = 1
  view_eq : Rows g.m (ofPt tie.b1, ofPt tie.b2, ofPt tie.b3) view := by decide +kernel
  rot_eq : Rows g.m (ofPt tie.e1, ofPt tie.e2, ofPt tie.e3) rot := by decide +kernel

/-- The three images in the domain of the views. -/
def image1 : Image where
  g := { m := ((⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩)), e := 1, unit := rfl }
  view := ((⟨50, 70⟩, ⟨16, 18⟩, ⟨2, 16⟩), (⟨0, 0⟩, ⟨2, 16⟩, ⟨-16, -18⟩), (⟨-14, -2⟩, ⟨16, 18⟩, ⟨2, 16⟩))
  rot := ((⟨50, 70⟩, ⟨16, 18⟩, ⟨2, 16⟩), (⟨0, 0⟩, ⟨176, -132⟩, ⟨132, -44⟩), (⟨-110, 55⟩, ⟨55, 0⟩, ⟨-55, 55⟩))
  rotation := rfl

def image2 : Image where
  g := { m := ((⟨0, 1⟩, ⟨1, 0⟩, ⟨1, -1⟩), (⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩), (⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩)), e := 1, unit := rfl }
  view := ((⟨50, 70⟩, ⟨16, 18⟩, ⟨-2, -16⟩), (⟨0, 0⟩, ⟨2, 16⟩, ⟨16, 18⟩), (⟨14, 2⟩, ⟨-16, -18⟩, ⟨2, 16⟩))
  rot := ((⟨50, 70⟩, ⟨16, 18⟩, ⟨-2, -16⟩), (⟨0, 0⟩, ⟨176, -132⟩, ⟨-132, 44⟩), (⟨110, -55⟩, ⟨-55, 0⟩, ⟨-55, 55⟩))
  rotation := rfl

def image3 : Image where
  g := { m := ((⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩), (⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩), (⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩)), e := 1, unit := rfl }
  view := ((⟨36, 68⟩, ⟨32, 36⟩, ⟨0, 0⟩), (⟨2, 16⟩, ⟨-16, -18⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, -32⟩))
  rot := ((⟨36, 68⟩, ⟨32, 36⟩, ⟨0, 0⟩), (⟨176, -132⟩, ⟨132, -44⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨110, -110⟩))
  rotation := rfl

/-- The image with this number. -/
def images : ℕ → Image
  | 0 => image1
  | 1 => image2
  | _ => image3

/-- The coordinates given by three rows. -/
def rows (r : Vec × Vec × Vec) (l : List Vec) : List Vec := l.map fun v => (dot r.1 v.1 v.2.1 v.2.2, dot r.2.1 v.1 v.2.1 v.2.2, dot r.2.2 v.1 v.2.1 v.2.2)

/-- The largest `N` and the smallest `W₁`. -/
def largest : List Vec → Gold
  | [] => (0 : ℤ)
  | [v] => v.1
  | v :: l => let x := largest l; if (v.1 - x).nonneg then v.1 else x
def smallest : List Vec → Gold
  | [] => (0 : ℤ)
  | [v] => v.2.1
  | v :: l => let x := smallest l; if (x - v.2.1).nonneg then v.2.1 else x

/-- The test with the coordinates of the corners. -/
def cornersOk (tube : Bool) (V U : List Vec) : Bool := bif tube then tubeTest V U (3604480 : ℤ) (largest V) (smallest V) else capTest V U (3604480 : ℤ)

theorem cornersOk_sound {b : Bool} {V U : List Vec} {N W1 W2 a1 a2 a3 : ℝ} (h : cornersOk b V U = true) (hV : Between3 (V.map val3) N W1 W2) (hU : Between3 (U.map val3) a1 a2 a3) :
    InCap N W1 W2 ((3604480 : ℤ) : Gold).val a1 a2 a3 ∨ InTube N W1 W2 ((3604480 : ℤ) : Gold).val a1 a2 a3 := by
  have hh : (0 : ℝ) < ((3604480 : ℤ) : Gold).val := by rw [Gold.val_int]; norm_num
  cases b
  · exact .inl (capTest_sound h hh hV hU)
  · exact .inr (tubeTest_sound h hh hV hU)

/-- The test for a tile. -/
def Tile.ok (t : Tile) : Bool :=
  cornersOk t.tube (rows (images t.image).view [((16384 : ℤ), t.p0, t.q0), ((16384 : ℤ), t.p1, t.q0), ((16384 : ℤ), t.p0, t.q1), ((16384 : ℤ), t.p1, t.q1)])
    (rows (images t.image).rot (corners t.x0 t.x1 t.y0 t.y1 t.z0 t.z1))

theorem between_rows {l : List Vec} {x y z : ℝ} (h : Between3 (l.map val3) x y z) (r : Vec × Vec × Vec) :
    Between3 ((rows r l).map val3) (dot (val3 r.1) x y z) (dot (val3 r.2.1) x y z) (dot (val3 r.2.2) x y z) := by
  have := h.map (val3 r.1) (val3 r.2.1) (val3 r.2.2)
  rw [List.map_map] at this
  rw [rows, List.map_map]
  convert this using 2
  funext v
  simp [val3, dot]

/-- **The test is correct.** A pose in the tile is in the cap or in the tube, in the coordinates of `tie`. -/
theorem Tile.sound {t : Tile} (h : t.ok = true) {p q : ℝ} {w : Fin 3 → ℝ} (hin : InRegion t.region p q w) :
    ∃ N W1 W2 h a1 a2 a3 : ℝ, (InCap N W1 W2 h a1 a2 a3 ∨ InTube N W1 W2 h a1 a2 a3) ∧ (tie.NoPassage N W1 W2 h a1 a2 a3 → ¬ Passage vert ![1, p, q] 1 w) := by
  obtain ⟨h1, -, h2⟩ := hin
  simp only [region, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h1 h2
  push_cast at h1 h2
  obtain ⟨p0, p1, q0, q1⟩ := h1
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := h2
  have c := between_corners (x := 16384) (y := 16384 * p) (z := 16384 * q) (x0 := 16384) (x1 := 16384) (y0 := t.p0) (y1 := t.p1) (z0 := t.q0) (z1 := t.q1)
    ⟨le_rfl, le_rfl⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have c' : Between3 (([((16384 : ℤ), t.p0, t.q0), ((16384 : ℤ), t.p1, t.q0), ((16384 : ℤ), t.p0, t.q1), ((16384 : ℤ), t.p1, t.q1)] : List Vec).map val3) 16384 (16384 * p) (16384 * q) := by
    intro A B C D H
    refine c A B C D ?_
    simp only [List.map_cons, List.map_nil, val3, Gold.val_int, corners, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at H ⊢
    push_cast at H
    exact ⟨H.1, H.1, H.2.1, H.2.1, H.2.2.1, H.2.2.1, H.2.2.2, H.2.2.2⟩
  have d := between_corners (x := 16384 * w 0) (y := 16384 * w 1) (z := 16384 * w 2) (x0 := t.x0) (x1 := t.x1) (y0 := t.y0) (y1 := t.y1) (z0 := t.z0) (z1 := t.z1)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have d' : Between3 ((corners (t.x0 : Gold) t.x1 t.y0 t.y1 t.z0 t.z1).map val3) (16384 * w 0) (16384 * w 1) (16384 * w 2) := by
    simpa only [corners, List.map_cons, List.map_nil, val3, Gold.val_int] using d
  have hV := between_rows c' (images t.image).view
  have hU := between_rows d' (images t.image).rot
  refine ⟨_, _, _, _, _, _, _, cornersOk_sound h hV hU, ?_⟩
  intro hn hp
  have hp := passage_scale (c := 3604480) (k := 3604480) (by norm_num) (by norm_num) ((images t.image).g.passage hp)
  have f1 : ![(16384 : ℝ), 16384 * p, 16384 * q] = (16384 : ℝ) • ![1, p, q] := by simp
  have f2 : ![16384 * w 0, 16384 * w 1, 16384 * w 2] = (16384 : ℝ) • w := by funext i; fin_cases i <;> rfl
  have e1 : tie.view _ _ _ = (3604480 : ℝ) • (images t.image).g.mat *ᵥ ![1, p, q] :=
    ((images t.image).view_eq.eq (by decide) (by decide) (by decide) 16384 (16384 * p) (16384 * q)).trans (by rw [f1, Matrix.mulVec_smul, smul_smul]; norm_num)
  have e2 : tie.rot _ _ _ = (3604480 : ℝ) • (images t.image).g.mat *ᵥ w :=
    ((images t.image).rot_eq.eq (by decide) (by decide) (by decide) (16384 * w 0) (16384 * w 1) (16384 * w 2)).trans (by rw [f2, Matrix.mulVec_smul, smul_smul]; norm_num)
  refine hn ?_
  rw [e1, e2, Gold.val_int]
  rw [(images t.image).rotation, Int.cast_one, one_smul, mul_one] at hp
  exact_mod_cast hp

end CompactDeltoidalHexecontahedron

end
