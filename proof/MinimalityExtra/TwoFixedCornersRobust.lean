module

public import Minimality.RobustUnimodal
public import MinimalityExtra.TwoFixedCorners

@[expose] public section

/-!
# Robust unimodality for mirror quadrilaterals `(0, 0, h, k)` (Task 20)

Connects `MinimalityExtra.TwoFixedCorners` to `Minimality.IsRobustUnimodal`:
for any `0 < h`, `0 < k`, `h ≠ k`, the cyclic depth sequence `(0, 0, h, k)`
on `ZMod 4` is robustly unimodal (no two weak peaks, no three equal entries,
no level edge strictly inside a monotone run).
-/

namespace MinimalityExtra.TwoFixedCornersRobust

open Minimality

/-- The cyclic depth sequence `(0, 0, h, k)` on `ZMod 4`. -/
def quadDepth (h k : ℝ) (i : ZMod 4) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 0 else if i.val = 2 then h else k

private theorem qd0 (h k : ℝ) : quadDepth h k 0 = 0 := by
  simp [quadDepth, show (0 : ZMod 4).val = 0 by decide]
private theorem qd1 (h k : ℝ) : quadDepth h k 1 = 0 := by
  simp [quadDepth, show (1 : ZMod 4).val = 1 by decide]
private theorem qd2 (h k : ℝ) : quadDepth h k 2 = h := by
  simp [quadDepth, show (2 : ZMod 4).val = 2 by decide]
private theorem qd3 (h k : ℝ) : quadDepth h k 3 = k := by
  simp [quadDepth, show (3 : ZMod 4).val = 3 by decide]

/-- For any distinct positive depths `h, k > 0` (`h ≠ k`), the mirror-quadrilateral
depth sequence `(0, 0, h, k)` is robustly unimodal. -/
theorem isRobustUnimodal_quadDepth {h k : ℝ} (hh : 0 < h) (hk : 0 < k) (hne : h ≠ k) :
    IsRobustUnimodal (quadDepth h k) := by
  have hv : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · -- (R1) noPeaks
    intro B a b c d hab hbc hcd hdk
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    have hc : c = 2 := by omega
    have hd : d = 3 := by omega
    subst ha hb hc hd
    rcases hv B with rfl | rfl | rfl | rfl <;>
      rintro ⟨h1, h2, h3, h4⟩ <;>
      simp [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
        show (1 : ZMod 4) + 3 = 0 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
        show (2 : ZMod 4) + 2 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
        show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
        qd0, qd1, qd2, qd3] at h1 h2 h3 h4
  · -- (R2) noTriple
    intro i j l hij hjl hil h1 h2
    rcases hv i with rfl | rfl | rfl | rfl <;>
    rcases hv j with rfl | rfl | rfl | rfl <;>
    rcases hv l with rfl | rfl | rfl | rfl <;>
      first
      | exact hij rfl
      | exact hjl rfl
      | exact hil rfl
      | (simp only [qd0, qd1, qd2, qd3] at h1 h2; linarith)
  · -- (R3) noLevelRun
    intro B a b c d hab hbc hcd hdk heq
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    have hc : c = 2 := by omega
    have hd : d = 3 := by omega
    subst ha hb hc hd
    rcases hv B with rfl | rfl | rfl | rfl
    · simp [qd1, qd2] at heq; linarith
    · simp [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
        qd2, qd3] at heq
      exact (hne heq).elim
    · simp [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
        qd0, qd3] at heq
      linarith
    · simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
        show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
        show (3 : ZMod 4) + 3 = 2 by decide, qd0, qd1, qd2, qd3]
      exact ⟨fun ⟨h1, _⟩ => by linarith, fun ⟨_, h2⟩ => by linarith⟩

end MinimalityExtra.TwoFixedCornersRobust
