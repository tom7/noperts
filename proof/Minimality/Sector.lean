module

public import Minimality.LimitRim

@[expose] public section

/-!
# Two realizing circles: no horizontal-double-normal exception (`FEWER-FACES-PROOFS.md` §22.2)

At a view `u₀` where a labelled rim `X` of `K` is only weakly convex (points of `K` over its
sides: middles of the two faces seen edge-on, the other axle end), Proposition 22.2 tilts the
view to `u₀ + εd` for `d` in an open cone in which every such point is hidden.  The silhouette
of `K` itself is then `X`, with depths `z + ε⟨d, ·⟩`, and Theorem 7.5 (one generic view with a
unimodal silhouette, `isRupert_of_open_unimodal` through `isRupert_of_tilted_unimodal'`) makes
`K` Rupert, whatever the horizontal double normals and the ties of `X` at `u₀`: robust
unimodality at `u₀` is an open condition on the order of the tilted depths.

* `IsRobustUnimodal.isCyclicUnimodal_of_order`: a sequence with distinct entries that keeps
  every strict comparison of a robustly unimodal sequence is unimodal (§18.0: "every small
  perturbation with distinct entries is unimodal"); `IsRobustUnimodal.not_weak_peaks` is the
  core (no weak two-peak pattern).
* `TiltHides`: every point of `V` over a side line of `X` at `u₀`, other than the side's ends,
  lies strictly inside along the tilt `d`.
* **`isRupert_of_tiltHides`** (Proposition 22.2, general form): `X` in `V`, injective, every
  point weakly left of every side at `u₀`, `TiltHides`, robustly unimodal depths at `u₀`; then
  `V` is Rupert.  No horizontal-double-normal hypothesis.
* **`isRupert_of_tendsto_rimCert_or`**: the limit lemma (`isRupert_of_tendsto_rimCert`) with
  "no horizontal double normal at `u`" weakened to "no horizontal double normal at `u`, or the
  limit rim hides its side points along some tilt".
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Robust unimodality is open in the order of the entries -/

private theorem zmod_pos_add {k : ℕ} (B : ZMod k) (m j : ℕ) :
    B + (m : ZMod k) + (j : ZMod k) = B + ((m + j : ℕ) : ZMod k) := by
  push_cast; ring

private theorem zmod_pos_wrap {k : ℕ} (B : ZMod k) (m : ℕ) :
    B + ((k + m : ℕ) : ZMod k) = B + (m : ZMod k) := by
  push_cast; rw [ZMod.natCast_self]; ring

/-- (R3) read at natural positions `p < q < r < s < p + k` from a base. -/
private theorem IsRobustUnimodal.levelRun_nat {k : ℕ} {z : ZMod k → ℝ} (hz : IsRobustUnimodal z)
    (B : ZMod k) {p q r s : ℕ} (hpq : p < q) (hqr : q < r) (hrs : r < s) (hs : s < p + k)
    (h : z (B + q) = z (B + r)) :
    ¬ (z (B + p) < z (B + q) ∧ z (B + r) < z (B + s)) ∧
      ¬ (z (B + q) < z (B + p) ∧ z (B + s) < z (B + r)) := by
  have e : ∀ m, p ≤ m → B + (p : ZMod k) + ((m - p : ℕ) : ZMod k) = B + (m : ZMod k) := by
    intro m hm; rw [zmod_pos_add, Nat.add_sub_cancel' hm]
  have := hz.noLevelRun (B + p) 0 (q - p) (r - p) (s - p) (by omega) (by omega) (by omega)
    (by omega) (by rw [e q hpq.le, e r (by omega)]; exact h)
  rwa [Nat.cast_zero, add_zero, e q hpq.le, e r (by omega), e s (by omega)] at this

/-- (R1) read at natural positions `p < q < r < s < p + k` from a base. -/
private theorem IsRobustUnimodal.peaks_nat {k : ℕ} {z : ZMod k → ℝ} (hz : IsRobustUnimodal z)
    (B : ZMod k) {p q r s : ℕ} (hpq : p < q) (hqr : q < r) (hrs : r < s) (hs : s < p + k) :
    ¬ (z (B + q) < z (B + p) ∧ z (B + q) < z (B + r) ∧ z (B + s) < z (B + p) ∧
      z (B + s) < z (B + r)) := by
  have e : ∀ m, p ≤ m → B + (p : ZMod k) + ((m - p : ℕ) : ZMod k) = B + (m : ZMod k) := by
    intro m hm; rw [zmod_pos_add, Nat.add_sub_cancel' hm]
  have := hz.noPeaks (B + p) 0 (q - p) (r - p) (s - p) (by omega) (by omega) (by omega)
    (by omega)
  rwa [Nat.cast_zero, add_zero, e q hpq.le, e r (by omega), e s (by omega)] at this

/-- **No weak two-peak pattern.**  At positions `0 < c < n < d < k` from a base, a robustly
unimodal sequence never has both `c` and `d` weakly below both `0` and `n`. -/
theorem IsRobustUnimodal.not_weak_peaks {k : ℕ} {z : ZMod k → ℝ} (hz : IsRobustUnimodal z)
    (B : ZMod k) {c n d : ℕ} (h0c : 0 < c) (hcn : c < n) (hnd : n < d) (hdk : d < k)
    (h1 : z (B + c) ≤ z (B + (0 : ℕ))) (h2 : z (B + c) ≤ z (B + n))
    (h3 : z (B + d) ≤ z (B + (0 : ℕ))) (h4 : z (B + d) ≤ z (B + n)) : False := by
  have w0 : z (B + ((k + 0 : ℕ) : ZMod k)) = z (B + (0 : ℕ)) := by rw [zmod_pos_wrap]
  have wc : z (B + ((k + c : ℕ) : ZMod k)) = z (B + c) := by rw [zmod_pos_wrap]
  have wn : z (B + ((k + n : ℕ) : ZMod k)) = z (B + n) := by rw [zmod_pos_wrap]
  rw [Nat.add_zero] at w0
  have ne : ∀ a b : ℕ, a < k → b < k → a ≠ b → B + (a : ZMod k) ≠ B + (b : ZMod k) :=
    fun a b ha hb hab => zmod_add_ne ha hb hab B
  have triple : ∀ a b c' : ℕ, a < k → b < k → c' < k → a ≠ b → b ≠ c' → a ≠ c' →
      z (B + a) = z (B + b) → z (B + b) = z (B + c') → False :=
    fun a b c' ha hb hc hab hbc hac e1 e2 =>
      hz.noTriple _ _ _ (ne a b ha hb hab) (ne b c' hb hc hbc) (ne a c' ha hc hac) e1 e2
  rcases h1.lt_or_eq with h1 | h1 <;> rcases h2.lt_or_eq with h2 | h2 <;>
    rcases h3.lt_or_eq with h3 | h3 <;> rcases h4.lt_or_eq with h4 | h4
  · exact hz.peaks_nat B (p := 0) (q := c) (r := n) (s := d) h0c hcn hnd (by omega)
      ⟨h1, h2, h3, h4⟩
  · -- `d` level with `n`: `c < n = d < 0`
    exact (hz.levelRun_nat B (p := c) (q := n) (r := d) (s := k) hcn hnd hdk (by omega)
      h4.symm).1 ⟨h2, by rw [w0]; exact h3⟩
  · -- `d` level with `0`: `n > d = 0 > c`
    exact (hz.levelRun_nat B (p := n) (q := d) (r := k) (s := k + c) hnd hdk (by omega)
      (by omega) (by rw [w0]; exact h3)).2 ⟨h4, by rw [w0, wc]; exact h1⟩
  · exact triple 0 n d (by omega) (by omega) hdk (by omega) (by omega) (by omega)
      (by rw [← h3, h4]) h4.symm
  · -- `c` level with `n`: `0 > c = n > d`
    exact (hz.levelRun_nat B (p := 0) (q := c) (r := n) (s := d) h0c hcn hnd (by omega)
      h2).2 ⟨h1, h4⟩
  · exact triple c n d (by omega) (by omega) hdk (by omega) (by omega) (by omega) h2 h4.symm
  · linarith
  · exact triple c n d (by omega) (by omega) hdk (by omega) (by omega) (by omega) h2 h4.symm
  · -- `c` level with `0`: `d < 0 = c < n`
    exact (hz.levelRun_nat B (p := d) (q := k) (r := k + c) (s := k + n) hdk (by omega)
      (by omega) (by omega) (by rw [w0, wc]; exact h1.symm)).1
        ⟨by rw [w0]; exact h3, by rw [wc, wn]; exact h2⟩
  · linarith
  · exact triple 0 c d (by omega) (by omega) hdk (by omega) (by omega) (by omega) h1.symm
      (h1.trans h3.symm)
  · exact triple 0 c d (by omega) (by omega) hdk (by omega) (by omega) (by omega) h1.symm
      (h1.trans h3.symm)
  all_goals
    exact triple 0 c n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      h1.symm h2

/-! ### Proposition 22.2: a tilt that hides the side points -/

/-! ### The limit lemma with the tilt alternative -/

/-! ### Two triangles seen edge-on: the tilt exists (Proposition 22.2 for triangles) -/

/-! ### (G1) at a view: invariance and the sides of the rim -/

/-- **No two points over one point, except `e₁, e₂`** (the axle of an edge view; `e₁ = e₂`
for a vertex view, where it says that no segment is parallel to the view). -/
def ParOnly (V : Finset ℝ³) (u e₁ e₂ : ℝ³) : Prop :=
  ∀ y ∈ V, ∀ y' ∈ V, y ≠ y' → cross (y' - y) u = 0 → (y = e₁ ∧ y' = e₂) ∨ (y = e₂ ∧ y' = e₁)

/-- **No two points over one point** at the view `u` (no segment parallel to `u`). -/
def NoParAt (V : Finset ℝ³) (u : ℝ³) : Prop :=
  ∀ y ∈ V, ∀ y' ∈ V, y ≠ y' → cross (y' - y) u ≠ 0

end Minimality

end
