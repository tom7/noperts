module

public import Compact.PolyRep

@[expose] public section

/-!
# Points of a box

`yOf` is the coordinate `y ≥ 0` of `PolyEval.lean` for a point of the box. There is none for a point at an upper end, so an inequality is first proved for the other points (`In'`), and
then for all of them, since it is continuous on segments (`closed_of_half`).
-/

namespace Compact.Local

/-- The point is in the box. -/
def In (den : V5 ℕ) (lo hi : V5 ℤ) (x : V5 ℝ) : Prop := ∀ i : Fin 5, (lo.at i : ℝ) ≤ den.at i * x.at i ∧ (den.at i : ℝ) * x.at i ≤ hi.at i

/-- The point is in the box, and not at an upper end. -/
def In' (den : V5 ℕ) (lo hi : V5 ℤ) (x : V5 ℝ) : Prop :=
  ∀ i : Fin 5, (lo.at i : ℝ) ≤ den.at i * x.at i ∧ ((den.at i : ℝ) * x.at i = lo.at i ∨ (den.at i : ℝ) * x.at i < hi.at i)

/-- `|v| ≤ B`. -/
def InB (B : V5 ℕ) (v : V5 ℤ) : Prop := ∀ i : Fin 5, (v.at i).natAbs ≤ B.at i

theorem InB.of_inB {B : V5 ℕ} {v : V5 ℤ} (h : inB B v = true) : InB B v := by
  unfold inB at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  intro i; fin_cases i <;> assumption

/-- The coordinate `y`. -/
noncomputable def yOf (d : ℕ) (l h : ℤ) (x : ℝ) : ℝ := if (d : ℝ) * x = l then 0 else (d * x - l) / (h - d * x)

theorem yOf_spec {d : ℕ} {l h : ℤ} {x : ℝ} (h1 : (l : ℝ) ≤ d * x) (h2 : (d : ℝ) * x = l ∨ (d : ℝ) * x < h) :
    (d : ℝ) * (1 + yOf d l h x) * x = l + h * yOf d l h x ∧ 0 ≤ yOf d l h x := by
  unfold yOf
  split_ifs with h3
  · exact ⟨by linarith, le_rfl⟩
  · have h4 := h2.resolve_left h3
    have h5 : (h : ℝ) - d * x ≠ 0 := by linarith
    refine ⟨?_, div_nonneg (by linarith) (by linarith)⟩
    field_simp
    ring

/-! ### From the half-open box to the box -/

/-- A point of the segment from `x` to `z`. -/
def seg (x z : V5 ℝ) (ε : ℝ) : V5 ℝ :=
  ⟨x.x0 + ε * (z.x0 - x.x0), x.x1 + ε * (z.x1 - x.x1), x.x2 + ε * (z.x2 - x.x2), x.x3 + ε * (z.x3 - x.x3), x.x4 + ε * (z.x4 - x.x4)⟩

/-- Continuous on segments. -/
def Cts (F : V5 ℝ → ℝ) : Prop := ∀ x z, Continuous fun ε => F (seg x z ε)

theorem closed_of_half {F : V5 ℝ → ℝ} (hF : Cts F) {den : V5 ℕ} (hden : ∀ i : Fin 5, 0 < den.at i) {lo hi : V5 ℤ} (h : ∀ x, In' den lo hi x → 0 ≤ F x)
    {x : V5 ℝ} (hx : In den lo hi x) : 0 ≤ F x := by
  set z : V5 ℝ := ⟨lo.x0 / den.x0, lo.x1 / den.x1, lo.x2 / den.x2, lo.x3 / den.x3, lo.x4 / den.x4⟩ with hz
  have h0 : seg x z 0 = x := by unfold seg; simp
  have h1 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ F (seg x z ε) := by
    intro ε e0 e1
    refine h _ fun i => ?_
    have hd : (0 : ℝ) < den.at i := by exact_mod_cast hden i
    have e : (den.at i : ℝ) * (seg x z ε).at i = den.at i * x.at i + ε * (lo.at i - den.at i * x.at i) := by
      have : (seg x z ε).at i = x.at i + ε * (lo.at i / den.at i - x.at i) := by fin_cases i <;> rfl
      rw [this]; field_simp
    obtain ⟨a, b⟩ := hx i
    rw [e]
    refine ⟨by nlinarith, ?_⟩
    rcases eq_or_lt_of_le a with h2 | h2
    · left; rw [← h2]; ring
    · right; nlinarith
  have h2 := (hF x z).tendsto 0
  rw [h0] at h2
  refine ge_of_tendsto (h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using h1 ε hε.1 hε.2

theorem cts_mon (e : Deg) : Cts fun x => mon x e := fun x z => by unfold mon seg; fun_prop

theorem cts_evTR (k : ℕ) : ∀ l, Cts fun x => evTR x k l
  | [] => fun _ _ => continuous_const
  | t :: l => fun x z => (continuous_const.mul (cts_mon t.e x z)).add (cts_evTR k l x z)

theorem cts_evSR : ∀ l, Cts fun x => evSR x l
  | [] => fun _ _ => continuous_const
  | t :: l => fun x z => (continuous_const.mul (cts_mon t.e x z)).add (cts_evSR l x z)

end Compact.Local

end
