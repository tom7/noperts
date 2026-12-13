module

public import Minimality.Type29CapSplitSamples
public import Minimality.GenericAffineFeas

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace Minimality.H29

open GenericAffineFeas

/-- Orient every normal that has a strict sign at the source view.
Rows that vanish at the source impose no constraint. -/
noncomputable def capOrientedRows (S : Finset ℝ³) (w : ℝ³) : Finset ℝ³ := by
  classical
  exact (S.filter fun n => 0 < ⟪n,w⟫) ∪
    (S.filter fun n => ⟪n,w⟫ < 0).image Neg.neg

theorem capKeepsSign_of_orientedRows {S : Finset ℝ³} {w z : ℝ³}
    (h : ∀ n ∈ capOrientedRows S w, 0 < ⟪n,z⟫) :
    ∀ n ∈ S, CapKeepsSign ⟪n,z⟫ ⟪n,w⟫ := by
  classical
  intro n hn
  constructor
  · intro hp
    exact h n (by simp only [capOrientedRows, mem_union, mem_filter]; exact Or.inl ⟨hn,hp⟩)
  · intro hp
    have hh := h (-n) (by
      simp only [capOrientedRows, mem_union, mem_image, mem_filter]
      exact Or.inr ⟨n, ⟨hn,hp⟩, rfl⟩)
    simpa only [inner_neg_left, neg_pos] using hh

/-- Fourier–Motzkin comparisons for the positive cone chart.
The two extra rows impose positive chart coordinates. -/
noncomputable def CapConeRows (S : Finset ℝ³) (u v q : ℝ³) : Prop :=
  StrictAffinePlane (Sum.elim (fun b => if b then 1 else 0) (fun n : ↥S => ⟪(n : ℝ³),v⟫))
    (Sum.elim (fun b => if b then 0 else 1) (fun n : ↥S => ⟪(n : ℝ³),q⟫))
    (Sum.elim (fun _ : Bool => 0) (fun n : ↥S => ⟪(n : ℝ³),u⟫))

theorem capConeRows_iff (S : Finset ℝ³) (u v q : ℝ³) :
    CapConeRows S u v q ↔
      ∃ e : ℝ, 0 < e ∧ ∃ d : ℝ, 0 < d ∧ ∀ n ∈ S, 0 < ⟪n,u + e • v + d • q⟫ := by
  classical
  unfold CapConeRows
  rw [strictAffinePlane_iff]
  constructor
  · rintro ⟨e,d,h⟩
    refine ⟨e, ?_, d, ?_, fun n hn => ?_⟩
    · simpa using h (.inl true)
    · simpa using h (.inl false)
    · simpa only [Sum.elim_inr, inner_add_right, real_inner_smul_right] using h (.inr ⟨n,hn⟩)
  · rintro ⟨e,he,d,hd,h⟩
    refine ⟨e,d,?_⟩
    rintro (b | n)
    · cases b
      · simpa using hd
      · simpa using he
    · simpa only [Sum.elim_inr, inner_add_right, real_inner_smul_right] using h n n.2

/-- Realize a split template in the interior of the foot cone by
solving its signed rows in the two-coordinate chart. -/
theorem capSandwichClosedFree29_of_splitCone {x : Fin 7 → ℝ³} {f w : ℝ³}
    (hf : Cap29Foot x f) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (lab : ZMod k → Fin 6) (hinj : Function.Injective lab) (a c : ZMod k) (σ : ℝ)
    (hsplit : CapStrictSplit (capBase29 x) w (k := k) lab a c σ)
    (hcone : CapConeRows (capOrientedRows (capSplitNormals (capBase29 x)) w)
      (x 3-f) (x 4-f) (x 5-f)) : CapSandwichClosedFree29 x := by
  obtain ⟨e,he,d,hd,hr⟩ := (capConeRows_iff _ _ _ _).mp hcone
  let z := x 3-f+e • (x 4-f)+d • (x 5-f)
  have hh : CapStrictSplit (capBase29 x) z (k := k) lab a c σ :=
    hsplit.transport_strict (capKeepsSign_of_orientedRows hr)
  unfold CapStrictSplit at hh
  obtain ⟨hrim, hhidden, hrows, hedge, hgap⟩ := hh
  have hg := (Split.levelGap_ne_zero_iff (fun i => capBase29 x (lab i)) z a c hedge).2 hgap
  have hfree := Split.freeAt_of_splitRows hk (capBase29 x) z lab hinj hrim hhidden a c σ hrows hedge hg
  rw [image_capBase29] at hfree
  refine ⟨f,hf,![1,e,d],?_,?_⟩
  · intro i
    fin_cases i <;> simp [he.le, hd.le]
  · simpa [cap29Ray, z] using hfree

/-- Every strict split template of a residual hull has infeasible
signed rows in the interior cone chart. -/
theorem CapSandwichHole29.no_splitCone {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f w : ℝ³} (hf : Cap29Foot x f)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6)
    (hinj : Function.Injective lab) (a c : ZMod k) (σ : ℝ)
    (hsplit : CapStrictSplit (capBase29 x) w (k := k) lab a c σ) :
    ¬ CapConeRows (capOrientedRows (capSplitNormals (capBase29 x)) w)
      (x 3-f) (x 4-f) (x 5-f) :=
  fun hc => h.2 (capSandwichClosedFree29_of_splitCone hf hk lab hinj a c σ hsplit hc)

end Minimality.H29
