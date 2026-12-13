module

public import Minimality.Type29CapSplitCone
public import Mathlib.Analysis.Convex.Radon

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace Minimality.H29

private theorem capConeHalfPlane_convex (u v q n : ℝ³) :
    Convex ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
      0 < ⟪n,u + p.1 • v + p.2 • q⟫} := by
  intro p hp r hr a b ha hb hab
  change 0 < a*p.1 + b*r.1 ∧ 0 < a*p.2 + b*r.2 ∧
    0 < ⟪n,u + (a*p.1+b*r.1) • v + (a*p.2+b*r.2) • q⟫
  obtain ⟨hp1,hp2,hp⟩ := hp
  obtain ⟨hr1,hr2,hr⟩ := hr
  have hpos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : 0 < a*c+b*d := by
    rcases ha.eq_or_lt with h | h
    · have hb' : b = 1 := by linarith only [hab, h]
      simpa [← h, hb'] using hd
    · exact add_pos_of_pos_of_nonneg (mul_pos h hc) (mul_nonneg hb hd.le)
  refine ⟨hpos hp1 hr1, hpos hp2 hr2, ?_⟩
  simp only [inner_add_right, real_inner_smul_right] at hp hr ⊢
  have h := hpos hp hr
  have hconst : a*⟪n,u⟫ + b*⟪n,u⟫ = ⟪n,u⟫ := by rw [← add_mul, hab, one_mul]
  linarith only [h,hconst, show
    a * (⟪n,u⟫ + p.1*⟪n,v⟫ + p.2*⟪n,q⟫) +
      b * (⟪n,u⟫ + r.1*⟪n,v⟫ + r.2*⟪n,q⟫) =
    a*⟪n,u⟫ + b*⟪n,u⟫ + (a*p.1+b*r.1)*⟪n,v⟫ + (a*p.2+b*r.2)*⟪n,q⟫ by ring]

/-- A finite set of signed rows is feasible in the positive cap chart
exactly when every subfamily of at most three rows is feasible there. -/
theorem capConeRows_iff_triples (S : Finset ℝ³) (u v q : ℝ³) :
    CapConeRows S u v q ↔
      ∀ T ⊆ S, T.card ≤ 3 → CapConeRows T u v q := by
  constructor
  · intro h T hTS _
    obtain ⟨e,he,d,hd,hrows⟩ := (capConeRows_iff S u v q).mp h
    exact (capConeRows_iff T u v q).mpr ⟨e,he,d,hd,fun n hn => hrows n (hTS hn)⟩
  · intro h
    by_cases hS : S.Nonempty
    · let F (n : ℝ³) : Set (ℝ × ℝ) :=
        {p | 0 < p.1 ∧ 0 < p.2 ∧ 0 < ⟪n,u + p.1 • v + p.2 • q⟫}
      have hd : Module.finrank ℝ (ℝ × ℝ) + 1 = 3 := by
        simp [Module.finrank_prod]
      obtain ⟨p,hp⟩ := Convex.helly_theorem' (𝕜 := ℝ) (F := F) (s := S)
        (fun n _ => capConeHalfPlane_convex u v q n) (by
          intro T hTS hc
          rw [hd] at hc
          obtain ⟨e,he,d,hd,hrows⟩ := (capConeRows_iff T u v q).mp (h T hTS hc)
          exact ⟨(e,d), Set.mem_iInter₂.mpr (fun n hn => ⟨he,hd,hrows n hn⟩)⟩)
      obtain ⟨n,hn⟩ := hS
      have hp' := Set.mem_iInter₂.mp hp
      exact (capConeRows_iff S u v q).mpr
        ⟨p.1,(hp' n hn).1,p.2,(hp' n hn).2.1,fun m hm => (hp' m hm).2.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact (capConeRows_iff ∅ u v q).mpr ⟨1,zero_lt_one,1,zero_lt_one,by simp⟩

theorem capConeRows_small_obstruction {S : Finset ℝ³} {u v q : ℝ³}
    (h : ¬ CapConeRows S u v q) :
    ∃ T ⊆ S, T.card ≤ 3 ∧ ¬ CapConeRows T u v q := by
  rw [capConeRows_iff_triples] at h
  push Not at h
  exact h

/-- A single strict row blocks the entire cone exactly when it is
nonpositive on each generating ray. -/
theorem capConeRows_singleton_iff (n u v q : ℝ³) :
    CapConeRows {n} u v q ↔ 0 < ⟪n,u⟫ ∨ 0 < ⟪n,v⟫ ∨ 0 < ⟪n,q⟫ := by
  classical
  have grow {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ c : ℝ, 0 < c ∧ 0 < c*a+b := by
    obtain ⟨c,hc⟩ := exists_gt (max 0 (-b/a))
    have hh := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hc)
    exact ⟨c,(le_max_left _ _).trans_lt hc,by linarith only [hh]⟩
  rw [capConeRows_iff]
  constructor
  · rintro ⟨e,he,d,hd,hrows⟩
    by_contra! h
    have hrow := hrows n (mem_singleton_self n)
    simp only [inner_add_right, real_inner_smul_right] at hrow
    linarith only [hrow,h.1,mul_nonpos_of_nonneg_of_nonpos he.le h.2.1,
      mul_nonpos_of_nonneg_of_nonpos hd.le h.2.2]
  · intro h
    rcases h with hu | hv | hq
    · obtain ⟨c,hc,hh⟩ := grow hu (⟪n,v⟫+⟪n,q⟫)
      refine ⟨1/c,one_div_pos.mpr hc,1/c,one_div_pos.mpr hc,?_⟩
      intro m hm
      obtain rfl := mem_singleton.mp hm
      simp only [inner_add_right, real_inner_smul_right]
      apply (mul_pos_iff_of_pos_left hc).mp
      field_simp
      linarith only [hh]
    · obtain ⟨c,hc,hh⟩ := grow hv (⟪n,u⟫+⟪n,q⟫)
      refine ⟨c,hc,1,zero_lt_one,?_⟩
      intro m hm
      obtain rfl := mem_singleton.mp hm
      simp only [inner_add_right, real_inner_smul_right, one_mul]
      linarith only [hh]
    · obtain ⟨c,hc,hh⟩ := grow hq (⟪n,u⟫+⟪n,v⟫)
      refine ⟨1,zero_lt_one,c,hc,?_⟩
      intro m hm
      obtain rfl := mem_singleton.mp hm
      simp only [inner_add_right, real_inner_smul_right, one_mul]
      linarith only [hh]

/-- Every strict split template of a residual hull has a local
obstruction consisting of at most three signed normals. -/
theorem CapSandwichHole29.splitCone_small_obstruction {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f w : ℝ³} (hf : Cap29Foot x f)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6)
    (hinj : Function.Injective lab) (a c : ZMod k) (σ : ℝ)
    (hsplit : CapStrictSplit (capBase29 x) w (k := k) lab a c σ) :
    ∃ T ⊆ capOrientedRows (capSplitNormals (capBase29 x)) w,
      T.card ≤ 3 ∧ ¬ CapConeRows T (x 3-f) (x 4-f) (x 5-f) :=
  capConeRows_small_obstruction (h.no_splitCone hf hk lab hinj a c σ hsplit)

end Minimality.H29
