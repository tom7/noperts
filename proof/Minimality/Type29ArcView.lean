module

public import Minimality.Type29Hole
public import Minimality.HeadAltitude
public import Minimality.RimCellClosed

/-!
# A view on an edge-on facet arc, from conditions at its two ends

`arc_lexAny`: facet `e` is edge-on at `p` and `q`, the other facing signs agree at both ends, and along the
5-rim `c` the depths satisfy `z0 ≤ z1 ≤ z3` at both ends.  If `z2` is not above `z3` at both ends and not below `z1`
at both ends, some view between `p` and `q` has `z0 < z1 < z2 < z3`, and `LexAny` holds there.  The hypotheses are
linear in the metric.  `arc015_lexAny` is the type-29 case: facet 015 edge-on, rim 4-1-5-3-2, vertex 5 sliding.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Filter Topology
open Minimality Minimality.H21 Minimality.LexCell Minimality.Gen Minimality.H29

namespace Minimality.ArcView

/-! ### Real-variable core -/

/-- Mixed case: `f` crosses upward and `g` crosses upward, opposite sides. -/
theorem arc_mixed (f0 f1 g0 g1 : ℝ) (hf0 : f0 < 0) (hf1 : 0 ≤ f1) (hg0 : g0 ≤ 0) (hg1 : 0 < g1)
    (h0 : f0 ≤ g0) (h1 : f1 ≤ g1) (hs : f0 < g0 ∨ f1 < g1) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ (1 - τ) * f0 + τ * f1 < 0 ∧ 0 < (1 - τ) * g0 + τ * g1 := by
  have hd : 0 < (f1 + g1) - (f0 + g0) := by linarith
  have hh0 : f0 + g0 < 0 := by linarith
  have hh1 : 0 < f1 + g1 := by linarith
  refine ⟨-(f0 + g0) / ((f1 + g1) - (f0 + g0)), div_pos (by linarith) hd, ?_, ?_⟩
  · rw [div_lt_one hd]; linarith
  · set τ := -(f0 + g0) / ((f1 + g1) - (f0 + g0)) with hτ
    have e : τ * ((f1 + g1) - (f0 + g0)) = -(f0 + g0) := by rw [hτ]; field_simp
    have t0 : 0 < τ := div_pos (by linarith) hd
    have t1 : τ < 1 := by rw [hτ, div_lt_one hd]; linarith
    have hgf : 0 < (1 - τ) * (g0 - f0) + τ * (g1 - f1) := by
      rcases hs with h | h
      · have := mul_pos (sub_pos.2 t1) (sub_pos.2 h)
        nlinarith [mul_nonneg t0.le (sub_nonneg.2 h1)]
      · have := mul_pos t0 (sub_pos.2 h)
        nlinarith [mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 h0)]
    constructor <;> nlinarith

/-- Core: the arc contains a point with `f < 0 < g`. -/
theorem arc_core (f0 f1 g0 g1 : ℝ) (h0 : f0 ≤ g0) (h1 : f1 ≤ g1) (hs : f0 < g0 ∨ f1 < g1)
    (hf : f0 < 0 ∨ f1 < 0) (hg : 0 < g0 ∨ 0 < g1) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ (1 - τ) * f0 + τ * f1 < 0 ∧ 0 < (1 - τ) * g0 + τ * g1 := by
  by_cases hA : f0 < 0 ∧ 0 < g0
  · obtain ⟨hf0, hg0⟩ := hA
    have hc : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < 1 ∧ (1 - τ) * f0 + τ * f1 < 0 ∧ 0 < (1 - τ) * g0 + τ * g1 := by
      have c1 : ContinuousAt (fun τ : ℝ => (1 - τ) * f0 + τ * f1) 0 := by fun_prop
      have c2 : ContinuousAt (fun τ : ℝ => (1 - τ) * g0 + τ * g1) 0 := by fun_prop
      have e1 := c1.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0) (by simpa using hf0)
      have e2 := (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0).eventually_lt c2 (by simpa using hg0)
      have e3 : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < 1 := eventually_lt_nhds (by norm_num)
      filter_upwards [e1, e2, e3] with τ a b c
      exact ⟨c, a, b⟩
    obtain ⟨τ, hτ, hτ0⟩ := ((hc.filter_mono nhdsWithin_le_nhds : ∀ᶠ τ in 𝓝[>] (0 : ℝ), _).and
      self_mem_nhdsWithin).exists
    exact ⟨τ, hτ0, hτ.1, hτ.2.1, hτ.2.2⟩
  by_cases hB : f1 < 0 ∧ 0 < g1
  · obtain ⟨hf1, hg1⟩ := hB
    have hc : ∀ᶠ τ in 𝓝 (1 : ℝ), 0 < τ ∧ (1 - τ) * f0 + τ * f1 < 0 ∧ 0 < (1 - τ) * g0 + τ * g1 := by
      have c1 : ContinuousAt (fun τ : ℝ => (1 - τ) * f0 + τ * f1) 1 := by fun_prop
      have c2 : ContinuousAt (fun τ : ℝ => (1 - τ) * g0 + τ * g1) 1 := by fun_prop
      have e1 := c1.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 1) (by simpa using hf1)
      have e2 := (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 1).eventually_lt c2 (by simpa using hg1)
      have e3 : ∀ᶠ τ in 𝓝 (1 : ℝ), 0 < τ := eventually_gt_nhds (by norm_num)
      filter_upwards [e1, e2, e3] with τ a b c
      exact ⟨c, a, b⟩
    obtain ⟨τ, hτ, hτ0⟩ := ((hc.filter_mono nhdsWithin_le_nhds : ∀ᶠ τ in 𝓝[<] (1 : ℝ), _).and
      self_mem_nhdsWithin).exists
    exact ⟨τ, hτ.1, hτ0, hτ.2.1, hτ.2.2⟩
  · rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact absurd ⟨hf, hg⟩ hA
    · -- f0 < 0, g1 > 0, not (f1<0 ∧ 0<g1) so 0 ≤ f1; g0 ≤ 0
      exact arc_mixed f0 f1 g0 g1 hf (not_lt.1 fun h => hB ⟨h, hg⟩) (not_lt.1 fun h => hA ⟨hf, h⟩) hg h0 h1 hs
    · -- f1 < 0, g0 > 0: mirror
      obtain ⟨τ, a, b, c, d⟩ := arc_mixed f1 f0 g1 g0 hf (not_lt.1 fun h => hA ⟨h, hg⟩)
        (not_lt.1 fun h => hB ⟨hf, h⟩) hg h1 h0 (hs.symm)
      exact ⟨1 - τ, by linarith, by linarith, by nlinarith, by nlinarith⟩
    · exact absurd ⟨hf, hg⟩ hB

/-! ### Generic leaf -/

theorem inner_arc (w p q : ℝ³) (τ : ℝ) :
    ⟪w, (1 - τ) • p + τ • q⟫ = (1 - τ) * ⟪w, p⟫ + τ * ⟪w, q⟫ := by
  simp [inner_add_right, inner_smul_right]

theorem pos_mid {a0 a1 τ : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h : 0 < a0 ∨ 0 < a1)
    (t0 : 0 < τ) (t1 : τ < 1) : 0 < (1 - τ) * a0 + τ * a1 := by
  have u : 0 < 1 - τ := by linarith
  rcases h with h | h
  · nlinarith [mul_pos u h, mul_nonneg t0.le h1]
  · nlinarith [mul_pos t0 h, mul_nonneg u.le h0]

/-- **Arc closer (generic).** An `S0xFac` solid, a 5-rim `c` of the form `c0 < c1 < c2 < c3` rising
... -/
theorem arc_lexAny {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (c : ZMod 5 → Fin n) (hc : Function.Injective c) (U Dn : Finset (Fin m))
    (hcyc : S0xCycUD S c U Dn) (e : Fin m) (he : e ∈ U) (hN : F.N e ≠ 0) (p q : ℝ³)
    (hep : ⟪F.N e, p⟫ = 0) (heq : ⟪F.N e, q⟫ = 0)
    (hU : ∀ t ∈ U, t ≠ e → 0 ≤ ⟪F.N t, p⟫ ∧ 0 ≤ ⟪F.N t, q⟫ ∧ (0 < ⟪F.N t, p⟫ ∨ 0 < ⟪F.N t, q⟫))
    (hD : ∀ t ∈ Dn, ⟪F.N t, p⟫ ≤ 0 ∧ ⟪F.N t, q⟫ ≤ 0 ∧ (⟪F.N t, p⟫ < 0 ∨ ⟪F.N t, q⟫ < 0))
    (hAB : ⟪x (c 0), p⟫ ≤ ⟪x (c 1), p⟫ ∧ ⟪x (c 0), q⟫ ≤ ⟪x (c 1), q⟫ ∧
      (⟪x (c 0), p⟫ < ⟪x (c 1), p⟫ ∨ ⟪x (c 0), q⟫ < ⟪x (c 1), q⟫))
    (hBD : ⟪x (c 1), p⟫ ≤ ⟪x (c 3), p⟫ ∧ ⟪x (c 1), q⟫ ≤ ⟪x (c 3), q⟫ ∧
      (⟪x (c 1), p⟫ < ⟪x (c 3), p⟫ ∨ ⟪x (c 1), q⟫ < ⟪x (c 3), q⟫))
    (hCD : ⟪x (c 2), p⟫ < ⟪x (c 3), p⟫ ∨ ⟪x (c 2), q⟫ < ⟪x (c 3), q⟫)
    (hBC : ⟪x (c 1), p⟫ < ⟪x (c 2), p⟫ ∨ ⟪x (c 1), q⟫ < ⟪x (c 2), q⟫) :
    LexAny F := by
  obtain ⟨hAB0, hAB1, hABs⟩ := hAB
  obtain ⟨hBD0, hBD1, hBDs⟩ := hBD
  obtain ⟨τ, t0, t1, hf, hg⟩ := arc_core (⟪x (c 2), p⟫ - ⟪x (c 3), p⟫) (⟪x (c 2), q⟫ - ⟪x (c 3), q⟫)
    (⟪x (c 2), p⟫ - ⟪x (c 1), p⟫) (⟪x (c 2), q⟫ - ⟪x (c 1), q⟫)
    (by linarith) (by linarith) (by rcases hBDs with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
    (by rcases hCD with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
    (by rcases hBC with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
  set b : ℝ³ := (1 - τ) • p + τ • q with hb
  have ib : ∀ w, ⟪w, b⟫ = (1 - τ) * ⟪w, p⟫ + τ * ⟪w, q⟫ := fun w => inner_arc w p q τ
  have u : 0 < 1 - τ := by linarith
  have zAB : ⟪x (c 0), b⟫ < ⟪x (c 1), b⟫ := by
    rw [ib, ib]
    rcases hABs with h | h <;> nlinarith [mul_pos u (sub_pos.2 h), mul_pos t0 (sub_pos.2 h),
      mul_nonneg u.le (sub_nonneg.2 hAB0), mul_nonneg t0.le (sub_nonneg.2 hAB1)]
  have zBC : ⟪x (c 1), b⟫ < ⟪x (c 2), b⟫ := by
    rw [ib, ib]; nlinarith
  have zCD : ⟪x (c 2), b⟫ < ⟪x (c 3), b⟫ := by
    rw [ib, ib]; nlinarith
  have hpos : 0 < ⟪F.N e, F.N e⟫ := real_inner_self_pos.2 hN
  have hx0 : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, F.N e⟫ ⟪F.N t, (0 : ℝ³)⟫ := by
    intro t ht
    by_cases hte : t = e
    · subst hte
      right; refine ⟨?_, Or.inl hpos⟩
      rw [ib, hep, heq]; ring
    · left
      obtain ⟨a0, a1, a2⟩ := hU t ht hte
      rw [ib]; exact pos_mid a0 a1 a2 t0 t1
  have hx1 : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, F.N e⟫) (-⟪F.N t, (0 : ℝ³)⟫) := by
    intro t ht
    left
    obtain ⟨a0, a1, a2⟩ := hD t ht
    rw [ib, neg_pos]
    have := pos_mid (a0 := -⟪F.N t, p⟫) (a1 := -⟪F.N t, q⟫) (τ := τ) (by linarith) (by linarith)
      (by rcases a2 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith)) t0 t1
    linarith
  refine ⟨5, inferInstance, c, U, Dn, b, F.N e, 0, by norm_num, hc, hcyc, hx0, hx1, ?_⟩
  have L : ∀ (a a' : ℝ) (r r' s s' : ℝ), a < a' → LexLt3 (a, r, s) (a', r', s') :=
    fun a a' r r' s s' h => Or.inl (by simpa using h)
  exact HeadAltitude.robUniLex5 _ (L _ _ _ _ _ _ zBC) (L _ _ _ _ _ _ zCD) (L _ _ _ _ _ _ (zAB.trans zBC))
    (Or.inl (L _ _ _ _ _ _ zAB))

/-- A facet normal is nonzero when some vertex is on the facet and another off it. -/
theorem facetN_ne_zero_av {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (e : Fin m) (i j : Fin n) (hi : i ∈ S e) (hj : j ∉ S e) : F.N e ≠ 0 := by
  intro h
  have := F.inner_sub e i j
  rw [h, F.zero e i hi] at this
  have hn := F.neg e j hj
  simp at this
  linarith

/-! ### Type 29 instance: facet 015 edge-on -/

def c29 : ZMod 5 → Fin 7 := ![4, 1, 5, 3, 2]

theorem c29_inj : Function.Injective c29 := by decide

theorem c29_cyc : S0xCycUD s0x_S29 c29 ({1, 2, 3, 4} : Finset (Fin 9)) ({5, 6, 8} : Finset (Fin 9)) := by
  decide

/-- **Arc closer, type 29.**  `F.N` outward normal (`⟪N t, ·⟫ ≥ 0` on the up facets `U = {015, 023, 035, 124}`,
`≤ 0` on `Dn = {1456, 234, 356}`); facets `012` and `346` are not needed. -/
theorem arc015_lexAny {x : Fin 7 → ℝ³} (N : NF29 x) (p q : ℝ³)
    (hep : ⟪(s0x_fac29 N.facets).N 1, p⟫ = 0) (heq : ⟪(s0x_fac29 N.facets).N 1, q⟫ = 0)
    (hU : ∀ t ∈ ({2, 3, 4} : Finset (Fin 9)),
      0 ≤ ⟪(s0x_fac29 N.facets).N t, p⟫ ∧ 0 ≤ ⟪(s0x_fac29 N.facets).N t, q⟫ ∧
        (0 < ⟪(s0x_fac29 N.facets).N t, p⟫ ∨ 0 < ⟪(s0x_fac29 N.facets).N t, q⟫))
    (hD : ∀ t ∈ ({5, 6, 8} : Finset (Fin 9)),
      ⟪(s0x_fac29 N.facets).N t, p⟫ ≤ 0 ∧ ⟪(s0x_fac29 N.facets).N t, q⟫ ≤ 0 ∧
        (⟪(s0x_fac29 N.facets).N t, p⟫ < 0 ∨ ⟪(s0x_fac29 N.facets).N t, q⟫ < 0))
    (h41 : ⟪x 4, p⟫ ≤ ⟪x 1, p⟫ ∧ ⟪x 4, q⟫ ≤ ⟪x 1, q⟫ ∧ (⟪x 4, p⟫ < ⟪x 1, p⟫ ∨ ⟪x 4, q⟫ < ⟪x 1, q⟫))
    (h13 : ⟪x 1, p⟫ ≤ ⟪x 3, p⟫ ∧ ⟪x 1, q⟫ ≤ ⟪x 3, q⟫ ∧ (⟪x 1, p⟫ < ⟪x 3, p⟫ ∨ ⟪x 1, q⟫ < ⟪x 3, q⟫))
    (h35 : ¬ (⟪x 3, p⟫ ≤ ⟪x 5, p⟫ ∧ ⟪x 3, q⟫ ≤ ⟪x 5, q⟫))
    (h51 : ¬ (⟪x 5, p⟫ ≤ ⟪x 1, p⟫ ∧ ⟪x 5, q⟫ ≤ ⟪x 1, q⟫)) :
    LexAny29 (s0x_fac29 N.facets) := by
  refine arc_lexAny (s0x_fac29 N.facets) c29 c29_inj _ _ c29_cyc 1 (by decide)
    (facetN_ne_zero_av _ 1 0 2 (by decide) (by decide)) p q hep heq ?_ ?_ h41 h13 ?_ ?_
  · intro t ht hte
    have : t = 2 ∨ t = 3 ∨ t = 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega
    exact hU t (by rcases this with rfl | rfl | rfl <;> decide)
  · exact hD
  · rw [not_and_or] at h35; simp only [not_le] at h35; exact h35
  · rw [not_and_or] at h51; simp only [not_le] at h51; exact h51

theorem arc015_false {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (Finset.univ.image x)) (p q : ℝ³)
    (hep : ⟪(s0x_fac29 N.facets).N 1, p⟫ = 0) (heq : ⟪(s0x_fac29 N.facets).N 1, q⟫ = 0)
    (hU : ∀ t ∈ ({2, 3, 4} : Finset (Fin 9)),
      0 ≤ ⟪(s0x_fac29 N.facets).N t, p⟫ ∧ 0 ≤ ⟪(s0x_fac29 N.facets).N t, q⟫ ∧
        (0 < ⟪(s0x_fac29 N.facets).N t, p⟫ ∨ 0 < ⟪(s0x_fac29 N.facets).N t, q⟫))
    (hD : ∀ t ∈ ({5, 6, 8} : Finset (Fin 9)),
      ⟪(s0x_fac29 N.facets).N t, p⟫ ≤ 0 ∧ ⟪(s0x_fac29 N.facets).N t, q⟫ ≤ 0 ∧
        (⟪(s0x_fac29 N.facets).N t, p⟫ < 0 ∨ ⟪(s0x_fac29 N.facets).N t, q⟫ < 0))
    (h41 : ⟪x 4, p⟫ ≤ ⟪x 1, p⟫ ∧ ⟪x 4, q⟫ ≤ ⟪x 1, q⟫ ∧ (⟪x 4, p⟫ < ⟪x 1, p⟫ ∨ ⟪x 4, q⟫ < ⟪x 1, q⟫))
    (h13 : ⟪x 1, p⟫ ≤ ⟪x 3, p⟫ ∧ ⟪x 1, q⟫ ≤ ⟪x 3, q⟫ ∧ (⟪x 1, p⟫ < ⟪x 3, p⟫ ∨ ⟪x 1, q⟫ < ⟪x 3, q⟫))
    (h35 : ¬ (⟪x 3, p⟫ ≤ ⟪x 5, p⟫ ∧ ⟪x 3, q⟫ ≤ ⟪x 5, q⟫))
    (h51 : ¬ (⟪x 5, p⟫ ≤ ⟪x 1, p⟫ ∧ ⟪x 5, q⟫ ≤ ⟪x 1, q⟫)) : False :=
  hN.2 (lexAny_isRupert _ N.inj (arc015_lexAny N p q hep heq hU hD h41 h13 h35 h51))

end Minimality.ArcView
