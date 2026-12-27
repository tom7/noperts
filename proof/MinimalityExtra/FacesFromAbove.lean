module

public import MinimalityExtra
public import MinimalityExtra.ParallelFaces
public import MinimalityExtra.LinearDepth

@[expose] public section

/-!
# Two parallel faces, seen from above

Proofs of `TwoParallelFacesFromAboveIsLocallyRupert` and `TwoBridgesFromAboveIsLocallyRupert`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.FacesFromAbove

/-- For views `u + ε w` close to `u`, vertices over one side are also over one side at `u`. -/
theorem eventually_overOneSide (V : Finset ℝ³) (u w : ℝ³) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ g ∈ V, ∀ f ∈ V, IsOverOneSide V (u + ε • w) g f → IsOverOneSide V u g f := by
  refine (eventually_all_finset V).2 fun g _ => (eventually_all_finset V).2 fun f _ => ?_
  by_cases h : IsOverOneSide V u g f
  · exact Eventually.of_forall fun _ _ => h
  have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ m ∈ Metric.sphere (0 : ℝ³) 1, ¬ (⟪m, u + ε • w⟫ = 0 ∧ ⟪m, g⟫ = ⟪m, f⟫ ∧ ∀ x ∈ V, ⟪m, x⟫ ≤ ⟪m, g⟫) := by
    refine (isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
      (P := fun ε m => ¬ (⟪m, u + ε • w⟫ = 0 ∧ ⟪m, g⟫ = ⟪m, f⟫ ∧ ∀ x ∈ V, ⟪m, x⟫ ≤ ⟪m, g⟫)) fun m hm => ?_
    have hcl : IsClosed {z : ℝ × ℝ³ | ⟪z.2, u + z.1 • w⟫ = 0 ∧ ⟪z.2, g⟫ = ⟪z.2, f⟫ ∧ ∀ x ∈ V, ⟪z.2, x⟫ ≤ ⟪z.2, g⟫} := by
      have c1 : IsClosed {z : ℝ × ℝ³ | ⟪z.2, u + z.1 • w⟫ = 0} := isClosed_eq (by fun_prop) (by fun_prop)
      have c2 : IsClosed {z : ℝ × ℝ³ | ⟪z.2, g⟫ = ⟪z.2, f⟫} := isClosed_eq (by fun_prop) (by fun_prop)
      have c3 : IsClosed {z : ℝ × ℝ³ | ∀ x ∈ V, ⟪z.2, x⟫ ≤ ⟪z.2, g⟫} := by
        have : {z : ℝ × ℝ³ | ∀ x ∈ V, ⟪z.2, x⟫ ≤ ⟪z.2, g⟫} = ⋂ x ∈ V, {z : ℝ × ℝ³ | ⟪z.2, x⟫ ≤ ⟪z.2, g⟫} := by
          ext z; simp
        rw [this]
        exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) (by fun_prop)
      exact c1.inter (c2.inter c3)
    refine hcl.isOpen_compl.mem_nhds fun hbad => h ?_
    obtain ⟨b1, b2, b3⟩ := hbad
    simp only [zero_smul, add_zero] at b1 b2 b3
    exact ⟨m, by rintro rfl; simp at hm, b1, b2, b3⟩
  filter_upwards [ev] with ε hε hside
  obtain ⟨m, hm, h1, h2, h3⟩ := hside
  have hm' : 0 < ‖m‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hm)
  refine absurd ⟨?_, ?_, fun x hx => ?_⟩ (hε (‖m‖⁻¹ • m) (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm)]))
  · rw [real_inner_smul_left, h1, mul_zero]
  · rw [real_inner_smul_left, real_inner_smul_left, h2]
  · rw [real_inner_smul_left, real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (h3 x hx) hm'.le

theorem _root_.MinimalityExtra.twoParallelFacesFromAboveIsLocallyRupert : TwoParallelFacesFromAboveIsLocallyRupert := by
  intro V n l hV hcard hn hplanes hln h
  have hN := real_inner_self_pos.2 hn
  have hnl : ⟪n, l⟫ = 0 := by rw [real_inner_comm]; exact hln
  -- small tilts are good for each bridge
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g ∈ V, ∀ f ∈ V, ⟪l, f - g⟫ < 0 → ε * ⟪l, l⟫ < -⟪l, f - g⟫ := by
    refine (eventually_all_finset V).2 fun g _ => (eventually_all_finset V).2 fun f _ => ?_
    by_cases hneg : ⟪l, f - g⟫ < 0
    · have c : Continuous fun ε : ℝ => ε * ⟪l, l⟫ := by fun_prop
      exact ((c.continuousAt.eventually_lt continuousAt_const (by simpa using hneg)).filter_mono nhdsWithin_le_nhds).mono fun ε h _ => h
    · exact Eventually.of_forall fun ε h => absurd h hneg
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((((eventually_overOneSide V (⟪n, n⟫⁻¹ • n) (-l)).filter_mono nhdsWithin_le_nhds).and ev).and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ))).exists
  have hε : 0 < ε := hε
  have nu : ⟪n, ⟪n, n⟫⁻¹ • n + ε • -l⟫ = 1 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right, hnl, inv_mul_cancel₀ hN.ne']; ring
  refine twoParallelFacesAtAnAngleIsLocallyRupert V n (⟪n, n⟫⁻¹ • n + ε • -l) hV hcard (by rw [nu]; exact one_pos)
    (fun v hv => (hplanes v hv).imp_right Or.inl) fun g hg f hf g0 f1 hside => Or.inr ?_
  obtain ⟨m, hm, k1, k2, k3⟩ := h1 g hg f hf hside
  rw [real_inner_smul_right] at k1
  have hneg := h g hg f hf g0 f1 ⟨m, hm, (mul_eq_zero.1 k1).resolve_left (inv_ne_zero hN.ne'), k2, k3⟩
  have h3 := mul_lt_mul_of_pos_left (h2 g hg f hf hneg) hε
  have nd : ⟪n, f - g⟫ = 1 := by rw [inner_sub_right, g0, f1, sub_zero]
  rw [nu, one_mul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left, inner_neg_right, hnl, hln, nd, inv_mul_cancel₀ hN.ne']
  linarith

/-! ### Two bridges -/

/-- A bridge at the top and one at the bottom lead to opposite sides. Then there is a third bridge between them. -/
theorem exists_third {V : Finset ℝ³} {n m e g₁ f₁ g₂ f₂ : ℝ³} (hplanes : ∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1) (hg₁ : g₁ ∈ V) (hf₁ : f₁ ∈ V) (hg₂ : g₂ ∈ V) (hf₂ : f₂ ∈ V)
    (n1 : ⟪n, g₁⟫ = 0) (n2 : ⟪n, f₁⟫ = 1) (n3 : ⟪n, g₂⟫ = 0) (n4 : ⟪n, f₂⟫ = 1)
    (hm : m ≠ 0) (hmn : ⟪m, n⟫ = 0) (hen : ⟪e, n⟫ = 0) (hem : ⟪e, m⟫ = 0)
    (all : ∀ g ∈ V, ∀ f ∈ V, ⟪n, g⟫ = 0 → ⟪n, f⟫ = 1 → IsOverOneSide V n g f → g = g₁ ∧ f = f₁ ∨ g = g₂ ∧ f = f₂)
    (t1 : ∀ x ∈ V, ⟪m, x⟫ ≤ ⟪m, f₁⟫) (e1 : ⟪m, g₁⟫ = ⟪m, f₁⟫) (t2 : ∀ x ∈ V, ⟪m, g₂⟫ ≤ ⟪m, x⟫) (e2 : ⟪m, f₂⟫ = ⟪m, g₂⟫) (hlt : ⟪m, g₂⟫ < ⟪m, f₁⟫)
    (s1 : ⟪e, g₁⟫ < ⟪e, f₁⟫) (s2 : ⟪e, f₂⟫ < ⟪e, g₂⟫) : False := by
  classical
  have he : e ≠ 0 := by rintro rfl; simp at s1
  set F := V.filter fun v => ⟪n, v⟫ = 1 with hF
  set G := V.filter fun v => ⟪n, v⟫ = 0 with hG
  have neF : F.Nonempty := ⟨f₁, mem_filter.2 ⟨hf₁, n2⟩⟩
  have neG : G.Nonempty := ⟨g₁, mem_filter.2 ⟨hg₁, n1⟩⟩
  set ν : ℝ → ℝ³ := fun s => s • m + (1 - s ^ 2) • e with hν
  have iν : ∀ s x, ⟪ν s, x⟫ = s * ⟪m, x⟫ + (1 - s ^ 2) * ⟪e, x⟫ := fun s x => by simp only [hν, inner_add_left, real_inner_smul_left]
  have cν : ∀ x, Continuous fun s => ⟪ν s, x⟫ := fun x => by simp only [iν]; fun_prop
  set φ : ℝ → ℝ := fun s => F.sup' neF (fun x => ⟪ν s, x⟫) - G.sup' neG (fun x => ⟪ν s, x⟫) with hφ
  have cφ : Continuous φ := (Continuous.finset_sup'_apply neF fun x _ => cν x).sub (Continuous.finset_sup'_apply neG fun x _ => cν x)
  -- close to the bridges
  have near : ∀ {M M' E E' : ℝ}, M' ≤ M → (M' = M → E' < E) → ∀ᶠ δ : ℝ in 𝓝[>] 0, (1 - δ) * M' + (1 - (1 - δ) ^ 2) * E' < (1 - δ) * M + (1 - (1 - δ) ^ 2) * E := by
    intro M M' E E' h1 h2
    rcases h1.lt_or_eq with h | h
    · have c1 : Continuous fun δ : ℝ => (1 - δ) * M' + (1 - (1 - δ) ^ 2) * E' := by fun_prop
      have c2 : Continuous fun δ : ℝ => (1 - δ) * M + (1 - (1 - δ) ^ 2) * E := by fun_prop
      exact (c1.continuousAt.eventually_lt c2.continuousAt (by simpa using h)).filter_mono nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
      have := mul_pos (show 0 < 1 - (1 - δ) ^ 2 by nlinarith only [hδ.1, hδ.2]) (sub_pos.2 (h2 h))
      rw [h]; linarith
  have ev1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ g ∈ G, ⟪ν (1 - δ), g⟫ < ⟪ν (1 - δ), f₁⟫ := by
    refine (eventually_all_finset G).2 fun g hg => ?_
    obtain ⟨hgV, hg0⟩ := mem_filter.1 hg
    simp only [iν]
    refine near (t1 g hgV) fun h => ?_
    rcases all g hgV f₁ hf₁ hg0 n2 ⟨m, hm, hmn, h, fun x hx => by rw [h]; exact t1 x hx⟩ with ⟨h', -⟩ | ⟨h', -⟩
    · rw [h']; exact s1
    · rw [h'] at h; exact absurd h hlt.ne
  have ev2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ f ∈ F, ⟪ν (-(1 - δ)), f⟫ < ⟪ν (-(1 - δ)), g₂⟫ := by
    refine (eventually_all_finset F).2 fun f hf => ?_
    obtain ⟨hfV, hf1⟩ := mem_filter.1 hf
    simp only [iν]
    have := near (M := -⟪m, g₂⟫) (M' := -⟪m, f⟫) (E := ⟪e, g₂⟫) (E' := ⟪e, f⟫) (neg_le_neg (t2 f hfV)) fun h => by
      have h := neg_injective h
      rcases all g₂ hg₂ f hfV n3 hf1 ⟨-m, neg_ne_zero.2 hm, by rw [inner_neg_left, hmn, neg_zero], by rw [inner_neg_left, inner_neg_left, h],
        fun x hx => by rw [inner_neg_left, inner_neg_left]; exact neg_le_neg (t2 x hx)⟩ with ⟨-, h'⟩ | ⟨-, h'⟩
      · rw [h'] at h; exact absurd h hlt.ne'
      · rw [h']; exact s2
    refine this.mono fun δ h => ?_
    linarith
  obtain ⟨δ, ⟨k1, k2⟩, hδ⟩ := ((ev1.and ev2).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have p1 : 0 ≤ φ (1 - δ) := sub_nonneg.2 (sup'_le _ _ fun g hg => (k1 g hg).le.trans (le_sup' (fun x => ⟪ν (1 - δ), x⟫) (mem_filter.2 ⟨hf₁, n2⟩)))
  have p2 : φ (-(1 - δ)) ≤ 0 := sub_nonpos.2 (sup'_le _ _ fun f hf => (k2 f hf).le.trans (le_sup' (fun x => ⟪ν (-(1 - δ)), x⟫) (mem_filter.2 ⟨hg₂, n3⟩)))
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by linarith [hδ.2]) cφ.continuousOn ⟨p2, p1⟩
  have hs1 : 0 < 1 - s ^ 2 := by nlinarith only [hs.1, hs.2, hδ.1, hδ.2]
  obtain ⟨f, hf, ef⟩ := exists_mem_eq_sup' neF fun x => ⟪ν s, x⟫
  obtain ⟨g, hg, eg⟩ := exists_mem_eq_sup' neG fun x => ⟪ν s, x⟫
  have efg : ⟪ν s, g⟫ = ⟪ν s, f⟫ := by simp only [hφ] at hs0; linarith
  have hν0 : ν s ≠ 0 := by
    intro h
    have h1 : ⟪ν s, e⟫ = 0 := by rw [h, inner_zero_left]
    rw [iν, real_inner_comm, hem, mul_zero, zero_add] at h1
    exact (mul_pos hs1 (real_inner_self_pos.2 he)).ne' h1
  have side : IsOverOneSide V n g f := by
    refine ⟨ν s, hν0, by rw [iν, hmn, hen]; ring, efg, fun x hx => ?_⟩
    rcases hplanes x hx with h | h
    · rw [← eg]; exact le_sup' (fun x => ⟪ν s, x⟫) (mem_filter.2 ⟨hx, h⟩)
    · rw [efg, ← ef]; exact le_sup' (fun x => ⟪ν s, x⟫) (mem_filter.2 ⟨hx, h⟩)
  rw [iν, iν] at efg
  rcases all g (mem_filter.1 hg).1 f (mem_filter.1 hf).1 (mem_filter.1 hg).2 (mem_filter.1 hf).2 side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e1] at efg
    linarith [mul_pos hs1 (sub_pos.2 s1)]
  · rw [e2] at efg
    linarith [mul_pos hs1 (sub_pos.2 s2)]

theorem _root_.MinimalityExtra.twoBridgesFromAboveIsLocallyRupert : TwoBridgesFromAboveIsLocallyRupert := by
  intro V n g₁ f₁ g₂ f₂ hV hcard hn hplanes h hline
  have hN := real_inner_self_pos.2 hn
  -- the bridges, seen from above
  set D : ℝ³ → ℝ³ → ℝ³ := fun g f => f - g - ⟪n, n⟫⁻¹ • n with hD
  have Dn : ∀ g f, ⟪n, g⟫ = 0 → ⟪n, f⟫ = 1 → ⟪D g f, n⟫ = 0 := fun g f h0 h1 => by
    rw [real_inner_comm]
    simp only [hD, inner_sub_right, real_inner_smul_right, h0, h1, inv_mul_cancel₀ hN.ne']; ring
  have Dl : ∀ l g f, ⟪l, n⟫ = 0 → ⟪l, D g f⟫ = ⟪l, f - g⟫ := fun l g f hl => by
    simp only [hD, inner_sub_right l (f - g), real_inner_smul_right, hl]; ring
  have D0 : ∀ g f, (∀ t : ℝ, f ≠ g + t • n) → D g f ≠ 0 := fun g f ht h0 => ht ⟪n, n⟫⁻¹ (eq_add_of_sub_eq' (sub_eq_zero.1 h0))
  have use : ∀ l, ⟪l, n⟫ = 0 → (∀ g ∈ V, ∀ f ∈ V, ⟪n, g⟫ = 0 → ⟪n, f⟫ = 1 → IsOverOneSide V n g f → ⟪l, D g f⟫ < 0) → IsLocallyRupert V := fun l hl k =>
    twoParallelFacesFromAboveIsLocallyRupert V n l hV hcard hn hplanes hl fun g hg f hf g0 f1 hs => by rw [← Dl l g f hl]; exact k g hg f hf g0 f1 hs
  have one : ∀ g' f' : ℝ³, (∀ g ∈ V, ∀ f ∈ V, ⟪n, g⟫ = 0 → ⟪n, f⟫ = 1 → IsOverOneSide V n g f → g = g' ∧ f = f') → IsLocallyRupert V := fun g' f' k => by
    by_cases h0 : ⟪n, g'⟫ = 0 ∧ ⟪n, f'⟫ = 1
    · refine use (-D g' f') (by rw [inner_neg_left, Dn _ _ h0.1 h0.2, neg_zero]) fun g hg f hf g0 f1 hs => ?_
      have ht := (h g hg f hf g0 f1 hs).2
      obtain ⟨rfl, rfl⟩ := k g hg f hf g0 f1 hs
      rw [inner_neg_left]
      exact neg_neg_of_pos (real_inner_self_pos.2 (D0 _ _ ht))
    · refine use 0 (inner_zero_left _) fun g hg f hf g0 f1 hs => ?_
      obtain ⟨rfl, rfl⟩ := k g hg f hf g0 f1 hs
      exact absurd ⟨g0, f1⟩ h0
  by_cases b1 : g₁ ∈ V ∧ f₁ ∈ V ∧ ⟪n, g₁⟫ = 0 ∧ ⟪n, f₁⟫ = 1 ∧ IsOverOneSide V n g₁ f₁
  swap
  · refine one g₂ f₂ fun g hg f hf g0 f1 hs => ((h g hg f hf g0 f1 hs).1).resolve_left ?_
    rintro ⟨rfl, rfl⟩
    exact b1 ⟨hg, hf, g0, f1, hs⟩
  by_cases b2 : g₂ ∈ V ∧ f₂ ∈ V ∧ ⟪n, g₂⟫ = 0 ∧ ⟪n, f₂⟫ = 1 ∧ IsOverOneSide V n g₂ f₂
  swap
  · refine one g₁ f₁ fun g hg f hf g0 f1 hs => ((h g hg f hf g0 f1 hs).1).resolve_right ?_
    rintro ⟨rfl, rfl⟩
    exact b2 ⟨hg, hf, g0, f1, hs⟩
  obtain ⟨hg₁, hf₁, n1, n2, hs1⟩ := b1
  obtain ⟨hg₂, hf₂, n3, n4, hs2⟩ := b2
  have z1 := D0 _ _ (h g₁ hg₁ f₁ hf₁ n1 n2 hs1).2
  have z2 := D0 _ _ (h g₂ hg₂ f₂ hf₂ n3 n4 hs2).2
  have c1 := Dn g₁ f₁ n1 n2
  have c2 := Dn g₂ f₂ n3 n4
  have p1 := norm_pos_iff.2 z1
  have p2 := norm_pos_iff.2 z2
  by_cases opp : ∃ r < (0 : ℝ), D g₂ f₂ = r • D g₁ f₁
  · -- opposite directions
    exfalso
    obtain ⟨r, hr, er⟩ := opp
    obtain ⟨m, hm, m1, m2, m3⟩ := hs1
    obtain ⟨m', hm', m1', m2', m3'⟩ := hs2
    have o1 : ⟪m, D g₁ f₁⟫ = 0 := by rw [Dl m _ _ m1, inner_sub_right, m2, sub_self]
    have o2 : ⟪m', D g₁ f₁⟫ = 0 := by
      have : ⟪m', D g₂ f₂⟫ = 0 := by rw [Dl m' _ _ m1', inner_sub_right, m2', sub_self]
      rw [er, real_inner_smul_right] at this
      exact (mul_eq_zero.1 this).resolve_left hr.ne
    -- `m'` is a multiple of `m`
    have hc : cross n (D g₁ f₁) ≠ 0 := by
      rw [← real_inner_self_pos, ParallelFaces.inner_cross_self, show ⟪n, D g₁ f₁⟫ = 0 by rw [real_inner_comm]; exact c1]
      have := mul_pos hN (real_inner_self_pos.2 z1)
      linarith
    obtain ⟨κ, hκ⟩ := ParallelFaces.exists_smul (w := m) hc (by rw [real_inner_comm]; exact m1) (by rw [real_inner_comm]; exact o1)
    obtain ⟨κ', hκ'⟩ := ParallelFaces.exists_smul (w := m') hc (by rw [real_inner_comm]; exact m1') (by rw [real_inner_comm]; exact o2)
    have k0 : κ ≠ 0 := by rintro rfl; exact hm (by rw [hκ, zero_smul])
    have k0' : κ' ≠ 0 := by rintro rfl; exact hm' (by rw [hκ', zero_smul])
    have em : ∀ x, ⟪m', x⟫ = κ' / κ * ⟪m, x⟫ := fun x => by
      rw [hκ, hκ', real_inner_smul_left, real_inner_smul_left, ← mul_assoc, div_mul_cancel₀ _ k0]
    rcases lt_or_gt_of_ne (div_ne_zero k0' k0) with hq | hq
    · have low : ∀ x ∈ V, ⟪m, g₂⟫ ≤ ⟪m, x⟫ := fun x hx => by
        have := m3' x hx
        rw [em, em] at this
        exact (mul_le_mul_left_of_neg hq).1 this
      have e2 : ⟪m, f₂⟫ = ⟪m, g₂⟫ := by
        have := m2'
        rw [em, em] at this
        exact (mul_left_cancel₀ hq.ne this).symm
      have hlt : ⟪m, g₂⟫ < ⟪m, f₁⟫ := lt_of_le_of_ne (low f₁ hf₁) fun h' => hline ⟨m, hm, m1, m2, h'.symm, e2.symm⟩
      have s1 := real_inner_self_pos.2 z1
      have s2 : ⟪D g₁ f₁, D g₂ f₂⟫ < 0 := by rw [er, real_inner_smul_right]; exact mul_neg_of_neg_of_pos hr s1
      rw [Dl _ _ _ c1, inner_sub_right] at s1 s2
      exact exists_third hplanes hg₁ hf₁ hg₂ hf₂ n1 n2 n3 n4 hm m1 c1 (by rw [real_inner_comm]; exact o1) (fun g hg f hf g0 f1 hs => (h g hg f hf g0 f1 hs).1)
        (fun x hx => by rw [← m2]; exact m3 x hx) m2 low e2 hlt (by linarith) (by linarith)
    · have top : ∀ x ∈ V, ⟪m, x⟫ ≤ ⟪m, g₂⟫ := fun x hx => by
        have := m3' x hx
        rw [em, em] at this
        exact le_of_mul_le_mul_left this hq
      have e2 : ⟪m, g₂⟫ = ⟪m, f₂⟫ := by
        have := m2'
        rw [em, em] at this
        exact mul_left_cancel₀ hq.ne' this
      exact hline ⟨m, hm, m1, m2, le_antisymm (top f₁ hf₁) (by rw [← m2]; exact m3 g₂ hg₂), e2⟩
  · have hpos : 0 < ‖D g₁ f₁‖ * ‖D g₂ f₂‖ + ⟪D g₁ f₁, D g₂ f₂⟫ := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (D g₁ f₁) (D g₂ f₂))
      refine lt_of_le_of_ne (by linarith) fun h2 => opp ?_
      have h3 : ⟪D g₁ f₁, D g₂ f₂⟫ / (‖D g₁ f₁‖ * ‖D g₂ f₂‖) = -1 := by
        rw [div_eq_iff (mul_pos p1 p2).ne']; linarith
      exact ((real_inner_div_norm_mul_norm_eq_neg_one_iff _ _).1 h3).2
    refine use (-(‖D g₂ f₂‖ • D g₁ f₁ + ‖D g₁ f₁‖ • D g₂ f₂)) ?_ fun g hg f hf g0 f1 hs => ?_
    · rw [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, c1, c2]; ring
    · rw [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases (h g hg f hf g0 f1 hs).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [real_inner_self_eq_norm_sq, real_inner_comm (D g f)]
        linarith [mul_pos p1 hpos]
      · rw [real_inner_self_eq_norm_sq]
        linarith [mul_pos p2 hpos]

end MinimalityExtra.FacesFromAbove

end
