module

public import Minimality.TriTie
public import Minimality.ParallelFacets
public import Minimality.EdgeChord
public import Minimality.TriFacetsChord

@[expose] public section

/-!
# Frames for the special value of Lemma T′

At the special value of the types 05, 10, 13, 17, 19, 23, 27 the common view has a
triangle shadow with three edge-on faces, and one corner carries a vertical edge.
One reads Lemma T′ at each corner (`SpecialValue.lean`). This file has the frame and coordinate
lemmas for those readings:

- `hasInwardMotion_edge_coords_mode_chord`: Lemma T′ over an edge with the far ends tied, when
  the far end of the first face is its strict top (or bottom), with points on the far
  side (the core `edge_core_gen_chord` is in `TriFacesChord.lean`);
- `vertex_core_parc`, `hasInwardMotion_vertex_coords_parc`: Lemma T′ at a vertex with a vertical
  edge over a far corner (an extension of Lemma T′ to the mixed sectors where the vertical
  edge's other end is hidden), points on the far side on the side that the tilt hides.
-/

namespace Minimality

open Finset Filter Topology
open scoped RealInnerProductSpace

set_option maxHeartbeats 8000000 in
/-- **Lemma T′ over an edge, the tie allowed, in frame coordinates** (`hasInwardMotion_edge_coords_chord`
with the far ends allowed to tie): `s z_xb < s z_xa`, or the far end `xa` of `Q1` is its
strict top in `s z` (so the chain of `Q1` rises to it, the mode "`C1` rises" of
`isRupert_triShadow2_gen`); and
every point off both faces is strictly inside the shadow triangle or on its far side,
there on the side `σ` of the segment `xa xb` (one tilt ratio hides them all). -/
theorem hasInwardMotion_edge_coords_mode_chord (O r1 r2 : ℝ²) (hρ : 0 < cross2 r1 r2) (V Q1 Q2 : Finset ℝ³)
    (v w : ℝ³) (hvw : v 2 < w 2) (a b : ℝ³ → ℝ)
    (hy : ∀ p ∈ V, p = oblPt O r1 r2 (a p) (b p) (p 2))
    (h1V : Q1 ⊆ V) (h2V : Q2 ⊆ V) (hint : Q1 ∩ Q2 = {v, w})
    (hb1 : ∀ p ∈ Q1, b p = 0) (hb1' : ∀ p ∈ V, p ∉ Q1 → 0 < b p)
    (ha2 : ∀ p ∈ Q2, a p = 0) (ha2' : ∀ p ∈ V, p ∉ Q2 → 0 < a p)
    (hne1 : ∃ p ∈ Q1, p ∉ Q2) (hne2 : ∃ p ∈ Q2, p ∉ Q1)
    (hcol : ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V, p ≠ q → p ≠ r → q ≠ r → ∀ c : ℝ, r - p ≠ c • (q - p))
    (hinjv : Set.InjOn (fun p => (a p, b p)) ((V.erase v : Finset ℝ³) : Set ℝ³))
    (hinjw : Set.InjOn (fun p => (a p, b p)) ((V.erase w : Finset ℝ³) : Set ℝ³))
    (xa xb : ℝ³) (hxa : xa ∈ Q1) (hxb : xb ∈ Q2) (hxa2 : xa ∉ Q2) (hxb1 : xb ∉ Q1)
    (hamax : ∀ p ∈ Q1, a p ≤ a xa) (hbmax : ∀ q ∈ Q2, b q ≤ b xb)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hmode : s * xb 2 < s * xa 2 ∨ ∀ p ∈ Q1, p ≠ xa → s * p 2 < s * xa 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hin : ∀ y ∈ V, y ∉ Q1 → y ∉ Q2 → a y / a xa + b y / b xb < 1 ∨
      (a y / a xa + b y / b xb = 1 ∧ 0 < σ * s * (b xb * (y 2 - xa 2) - b y * (xb 2 - xa 2)))) :
    HasInwardMotion V := by
  have mem12 : ∀ p, p ∈ Q1 → p ∈ Q2 → p = v ∨ p = w := by
    intro p h1 h2
    have : p ∈ Q1 ∩ Q2 := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [hint] at this; simpa using this
  have hvi : v ∈ Q1 ∩ Q2 := by rw [hint]; simp
  have hwi : w ∈ Q1 ∩ Q2 := by rw [hint]; simp
  have hv1 := (Finset.mem_inter.mp hvi).1; have hv2 := (Finset.mem_inter.mp hvi).2
  have hw1 := (Finset.mem_inter.mp hwi).1; have hw2 := (Finset.mem_inter.mp hwi).2
  have hav := ha2 v hv2; have haw := ha2 w hw2
  have hbv := hb1 v hv1; have hbw := hb1 w hw1
  have hvw' : v ≠ w := fun e => by rw [e] at hvw; exact lt_irrefl _ hvw
  -- the faces in their planes
  set S1 := Q1.image (fun p => (a p, p 2)) with hS1
  set S2 := Q2.image (fun p => (b p, p 2)) with hS2
  have ofS1 : ∀ x z, (x, z) ∈ S1 → ∃ p ∈ Q1, a p = x ∧ p 2 = z := by
    intro x z h; rw [hS1, Finset.mem_image] at h
    obtain ⟨p, hp, e⟩ := h; simp only [Prod.mk.injEq] at e; exact ⟨p, hp, e.1, e.2⟩
  have ofS2 : ∀ x z, (x, z) ∈ S2 → ∃ p ∈ Q2, b p = x ∧ p 2 = z := by
    intro x z h; rw [hS2, Finset.mem_image] at h
    obtain ⟨p, hp, e⟩ := h; simp only [Prod.mk.injEq] at e; exact ⟨p, hp, e.1, e.2⟩
  have pt1 : ∀ p ∈ Q1, p = oblPt O r1 r2 (a p) 0 (p 2) := fun p hp => by
    conv_lhs => rw [hy p (h1V hp), hb1 p hp]
  have pt2 : ∀ p ∈ Q2, p = oblPt O r1 r2 0 (b p) (p 2) := fun p hp => by
    conv_lhs => rw [hy p (h2V hp), ha2 p hp]
  have d1 : ∀ {r r' : ℝ × ℝ} {u u' : ℝ³}, r ≠ r' → a u = r.1 → u 2 = r.2 → a u' = r'.1 →
      u' 2 = r'.2 → u ≠ u' := by
    intro r r' u u' h h1 h2 h1' h2' hu; apply h
    exact Prod.ext (by rw [← h1, ← h1', hu]) (by rw [← h2, ← h2', hu])
  have d2 : ∀ {r r' : ℝ × ℝ} {u u' : ℝ³}, r ≠ r' → b u = r.1 → u 2 = r.2 → b u' = r'.1 →
      u' 2 = r'.2 → u ≠ u' := by
    intro r r' u u' h h1 h2 h1' h2' hu; apply h
    exact Prod.ext (by rw [← h1, ← h1', hu]) (by rw [← h2, ← h2', hu])
  -- chains of the first face
  have chains1 : ∀ (s : ℝ) (u u' : ℝ³), (s = 1 ∨ s = -1) → (u = v ∧ u' = w ∨ u = w ∧ u' = v) →
      s * u' 2 < s * u 2 → ∃ m ca cz, ChainOK (fun x z => (x, z) ∈ S1) (u 2) s m ca cz := by
    intro s u u' hs huu hso
    have hu1 : u ∈ Q1 := by rcases huu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hau : a u = 0 := by rcases huu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hinj : Set.InjOn (fun p => (a p, b p)) ((V.erase u' : Finset ℝ³) : Set ℝ³) := by
      rcases huu with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hinjw
      · exact hinjv
    apply exists_chainOK_edge S1 (u 2) (u' 2) s hs hso
      (by rw [hS1, Finset.mem_image]; exact ⟨u, hu1, by rw [hau]⟩)
    · intro q hq h0 h1
      obtain ⟨p, hp, e1, e2⟩ := ofS1 q.1 q.2 hq
      by_cases hp2 : p ∈ Q2
      · exfalso
        have hpe : p = u ∨ p = u' := by
          rcases mem12 p hp hp2 with rfl | rfl <;> rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rcases hpe with rfl | rfl
        · exact h0 (Prod.ext (by rw [← e1, hau]) (by rw [← e2]))
        · apply h1; refine Prod.ext ?_ (by rw [← e2])
          show q.1 = 0; rw [← e1]; exact ha2 p hp2
      · rw [← e1]; exact ha2' p (h1V hp) hp2
    · obtain ⟨p, hp, hp2⟩ := hne1
      exact ⟨(a p, p 2), Finset.mem_image_of_mem _ hp, ha2' p (h1V hp) hp2⟩
    · intro q hq q' hq' e
      have hq0 := Finset.ne_of_mem_erase hq; have hq0' := Finset.ne_of_mem_erase hq'
      obtain ⟨p, hp, e1, e2⟩ := ofS1 q.1 q.2 (Finset.mem_of_mem_erase hq)
      obtain ⟨p', hp', e1', e2'⟩ := ofS1 q'.1 q'.2 (Finset.mem_of_mem_erase hq')
      have pu : p ≠ u' := fun h => hq0 (Prod.ext (by
        show q.1 = 0; rw [← e1, h]; rcases huu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption)
        (by rw [← e2, h]))
      have pu' : p' ≠ u' := fun h => hq0' (Prod.ext (by
        show q'.1 = 0; rw [← e1', h]; rcases huu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption)
        (by rw [← e2', h]))
      have : p = p' := hinj (Finset.mem_erase.mpr ⟨pu, h1V hp⟩) (Finset.mem_erase.mpr ⟨pu', h1V hp'⟩)
        (by simp only [Prod.mk.injEq]; rw [hb1 p hp, hb1 p' hp']; exact ⟨by rw [e1, e1']; exact e, rfl⟩)
      exact Prod.ext e (by rw [← e2, ← e2', this])
    · intro q hq q' hq' q'' hq'' n1 n2 n3
      obtain ⟨p, hp, e1, e2⟩ := ofS1 q.1 q.2 hq
      obtain ⟨p', hp', e1', e2'⟩ := ofS1 q'.1 q'.2 hq'
      obtain ⟨p'', hp'', e1'', e2''⟩ := ofS1 q''.1 q''.2 hq''
      have := orient_ne_of_frame1' (O := O) (r1 := r1) (r2 := r2) (ai := a p) (zi := p 2)
        (aj := a p') (zj := p' 2) (zk := p'' 2) (ak := a p'')
        (by rw [e1, e2, e1', e2']; exact n1) (by
          intro c; rw [← pt1 p hp, ← pt1 p' hp', ← pt1 p'' hp'']
          exact hcol p (h1V hp) p' (h1V hp') p'' (h1V hp'') (d1 n1 e1 e2 e1' e2')
            (d1 n2 e1 e2 e1'' e2'') (d1 n3 e1' e2' e1'' e2'') c)
      unfold orient2 at this; rwa [e1, e2, e1', e2', e1'', e2''] at this
  have chains2 : ∀ (s : ℝ) (u u' : ℝ³), (s = 1 ∨ s = -1) → (u = v ∧ u' = w ∨ u = w ∧ u' = v) →
      s * u' 2 < s * u 2 → ∃ m ca cz, ChainOK (fun x z => (x, z) ∈ S2) (u 2) s m ca cz := by
    intro s u u' hs huu hso
    have hu2 : u ∈ Q2 := by rcases huu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hbu : b u = 0 := by rcases huu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hinj : Set.InjOn (fun p => (a p, b p)) ((V.erase u' : Finset ℝ³) : Set ℝ³) := by
      rcases huu with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hinjw
      · exact hinjv
    apply exists_chainOK_edge S2 (u 2) (u' 2) s hs hso
      (by rw [hS2, Finset.mem_image]; exact ⟨u, hu2, by rw [hbu]⟩)
    · intro q hq h0 h1
      obtain ⟨p, hp, e1, e2⟩ := ofS2 q.1 q.2 hq
      by_cases hp1 : p ∈ Q1
      · exfalso
        have hpe : p = u ∨ p = u' := by
          rcases mem12 p hp1 hp with rfl | rfl <;> rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rcases hpe with rfl | rfl
        · exact h0 (Prod.ext (by rw [← e1, hbu]) (by rw [← e2]))
        · apply h1; refine Prod.ext ?_ (by rw [← e2])
          show q.1 = 0; rw [← e1]; exact hb1 p hp1
      · rw [← e1]; exact hb1' p (h2V hp) hp1
    · obtain ⟨p, hp, hp1⟩ := hne2
      exact ⟨(b p, p 2), Finset.mem_image_of_mem _ hp, hb1' p (h2V hp) hp1⟩
    · intro q hq q' hq' e
      have hq0 := Finset.ne_of_mem_erase hq; have hq0' := Finset.ne_of_mem_erase hq'
      obtain ⟨p, hp, e1, e2⟩ := ofS2 q.1 q.2 (Finset.mem_of_mem_erase hq)
      obtain ⟨p', hp', e1', e2'⟩ := ofS2 q'.1 q'.2 (Finset.mem_of_mem_erase hq')
      have pu : p ≠ u' := fun h => hq0 (Prod.ext (by
        show q.1 = 0; rw [← e1, h]; rcases huu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption)
        (by rw [← e2, h]))
      have pu' : p' ≠ u' := fun h => hq0' (Prod.ext (by
        show q'.1 = 0; rw [← e1', h]; rcases huu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption)
        (by rw [← e2', h]))
      have : p = p' := hinj (Finset.mem_erase.mpr ⟨pu, h2V hp⟩) (Finset.mem_erase.mpr ⟨pu', h2V hp'⟩)
        (by simp only [Prod.mk.injEq]; rw [ha2 p hp, ha2 p' hp']; exact ⟨rfl, by rw [e1, e1']; exact e⟩)
      exact Prod.ext e (by rw [← e2, ← e2', this])
    · intro q hq q' hq' q'' hq'' n1 n2 n3
      obtain ⟨p, hp, e1, e2⟩ := ofS2 q.1 q.2 hq
      obtain ⟨p', hp', e1', e2'⟩ := ofS2 q'.1 q'.2 hq'
      obtain ⟨p'', hp'', e1'', e2''⟩ := ofS2 q''.1 q''.2 hq''
      have := orient_ne_of_frame2' (O := O) (r1 := r1) (r2 := r2) (bi := b p) (zi := p 2)
        (bj := b p') (zj := p' 2) (zk := p'' 2) (bk := b p'')
        (by rw [e1, e2, e1', e2']; exact n1) (by
          intro c; rw [← pt2 p hp, ← pt2 p' hp', ← pt2 p'' hp'']
          exact hcol p (h2V hp) p' (h2V hp') p'' (h2V hp'') (d2 n1 e1 e2 e1' e2')
            (d2 n2 e1 e2 e1'' e2'') (d2 n3 e1' e2' e1'' e2'') c)
      unfold orient2 at this; rwa [e1, e2, e1', e2', e1'', e2''] at this
  have hA := ha2' xa (h1V hxa) hxa2
  have hB := hb1' xb (h2V hxb) hxb1
  -- the apex vertex of each chain: `C1` starts at the top for `s = 1`
  obtain ⟨u, u', huu, hso⟩ : ∃ u u' : ℝ³, (u = v ∧ u' = w ∨ u = w ∧ u' = v) ∧ s * u' 2 < s * u 2 := by
    rcases hs with rfl | rfl
    · exact ⟨w, v, Or.inr ⟨rfl, rfl⟩, by linarith⟩
    · exact ⟨v, w, Or.inl ⟨rfl, rfl⟩, by linarith⟩
  have huu' : u' = v ∧ u = w ∨ u' = w ∧ u = v := by
    rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨m, ca, cz, C1⟩ := chains1 s u u' hs huu hso
  obtain ⟨n, cb, dz, C2⟩ := chains2 (-s) u' u hns huu' (by linarith)
  have hu1 : u ∈ Q1 := by rcases huu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hu'1 : u' ∈ Q1 := by rcases huu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have hu2 : u ∈ Q2 := by rcases huu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hu'2 : u' ∈ Q2 := by rcases huu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have hau : a u = 0 := ha2 u hu2
  have hau' : a u' = 0 := ha2 u' hu'2
  have hbu : b u = 0 := hb1 u hu1
  have hbu' : b u' = 0 := hb1 u' hu'1
  -- the far ends of the chains are `xa`, `xb`
  have fa : ca m = a xa ∧ cz m = xa 2 := by
    obtain ⟨p, hp, e1, e2⟩ := ofS1 _ _ (C1.mem m le_rfl)
    by_contra hne
    have := C1.far (a xa) (xa 2) (Finset.mem_image_of_mem _ hxa)
      (fun h => hne ⟨h.1.symm, h.2.symm⟩)
    have := hamax p hp; linarith
  have fb : cb n = b xb ∧ dz n = xb 2 := by
    obtain ⟨q, hq, e1, e2⟩ := ofS2 _ _ (C2.mem n le_rfl)
    by_contra hne
    have := C2.far (b xb) (xb 2) (Finset.mem_image_of_mem (fun p => (b p, p 2)) hxb)
      (fun h => hne ⟨h.1.symm, h.2.symm⟩)
    have := hbmax q hq; linarith
  refine edge_core_gen_chord O r1 r2 hρ (fun x z => (x, z) ∈ S1) (fun x z => (x, z) ∈ S2) s hs
    (z1s := u 2) (z2s := u' 2) hso C1 (by simpa using C2) ?_ ?_ ?_
    (Finset.mem_image.mpr ⟨u', hu'1, by rw [hau']⟩) (Finset.mem_image.mpr ⟨u, hu2, by rw [hbu]⟩)
    ?_ ?_ σ hσ V ?_ ?_ ?_
  · -- far depths distinct, or `C1` rises to `xa`, its strict top
    rcases hmode with hlt | htop
    · left; rw [fa.2, fb.2]; exact hlt
    right; left
    refine C1.rise_of_far_top fun x z hq hn => ?_
    obtain ⟨p, hp, e1, e2⟩ := ofS1 x z hq
    have hpa : p ≠ xa := fun h => hn ⟨by rw [← e1, h, fa.1], by rw [← e2, h, fa.2]⟩
    rw [← e2, fa.2]; exact htop p hp hpa
  · intro z h
    obtain ⟨p, hp, e1, e2⟩ := ofS1 0 z h
    by_cases hp2 : p ∈ Q2
    · rcases mem12 p hp hp2 with rfl | rfl <;> rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [← e2]
    · linarith [ha2' p (h1V hp) hp2]
  · intro z h
    obtain ⟨p, hp, e1, e2⟩ := ofS2 0 z h
    by_cases hp1 : p ∈ Q1
    · rcases mem12 p hp1 hp with rfl | rfl <;> rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [← e2]
    · linarith [hb1' p (h2V hp) hp1]
  · intro x z h
    obtain ⟨p, hp, e1, e2⟩ := ofS1 x z h
    by_cases hp2 : p ∈ Q2
    · rw [← e1, ha2 p hp2]
    · rw [← e1]; exact (ha2' p (h1V hp) hp2).le
  · intro x z h
    obtain ⟨p, hp, e1, e2⟩ := ofS2 x z h
    by_cases hp1 : p ∈ Q1
    · rw [← e1, hb1 p hp1]
    · rw [← e1]; exact (hb1' p (h2V hp) hp1).le
  · intro x z h
    obtain ⟨p, hp, e1, e2⟩ := ofS1 x z h
    rw [← e1, ← e2, ← pt1 p hp]; exact h1V hp
  · intro x z h
    obtain ⟨p, hp, e1, e2⟩ := ofS2 x z h
    rw [← e1, ← e2, ← pt2 p hp]; exact h2V hp
  · intro y hy'
    refine ⟨a y, b y, y 2, hy y hy', ?_⟩
    by_cases h1 : y ∈ Q1
    · exact Or.inl ⟨hb1 y h1, Finset.mem_image_of_mem _ h1⟩
    by_cases h2 : y ∈ Q2
    · exact Or.inr (Or.inl ⟨ha2 y h2, Finset.mem_image_of_mem (fun p => (b p, p 2)) h2⟩)
    have ha := ha2' y hy' h2
    have hb := hb1' y hy' h1
    rw [fa.1, fa.2, fb.1, fb.2]
    rcases hin y hy' h1 h2 with hlt | ⟨heq, hside⟩
    · refine Or.inr (Or.inr (Or.inl ⟨ha, hb, ?_⟩))
      rw [div_add_div _ _ hA.ne' hB.ne', div_lt_one (mul_pos hA hB)] at hlt
      linarith
    · refine Or.inr (Or.inr (Or.inr ⟨ha, hb, ?_, hside⟩))
      rw [div_add_div _ _ hA.ne' hB.ne', div_eq_one_iff_eq (mul_pos hA hB).ne'] at heq
      linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma T′ at a vertex with vertical companions at the far ends, the core.** As
`vertex_core_par`, with points on the far side (on the chord) allowed where the tilt
ratio hides them (`chord_tiltOK`). -/
theorem vertex_core_parc (O r1 r2 : ℝ²) (hρ : 0 < cross2 r1 r2) (Q1 Q2 : ℝ → ℝ → Prop)
    {z0 : ℝ} (s : ℝ) (hs : s = 1 ∨ s = -1) {m n : ℕ} {ca cz cb dz : ℕ → ℝ}
    (C1 : ChainOKc Q1 z0 s m ca cz) (C2 : ChainOKc Q2 z0 (-s) n cb dz)
    (hAB : s * dz n < s * cz m) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hr1 : ∀ z, Q1 (ca m) z → z ≠ cz m → ca m * β < cb n * α)
    (hr2 : ∀ z, Q2 (cb n) z → z ≠ dz n → cb n * α < ca m * β)
    (hap1 : ∀ z, Q1 0 z → z = z0) (hap2 : ∀ z, Q2 0 z → z = z0)
    (hpos1 : ∀ a z, Q1 a z → 0 ≤ a) (hpos2 : ∀ b z, Q2 b z → 0 ≤ b)
    (V : Finset ℝ³)
    (hV1 : ∀ a z, Q1 a z → oblPt O r1 r2 a 0 z ∈ V) (hV2 : ∀ b z, Q2 b z → oblPt O r1 r2 0 b z ∈ V)
    (hVc : ∀ y ∈ V, ∃ a b z, y = oblPt O r1 r2 a b z ∧
      ((b = 0 ∧ Q1 a z) ∨ (a = 0 ∧ Q2 b z) ∨ (0 < a ∧ 0 < b ∧ a * cb n + b * ca m < ca m * cb n) ∨
        (0 < a ∧ 0 < b ∧ a * cb n + b * ca m = ca m * cb n ∧
          0 < s * (ca m * β - cb n * α) * (cb n * (z - cz m) - b * (dz n - cz m))))) :
    HasInwardMotion V := by
  have hA0 := C1.far_pos
  have hB0 := C2.far_pos
  have c10 := C1.start; have c20 := C2.start
  have side1 : ∀ a z, Q1 a z → ∀ l, l < m → oblPt O r1 r2 a 0 z ≠ oblPt O r1 r2 (ca l) 0 (cz l) →
      oblPt O r1 r2 a 0 z ≠ oblPt O r1 r2 (ca (l + 1)) 0 (cz (l + 1)) →
      s * ((ca (l + 1) - ca l) * (z - cz l) - (cz (l + 1) - cz l) * (a - ca l)) < 0 := by
    intro a z hq l hl h1 h2
    exact C1.side a z hq l hl (fun ⟨e1, e2⟩ => h1 (by rw [e1, e2]))
      (fun ⟨e1, e2⟩ => h2 (by rw [e1, e2]))
  have side2 : ∀ b z, Q2 b z → ∀ l, l < n →
      oblPt O r1 r2 0 b z ≠ oblPt O r1 r2 0 (cb (l + 1)) (dz (l + 1)) →
      oblPt O r1 r2 0 b z ≠ oblPt O r1 r2 0 (cb l) (dz l) →
      s * ((cb l - cb (l + 1)) * (z - dz (l + 1)) - (dz l - dz (l + 1)) * (b - cb (l + 1))) < 0 := by
    intro b z hq l hl h1 h2
    have := C2.side b z hq l hl (fun ⟨e1, e2⟩ => h2 (by rw [e1, e2]))
      (fun ⟨e1, e2⟩ => h1 (by rw [e1, e2]))
    have e : s * ((cb l - cb (l + 1)) * (z - dz (l + 1)) - (dz l - dz (l + 1)) * (b - cb (l + 1))) =
      -s * ((cb (l + 1) - cb l) * (z - dz l) - (dz (l + 1) - dz l) * (b - cb l)) := by ring
    rw [e]; exact this
  have q20 : Q2 0 z0 := by rw [← c20.2, ← c20.1]; exact C2.mem 0 (Nat.zero_le _)
  have q10 : Q1 0 z0 := by rw [← c10.2, ← c10.1]; exact C1.mem 0 (Nat.zero_le _)
  -- the far tests, with the companions
  have far1 : ∀ a z, Q1 a z →
      TiltOK (ca m) 0 (cz m) 0 (cb n) (dz n) a 0 z (-s * α) (s * β) ∨
        oblPt O r1 r2 a 0 z = oblPt O r1 r2 (ca m) 0 (cz m) := by
    intro a z hq
    by_cases h : a = ca m ∧ z = cz m
    · right; rw [h.1, h.2]
    rcases C1.far a z hq h with hlt | ⟨ea, hc⟩
    · left; exact far_tiltOK (by nlinarith only [hB0, hlt])
    · left; subst ea
      have hz : z ≠ cz m := fun e => by rw [e] at hc; simp at hc
      exact tiltOK_farComp1 hc (hr1 z hq hz)
  have far2 : ∀ b z, Q2 b z →
      TiltOK (ca m) 0 (cz m) 0 (cb n) (dz n) 0 b z (-s * α) (s * β) ∨
        oblPt O r1 r2 0 b z = oblPt O r1 r2 0 (cb n) (dz n) := by
    intro b z hq
    by_cases h : b = cb n ∧ z = dz n
    · right; rw [h.1, h.2]
    rcases C2.far b z hq h with hlt | ⟨eb, hc⟩
    · left; exact far_tiltOK (by nlinarith only [hA0, hlt])
    · left; subst eb
      have hz : z ≠ dz n := fun e => by rw [e] at hc; simp at hc
      exact tiltOK_farComp2 (by linarith) (hr2 z hq hz)
  refine hasInwardMotion_triShadow_tilt O r1 r2 hρ C1.one_le C2.one_le s hs hα hβ ca cz cb dz c10.1 c20.1
    (by rw [c10.2, c20.2]) C1.inc C2.inc V (fun l hl => hV1 _ _ (C1.mem l hl))
    (fun l hl => hV2 _ _ (C2.mem l hl)) ?_ hAB
  intro y hy
  obtain ⟨a, b, z, rfl, hc⟩ := hVc y hy
  rcases hc with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨ha, hb, hin⟩ | ⟨ha, hb, hch, hpos⟩
  · refine ⟨a, 0, z, rfl, hpos1 a z hq, le_rfl, ?_, fun _ => side1 a z hq, ?_⟩
    · rcases far1 a z hq with h | h
      · exact Or.inl h
      · right; left; exact h
    · intro ha; subst ha; rw [hap1 z hq]; exact side2 0 z0 q20
  · refine ⟨0, b, z, rfl, le_rfl, hpos2 b z hq, ?_, ?_, fun _ => side2 b z hq⟩
    · rcases far2 b z hq with h | h
      · exact Or.inl h
      · right; right; exact h
    · intro hb; subst hb; rw [hap2 z hq]; exact side1 0 z0 q10
  · exact ⟨a, b, z, rfl, ha.le, hb.le, Or.inl (far_tiltOK hin), fun h => absurd h hb.ne',
      fun h => absurd h ha.ne'⟩
  · exact ⟨a, b, z, rfl, ha.le, hb.le, Or.inl (chord_tiltOK hB0 hch hpos), fun h => absurd h hb.ne',
      fun h => absurd h ha.ne'⟩

set_option maxHeartbeats 8000000 in
/-- **Lemma T′ at a vertex with a vertical edge over a far corner, in frame coordinates.**
As `isRupert_vertex_coords_par`, for one mixed sector given explicitly: `xa` is the far
end of `Q1` shown by its chain of sign `s` (the top in `s z` of its vertical), `xb` that
of `Q2` for the sign `-s`, and `s z_xb < s z_xa`. Vertical companions are allowed at the
far ends (hidden by the tilt ratio, whose side is `σ`), and points off both faces may lie
on the far side when they are on the side `σ` of the segment `xa xb`. This is the
Extension of Lemma T′ in the mixed
sectors where the vertical edge shows one end. -/
theorem hasInwardMotion_vertex_coords_parc (O r1 r2 : ℝ²) (hρ : 0 < cross2 r1 r2) (V Q1 Q2 : Finset ℝ³)
    (v : ℝ³) (a b : ℝ³ → ℝ) (hy : ∀ p ∈ V, p = oblPt O r1 r2 (a p) (b p) (p 2))
    (h1V : Q1 ⊆ V) (h2V : Q2 ⊆ V) (hint : Q1 ∩ Q2 = {v})
    (hb1 : ∀ p ∈ Q1, b p = 0) (hb1' : ∀ p ∈ V, p ∉ Q1 → 0 < b p)
    (ha2 : ∀ p ∈ Q2, a p = 0) (ha2' : ∀ p ∈ V, p ∉ Q2 → 0 < a p)
    (hne1 : ∃ p ∈ Q1, p ≠ v) (hne2 : ∃ p ∈ Q2, p ≠ v)
    (hcol : ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V, p ≠ q → p ≠ r → q ≠ r → ∀ c : ℝ, r - p ≠ c • (q - p))
    (s : ℝ) (hs : s = 1 ∨ s = -1) (xa xb : ℝ³) (hxa : xa ∈ Q1) (hxb : xb ∈ Q2)
    (hamax : ∀ p ∈ Q1, a p ≤ a xa) (hbmax : ∀ q ∈ Q2, b q ≤ b xb)
    (htopa : ∀ p ∈ Q1, a p = a xa → p ≠ xa → s * p 2 < s * xa 2)
    (hbotb : ∀ q ∈ Q2, b q = b xb → q ≠ xb → s * xb 2 < s * q 2)
    (hAB : s * xb 2 < s * xa 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hc1 : (∃ p ∈ Q1, a p = a xa ∧ p ≠ xa) → σ = -1)
    (hc2 : (∃ q ∈ Q2, b q = b xb ∧ q ≠ xb) → σ = 1)
    (hin : ∀ y ∈ V, y ∉ Q1 → y ∉ Q2 → a y / a xa + b y / b xb < 1 ∨
      (a y / a xa + b y / b xb = 1 ∧ 0 < σ * s * (b xb * (y 2 - xa 2) - b y * (xb 2 - xa 2)))) :
    HasInwardMotion V := by
  classical
  have hv1 : v ∈ Q1 := (Finset.mem_inter.mp (hint ▸ Finset.mem_singleton_self v)).1
  have hv2 : v ∈ Q2 := (Finset.mem_inter.mp (hint ▸ Finset.mem_singleton_self v)).2
  have only : ∀ p ∈ Q1, p ∈ Q2 → p = v := by
    intro p h1 h2
    have : p ∈ Q1 ∩ Q2 := Finset.mem_inter.mpr ⟨h1, h2⟩
    rwa [hint, Finset.mem_singleton] at this
  have hav : a v = 0 := ha2 v hv2
  have hbv : b v = 0 := hb1 v hv1
  have apos : ∀ p ∈ Q1, p ≠ v → 0 < a p := fun p hp hpv =>
    ha2' p (h1V hp) (fun h => hpv (only p hp h))
  have bpos : ∀ p ∈ Q2, p ≠ v → 0 < b p := fun p hp hpv =>
    hb1' p (h2V hp) (fun h => hpv (only p h hp))
  -- the faces in their planes
  set S1 := Q1.image (fun p => (a p, p 2)) with hS1
  set S2 := Q2.image (fun p => (b p, p 2)) with hS2
  have ofS1 : ∀ x z, (x, z) ∈ S1 → ∃ p ∈ Q1, a p = x ∧ p 2 = z := by
    intro x z h; rw [hS1, Finset.mem_image] at h
    obtain ⟨p, hp, e⟩ := h; simp only [Prod.mk.injEq] at e; exact ⟨p, hp, e.1, e.2⟩
  have ofS2 : ∀ x z, (x, z) ∈ S2 → ∃ p ∈ Q2, b p = x ∧ p 2 = z := by
    intro x z h; rw [hS2, Finset.mem_image] at h
    obtain ⟨p, hp, e⟩ := h; simp only [Prod.mk.injEq] at e; exact ⟨p, hp, e.1, e.2⟩
  have pt1 : ∀ p ∈ Q1, p = oblPt O r1 r2 (a p) 0 (p 2) := fun p hp => by
    conv_lhs => rw [hy p (h1V hp), hb1 p hp]
  have pt2 : ∀ p ∈ Q2, p = oblPt O r1 r2 0 (b p) (p 2) := fun p hp => by
    conv_lhs => rw [hy p (h2V hp), ha2 p hp]
  -- chains
  have chains1 : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ m ca cz, ChainOKc (fun x z => (x, z) ∈ S1) (v 2) s m ca cz := by
    intro s hs
    apply exists_chainOKc S1 (v 2) (by rw [hS1, Finset.mem_image]; exact ⟨v, hv1, by rw [hav]⟩)
    · intro q hq hne
      obtain ⟨p, hp, e1, e2⟩ := ofS1 q.1 q.2 hq
      rw [← e1]; refine apos p hp (fun h => hne ?_)
      exact Prod.ext (by show q.1 = 0; rw [← e1, h, hav]) (by show q.2 = v 2; rw [← e2, h])
    · obtain ⟨p, hp, hpv⟩ := hne1
      refine ⟨(a p, p 2), Finset.mem_image_of_mem _ hp, fun h => ?_⟩
      have := congrArg Prod.fst h; simp only at this; linarith [apos p hp hpv]
    · intro q hq q' hq' q'' hq'' n1 n2 n3
      obtain ⟨p, hp, e1, e2⟩ := ofS1 q.1 q.2 hq
      obtain ⟨p', hp', e1', e2'⟩ := ofS1 q'.1 q'.2 hq'
      obtain ⟨p'', hp'', e1'', e2''⟩ := ofS1 q''.1 q''.2 hq''
      have d : ∀ {r r' : ℝ × ℝ} {u u' : ℝ³}, r ≠ r' → a u = r.1 → u 2 = r.2 → a u' = r'.1 →
          u' 2 = r'.2 → u ≠ u' := by
        intro r r' u u' h h1 h2 h1' h2' hu; apply h
        exact Prod.ext (by rw [← h1, ← h1', hu]) (by rw [← h2, ← h2', hu])
      have hne : (a p, p 2) ≠ (a p', p' 2) := by rw [e1, e2, e1', e2']; exact n1
      have := orient_ne_of_frame1' (O := O) (r1 := r1) (r2 := r2) (zi := p 2) (zj := p' 2) (zk := p'' 2)
        (ak := a p'') hne (by
          intro c; rw [← pt1 p hp, ← pt1 p' hp', ← pt1 p'' hp'']
          exact hcol p (h1V hp) p' (h1V hp') p'' (h1V hp'') (d n1 e1 e2 e1' e2')
            (d n2 e1 e2 e1'' e2'') (d n3 e1' e2' e1'' e2'') c)
      unfold orient2 at this; rwa [e1, e2, e1', e2', e1'', e2''] at this
    · exact hs
  have chains2 : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ m ca cz, ChainOKc (fun x z => (x, z) ∈ S2) (v 2) s m ca cz := by
    intro s hs
    apply exists_chainOKc S2 (v 2) (by rw [hS2, Finset.mem_image]; exact ⟨v, hv2, by rw [hbv]⟩)
    · intro q hq hne
      obtain ⟨p, hp, e1, e2⟩ := ofS2 q.1 q.2 hq
      rw [← e1]; refine bpos p hp (fun h => hne ?_)
      exact Prod.ext (by show q.1 = 0; rw [← e1, h, hbv]) (by show q.2 = v 2; rw [← e2, h])
    · obtain ⟨p, hp, hpv⟩ := hne2
      refine ⟨(b p, p 2), Finset.mem_image_of_mem _ hp, fun h => ?_⟩
      have := congrArg Prod.fst h; simp only at this; linarith [bpos p hp hpv]
    · intro q hq q' hq' q'' hq'' n1 n2 n3
      obtain ⟨p, hp, e1, e2⟩ := ofS2 q.1 q.2 hq
      obtain ⟨p', hp', e1', e2'⟩ := ofS2 q'.1 q'.2 hq'
      obtain ⟨p'', hp'', e1'', e2''⟩ := ofS2 q''.1 q''.2 hq''
      have d : ∀ {r r' : ℝ × ℝ} {u u' : ℝ³}, r ≠ r' → b u = r.1 → u 2 = r.2 → b u' = r'.1 →
          u' 2 = r'.2 → u ≠ u' := by
        intro r r' u u' h h1 h2 h1' h2' hu; apply h
        exact Prod.ext (by rw [← h1, ← h1', hu]) (by rw [← h2, ← h2', hu])
      have hne : (b p, p 2) ≠ (b p', p' 2) := by rw [e1, e2, e1', e2']; exact n1
      have := orient_ne_of_frame2' (O := O) (r1 := r1) (r2 := r2) (zi := p 2) (zj := p' 2) (zk := p'' 2)
        (bk := b p'') hne (by
          intro c; rw [← pt2 p hp, ← pt2 p' hp', ← pt2 p'' hp'']
          exact hcol p (h2V hp) p' (h2V hp') p'' (h2V hp'') (d n1 e1 e2 e1' e2')
            (d n2 e1 e2 e1'' e2'') (d n3 e1' e2' e1'' e2'') c)
      unfold orient2 at this; rwa [e1, e2, e1', e2', e1'', e2''] at this
    · exact hs
  have hxav : xa ≠ v := by
    intro e; subst e
    obtain ⟨p, hp, hpv⟩ := hne1
    have := hamax p hp; linarith [apos p hp hpv]
  have hxbv : xb ≠ v := by
    intro e; subst e
    obtain ⟨p, hp, hpv⟩ := hne2
    have := hbmax p hp; linarith [bpos p hp hpv]
  have hA := apos xa hxa hxav
  have hB := bpos xb hxb hxbv
  have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨m, ca, cz, C1⟩ := chains1 s hs
  obtain ⟨n, cb, dz, C2⟩ := chains2 (-s) hns
  -- the far ends of the chains are `xa`, `xb`
  have fa : ca m = a xa ∧ cz m = xa 2 := by
    obtain ⟨p, hp, e1, e2⟩ := ofS1 _ _ (C1.mem m le_rfl)
    by_contra hne
    rcases C1.far (a xa) (xa 2) (Finset.mem_image_of_mem _ hxa) (fun h => hne ⟨h.1.symm, h.2.symm⟩)
      with h | ⟨h1, h2⟩
    · have := hamax p hp; linarith
    · have hpx : p ≠ xa := fun e => hne ⟨by rw [← e1, e], by rw [← e2, e]⟩
      have := htopa p hp (by rw [e1, h1]) hpx
      rw [e2] at this; linarith
  have fb : cb n = b xb ∧ dz n = xb 2 := by
    obtain ⟨q, hq, e1, e2⟩ := ofS2 _ _ (C2.mem n le_rfl)
    by_contra hne
    rcases C2.far (b xb) (xb 2) (Finset.mem_image_of_mem (fun p => (b p, p 2)) hxb)
      (fun h => hne ⟨h.1.symm, h.2.symm⟩) with h | ⟨h1, h2⟩
    · have := hbmax q hq; linarith
    · have hqx : q ≠ xb := fun e => hne ⟨by rw [← e1, e], by rw [← e2, e]⟩
      have := hbotb q hq (by rw [e1, h1]) hqx
      rw [e2] at this; linarith
  -- the tilt ratio
  obtain ⟨α, β, hα, hβ, hsg⟩ := exists_tilt_sign (A := ca m) (B := cb n) C1.far_pos C2.far_pos hσ
  refine vertex_core_parc O r1 r2 hρ (fun x z => (x, z) ∈ S1) (fun x z => (x, z) ∈ S2) s hs C1 C2
    (by rw [fa.2, fb.2]; exact hAB) hα hβ ?_ ?_ ?_ ?_ ?_ ?_ V ?_ ?_ ?_
  · intro z hz hne
    obtain ⟨p, hp, e1, e2⟩ := ofS1 _ _ hz
    have hpx : p ≠ xa := fun e => hne (by rw [← e2, e, fa.2])
    have := hc1 ⟨p, hp, by rw [e1, fa.1], hpx⟩
    subst this; linarith
  · intro z hz hne
    obtain ⟨q, hq, e1, e2⟩ := ofS2 _ _ hz
    have hqx : q ≠ xb := fun e => hne (by rw [← e2, e, fb.2])
    have := hc2 ⟨q, hq, by rw [e1, fb.1], hqx⟩
    subst this; linarith
  · intro z h
    obtain ⟨p, hp, e1, e2⟩ := ofS1 0 z h
    by_cases hpv : p = v
    · rw [← e2, hpv]
    · linarith [apos p hp hpv]
  · intro z h
    obtain ⟨p, hp, e1, e2⟩ := ofS2 0 z h
    by_cases hpv : p = v
    · rw [← e2, hpv]
    · linarith [bpos p hp hpv]
  · intro x z h
    obtain ⟨p, hp, e1, e2⟩ := ofS1 x z h
    by_cases hpv : p = v
    · rw [← e1, hpv, hav]
    · rw [← e1]; exact (apos p hp hpv).le
  · intro x z h
    obtain ⟨p, hp, e1, e2⟩ := ofS2 x z h
    by_cases hpv : p = v
    · rw [← e1, hpv, hbv]
    · rw [← e1]; exact (bpos p hp hpv).le
  · intro x z h
    obtain ⟨p, hp, e1, e2⟩ := ofS1 x z h
    rw [← e1, ← e2, ← pt1 p hp]; exact h1V hp
  · intro x z h
    obtain ⟨p, hp, e1, e2⟩ := ofS2 x z h
    rw [← e1, ← e2, ← pt2 p hp]; exact h2V hp
  · intro y hy'
    refine ⟨a y, b y, y 2, hy y hy', ?_⟩
    by_cases h1 : y ∈ Q1
    · exact Or.inl ⟨hb1 y h1, Finset.mem_image_of_mem _ h1⟩
    by_cases h2 : y ∈ Q2
    · exact Or.inr (Or.inl ⟨ha2 y h2, Finset.mem_image_of_mem (fun p => (b p, p 2)) h2⟩)
    have ha := ha2' y hy' h2
    have hb := hb1' y hy' h1
    rw [fa.1, fa.2, fb.1, fb.2]
    rcases hin y hy' h1 h2 with hlt | ⟨heq, hside⟩
    · refine Or.inr (Or.inr (Or.inl ⟨ha, hb, ?_⟩))
      rw [div_add_div _ _ hA.ne' hB.ne', div_lt_one (mul_pos hA hB)] at hlt
      linarith
    · refine Or.inr (Or.inr (Or.inr ⟨ha, hb, ?_, ?_⟩))
      · rw [div_add_div _ _ hA.ne' hB.ne', div_eq_one_iff_eq (mul_pos hA hB).ne'] at heq
        linarith
      · rw [fa.1, fb.1] at hsg
        exact chord_sign hσ hsg hside


end Minimality

end
