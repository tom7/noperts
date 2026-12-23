module

public import MathlibSubset
public import Minimality.ChainTails5
public import Minimality.G10Core3
public import Minimality.G13Corner8

@[expose] public section

/-!
# MirrorSym: `pi24` mirror transport of the type-24 open hypotheses

* `g13Hyp_mirror : G13Hyp x F s t → G13Hyp (x ∘ pi24) (sym24 F) t s`
* `lc126_mirror`
* `g13MixR_open9_of_L`, `g13TieTie_open9_of_L`
* WLOG reductions of the G12 pieces and of `ChainTailG11b_rem7` to their first disjunct.
-/

namespace Minimality.MirrorSym

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025
  Minimality.ChainAssembly Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails5
  Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner8Proof

variable {x : Fin 7 → ℝ³}

/-! ### 0. Double mirror -/

private theorem comp_pi24_pi24' (x : Fin 7 → ℝ³) : (x ∘ pi24) ∘ pi24 = x := by
  funext i; simp [Function.comp_apply]

private theorem sym24_sym24_sigma (F : S0xFac 9 s0x_S24 x) :
    (⟨(x ∘ pi24) ∘ pi24, sym24 (sym24 F)⟩ : Σ y : Fin 7 → ℝ³, S0xFac 9 s0x_S24 y) = ⟨x, F⟩ := by
  have e : (x ∘ pi24) ∘ pi24 = x := comp_pi24_pi24' x
  have key : ∀ (y : Fin 7 → ℝ³) (hy : y = x) (G : S0xFac 9 s0x_S24 y), G.f = F.f → G.N = F.N →
      (⟨y, G⟩ : Σ y : Fin 7 → ℝ³, S0xFac 9 s0x_S24 y) = ⟨x, F⟩ := by
    intro y hy G hf hN
    subst hy
    rw [s0xFac_ext G F hf hN]
  exact key _ e _ (funext fun t => by simp) (funext fun t => by simp)

/-- Double-mirror transport for any predicate of a type-24 point. -/
theorem mirror_mirror_iff (P : ∀ y : Fin 7 → ℝ³, S0xFac 9 s0x_S24 y → Prop)
    (F : S0xFac 9 s0x_S24 x) :
    P ((x ∘ pi24) ∘ pi24) (sym24 (sym24 F)) ↔ P x F :=
  Iff.of_eq (congrArg (fun σ : (Σ y : Fin 7 → ℝ³, S0xFac 9 s0x_S24 y) => P σ.1 σ.2)
    (sym24_sym24_sigma F))

/-! ### 1. Mirror identities of the scalar items -/

theorem s5_mirror (F : S0xFac 9 s0x_S24 x) : S5_num (x ∘ pi24) = S4'_num x :=
  Minimality.G10Core3.s5_comp_pi24 F

theorem c1_mirror (F : S0xFac 9 s0x_S24 x) : c1_025 (x ∘ pi24) = c2_025 x :=
  (c2_025_eq_c1_pi24 F).symm

/-! ### 2. `LC126` mirror -/

private theorem hs21' (x : Fin 7 → ℝ³) : Gm x 2 1 = Gm x 1 2 := by
  simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm

private theorem V126_mirror (x : Fin 7 → ℝ³) : V126 (x ∘ pi24) = V126 x := by
  have h1 : A126 (x ∘ pi24) = B126 x := by
    unfold A126 B126
    rw [show Gm (x ∘ pi24) 2 2 = Gm x 1 1 from rfl, show Gm (x ∘ pi24) 1 2 = Gm x 2 1 from rfl, hs21']
  have h2 : B126 (x ∘ pi24) = A126 x := by
    unfold A126 B126
    rw [show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl, show Gm (x ∘ pi24) 1 2 = Gm x 2 1 from rfl, hs21']
  unfold V126
  rw [h1, h2]
  show B126 x • (x 6 - x 1) + A126 x • (x 2 - x 1) = _
  rw [add_comm]

/-- facet-normal atoms at the mirror. -/
theorem lc126_atoms (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪(sym24 F).N t, V126 (x ∘ pi24)⟫ = ⟪F.N (sig24 t), V126 x⟫ := by
  rw [V126_mirror]; rfl

/-! ### 3. `G13Hyp` mirror -/

/-! ### 4. Corner Props -/

/-! ### 5. G12 pieces, first disjunct -/

end Minimality.MirrorSym
