module

public import Minimality.G13Corner9
public import Minimality.G10Core5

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
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails5 Minimality.ChainTails6
  Minimality.ChainTails7 Minimality.ChainTails8 Minimality.ChainTails9 Minimality.ChainTails10 Minimality.ChainTails12
  Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner8Proof Minimality.G13Corner9Proof

variable {x : Fin 7 → ℝ³}

/-! ### 0. Double mirror -/

theorem comp_pi24_pi24' (x : Fin 7 → ℝ³) : (x ∘ pi24) ∘ pi24 = x := by
  funext i; simp [Function.comp_apply]

theorem sym24_sym24_sigma (F : S0xFac 9 s0x_S24 x) :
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

theorem s4p_mirror (F : S0xFac 9 s0x_S24 x) : S4'_num (x ∘ pi24) = S5_num x := by
  have h := Minimality.G10Core3.s5_comp_pi24 (sym24 F)
  rw [comp_pi24_pi24'] at h
  exact h.symm

theorem s3_mirror (F : S0xFac 9 s0x_S24 x) : S3''_num (x ∘ pi24) = S3''_num x := by
  obtain ⟨h30, h31, h32⟩ := Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  dsimp only [S3''_num]
  rw [h30, h31, h32, show Gm (x ∘ pi24) 0 1 = Gm x 0 2 from rfl,
    show Gm (x ∘ pi24) 0 2 = Gm x 0 1 from rfl, show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl,
    show Gm (x ∘ pi24) 2 2 = Gm x 1 1 from rfl, show Gm (x ∘ pi24) 1 2 = Gm x 2 1 from rfl, hs21]
  ring

theorem c1_mirror (F : S0xFac 9 s0x_S24 x) : c1_025 (x ∘ pi24) = c2_025 x :=
  (c2_025_eq_c1_pi24 F).symm

theorem c2_mirror (F : S0xFac 9 s0x_S24 x) : c2_025 (x ∘ pi24) = c1_025 x := by
  have h := c2_025_eq_c1_pi24 (sym24 F)
  rw [comp_pi24_pi24'] at h
  exact h

theorem yf_mirror_ineq (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 4 1 * Yf (x ∘ pi24) 5 2 <
      (Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 2 - 1) * (Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1) ↔
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) := by
  obtain ⟨a0, a1, a2⟩ := Minimality.G13Q.yf_pi24_swapQ F 4 5 rfl
  obtain ⟨b0, b1, b2⟩ := Minimality.G13Q.yf_pi24_swapQ F 5 4 rfl
  rw [a0, a1, a2, b0, b1, b2]
  constructor <;> intro h <;> linarith

/-! ### 2. `LC126` mirror -/

theorem alt_rot {a b c d : ℝ} (h : AltQuad126 a b c d) : AltQuad126 b c d a := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h2, h3, h4, h1⟩
  · exact Or.inl ⟨h2, h3, h4, h1⟩

theorem alt_rev {a b c d : ℝ} (h : AltQuad126 a b c d) : AltQuad126 a d c b := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h4, h3, h2, h1⟩
  · exact Or.inr ⟨h4, h3, h2, h1⟩

theorem hs21' (x : Fin 7 → ℝ³) : Gm x 2 1 = Gm x 1 2 := by
  simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm

theorem V126_mirror (x : Fin 7 → ℝ³) : V126 (x ∘ pi24) = V126 x := by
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

theorem M00_mirror (x : Fin 7 → ℝ³) : M00_126 (x ∘ pi24) = M00_126 x := by
  unfold M00_126
  rw [show Gm (x ∘ pi24) 2 2 = Gm x 1 1 from rfl, show Gm (x ∘ pi24) 1 2 = Gm x 2 1 from rfl,
    show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl, hs21']
  ring

theorem h126_mirror (x : Fin 7 → ℝ³) (i : Fin 7) : h126 (x ∘ pi24) i = h126 x (pi24 i) := by
  unfold h126
  rw [V126_mirror, M00_mirror]
  rfl

theorem h126_two_six (x : Fin 7 → ℝ³) : h126 x 2 = h126 x 6 := by
  have e2 : ⟪x 2 - x 1, V126 x⟫ = M00_126 x := by
    unfold V126 A126 B126 M00_126
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    simp only [Gm, frameGram, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
    ring
  have e6 : ⟪x 6 - x 1, V126 x⟫ = M00_126 x := by
    unfold V126 A126 B126 M00_126
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    simp only [Gm, frameGram, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
    rw [real_inner_comm (x 2 - x 1) (x 6 - x 1)]
    ring
  unfold h126
  rw [e2, e6]


/-- facet-normal atoms at the mirror. -/
theorem lc126_atoms (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪(sym24 F).N t, V126 (x ∘ pi24)⟫ = ⟪F.N (sig24 t), V126 x⟫ := by
  rw [V126_mirror]; rfl

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **`LC126` is mirror invariant**: `(LC126Fail ∨ LC126Tie)` at `x` gives it at the mirror. -/
theorem lc126_mirror (F : S0xFac 9 s0x_S24 x)
    (h : LC126Fail x F ∨ LC126Tie x F) :
    LC126Fail (x ∘ pi24) (sym24 F) ∨ LC126Tie (x ∘ pi24) (sym24 F) := by
  have n2 : ⟪(sym24 F).N 2, V126 (x ∘ pi24)⟫ = ⟪F.N 4, V126 x⟫ := lc126_atoms F 2
  have n3 : ⟪(sym24 F).N 3, V126 (x ∘ pi24)⟫ = ⟪F.N 3, V126 x⟫ := lc126_atoms F 3
  have n4 : ⟪(sym24 F).N 4, V126 (x ∘ pi24)⟫ = ⟪F.N 2, V126 x⟫ := lc126_atoms F 4
  have n6 : ⟪(sym24 F).N 6, V126 (x ∘ pi24)⟫ = ⟪F.N 8, V126 x⟫ := lc126_atoms F 6
  have n8 : ⟪(sym24 F).N 8, V126 (x ∘ pi24)⟫ = ⟪F.N 6, V126 x⟫ := lc126_atoms F 8
  have k0 : h126 (x ∘ pi24) 0 = h126 x 0 := h126_mirror x 0
  have k3 : h126 (x ∘ pi24) 3 = h126 x 3 := h126_mirror x 3
  have k4 : h126 (x ∘ pi24) 4 = h126 x 5 := h126_mirror x 4
  have k5 : h126 (x ∘ pi24) 5 = h126 x 4 := h126_mirror x 5
  have k6 : h126 (x ∘ pi24) 6 = h126 x 6 := (h126_mirror x 6).trans (h126_two_six x)
  rcases h with hF | hT
  · left
    simp only [LC126Fail, n2, n3, n4, n6, n8, k0, k3, k4, k5, k6] at hF ⊢
    rcases hF with ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ |
      ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ |
      ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ |
      ⟨a1, a2, a3, a4, a5, a6⟩
    · exact Or.inl ⟨a3, a2, a1, a5, a4, alt_rev a6⟩
    · exact Or.inr (Or.inl ⟨a3, a2, a1, a5, a4, alt_rev a6⟩)
    · -- #9 -> #10'
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a3, a2, a1, a5, a4, alt_rev a6⟩)))
    · -- #10 -> #9'
      exact Or.inr (Or.inr (Or.inl ⟨a3, a2, a1, a5, a4, alt_rev a6⟩))
    · -- #11 -> #12'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a3, a2, a1, a5, a4, alt_rev a6⟩)))))
    · -- #12 -> #11'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a3, a2, a1, a5, a4, alt_rev a6⟩))))
    · -- #13 -> #14'
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a3, a2, a1, a5, a4, ?_⟩)))))))
      rcases a6 with b | b | b | b | b <;>
      first
        | exact Or.inl (b)
        | exact Or.inl (alt_rot b)
        | exact Or.inl (alt_rot (alt_rot b))
        | exact Or.inl (alt_rot (alt_rot (alt_rot b)))
        | exact Or.inl (alt_rev b)
        | exact Or.inl (alt_rot (alt_rev b))
        | exact Or.inl (alt_rot (alt_rot (alt_rev b)))
        | exact Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inl (b))
        | exact Or.inr (Or.inl (alt_rot b))
        | exact Or.inr (Or.inl (alt_rot (alt_rot b)))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b))))
        | exact Or.inr (Or.inl (alt_rev b))
        | exact Or.inr (Or.inl (alt_rot (alt_rev b)))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inl (b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inl (alt_rev b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rot b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rot (alt_rev b)))))))
    · -- #14 -> #13'
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a3, a2, a1, a5, a4, ?_⟩))))))
      rcases a6 with b | b | b | b | b <;>
      first
        | exact Or.inl (b)
        | exact Or.inl (alt_rot b)
        | exact Or.inl (alt_rot (alt_rot b))
        | exact Or.inl (alt_rot (alt_rot (alt_rot b)))
        | exact Or.inl (alt_rev b)
        | exact Or.inl (alt_rot (alt_rev b))
        | exact Or.inl (alt_rot (alt_rot (alt_rev b)))
        | exact Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inl (b))
        | exact Or.inr (Or.inl (alt_rot b))
        | exact Or.inr (Or.inl (alt_rot (alt_rot b)))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b))))
        | exact Or.inr (Or.inl (alt_rev b))
        | exact Or.inr (Or.inl (alt_rot (alt_rev b)))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inl (b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inl (alt_rev b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rot b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rot (alt_rev b)))))))
    · -- #15 -> #16'
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨a3, a2, a1, a5, a4, ?_⟩))))))))
      rcases a6 with b | b | b | b | b <;>
      first
        | exact Or.inl (b)
        | exact Or.inl (alt_rot b)
        | exact Or.inl (alt_rot (alt_rot b))
        | exact Or.inl (alt_rot (alt_rot (alt_rot b)))
        | exact Or.inl (alt_rev b)
        | exact Or.inl (alt_rot (alt_rev b))
        | exact Or.inl (alt_rot (alt_rot (alt_rev b)))
        | exact Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inl (b))
        | exact Or.inr (Or.inl (alt_rot b))
        | exact Or.inr (Or.inl (alt_rot (alt_rot b)))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b))))
        | exact Or.inr (Or.inl (alt_rev b))
        | exact Or.inr (Or.inl (alt_rot (alt_rev b)))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inl (b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inl (alt_rev b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rot b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rot (alt_rev b)))))))
    · -- #16 -> #15'
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a3, a2, a1, a5, a4, ?_⟩)))))))) 
      rcases a6 with b | b | b | b | b <;>
      first
        | exact Or.inl (b)
        | exact Or.inl (alt_rot b)
        | exact Or.inl (alt_rot (alt_rot b))
        | exact Or.inl (alt_rot (alt_rot (alt_rot b)))
        | exact Or.inl (alt_rev b)
        | exact Or.inl (alt_rot (alt_rev b))
        | exact Or.inl (alt_rot (alt_rot (alt_rev b)))
        | exact Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inl (b))
        | exact Or.inr (Or.inl (alt_rot b))
        | exact Or.inr (Or.inl (alt_rot (alt_rot b)))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b))))
        | exact Or.inr (Or.inl (alt_rev b))
        | exact Or.inr (Or.inl (alt_rot (alt_rev b)))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inl (b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inl (alt_rev b)))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (alt_rot (alt_rot (alt_rot (alt_rev b)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rot b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rev b))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rev b)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rev b))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (alt_rot (alt_rot (alt_rot (alt_rev b)))))))
  · right
    let τ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 5, 4, 6]
    have hτ : ∀ a ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)),
        τ a ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)) ∧ h126 (x ∘ pi24) (τ a) = h126 x a := by
      intro a ha
      have h26 := h126_two_six x
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by rw [h126_mirror]; rfl⟩
      · exact ⟨by decide, by rw [h126_mirror]; rfl⟩
      · exact ⟨by decide, by rw [h126_mirror]; rfl⟩
      · exact ⟨by decide, by rw [h126_mirror]; rfl⟩
      · exact ⟨by decide, by rw [h126_mirror]; exact h26⟩
    have hinj : Function.Injective τ := by decide
    unfold LC126Tie at hT ⊢
    rw [n2, n3, n4, n6, n8]
    rcases hT with e | e | e | e | e | ⟨a, ha, b, hb, hne, hab⟩
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨τ a, (hτ a ha).1, τ b, (hτ b hb).1,
        fun h => hne (hinj h), ?_⟩))))
      rw [(hτ a ha).2, (hτ b hb).2]; exact hab

/-! ### 3. `G13Hyp` mirror -/

theorem g13Hyp_mirror {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hh : G13Hyp x F s t) :
    G13Hyp (x ∘ pi24) (sym24 F) t s := by
  obtain ⟨hCR, hFC, hS, hY, c5, c4, c45, hS3, hbox, h012, h012', h126⟩ := hh
  have hR : ¬ IsRupert (univ.image x) := fun h => hCR.2.2.2.2.2.2.2 (Or.inl h)
  have e5 := s5_mirror F
  have e4 := s4p_mirror F
  have e3 := s3_mirror F
  refine ⟨coreRest_mirror hCR hR, Minimality.TailMirror.not_facetCellF_sym (sym24 F) hFC, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, lc126_mirror F h126⟩
  · rw [e5, e4, e3]
    rcases hS with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact (yf_mirror_ineq F).2 hY
  · rw [e5]; exact c4
  · rw [e4, comp_pi24_pi24']; exact c5
  · rw [e5, e4, c1_mirror F, c2_mirror F]
    intro h
    exact ⟨(c45 ⟨h.2, h.1⟩).2, (c45 ⟨h.2, h.1⟩).1⟩
  · rw [e5, e4, e3]; exact fun h => hS3 ⟨h.2, h.1⟩
  · rcases hbox with d1 | d2 | d3 | d4
    · refine Or.inr (Or.inl ?_)
      rw [← Minimality.G10Core3.s5_comp_pi24 (sym24 F)]
      exact (mirror_mirror_iff (fun y G => BoxL3 y G ∧ ⟪G.N 7, V012 y⟫ < 0 ∧
        ((0 ≤ S5_num y ∧ H3_num y < H4_num y ∧ H4_num y < 0) → 1 < s)) F).2 d1
    · refine Or.inl ?_
      rw [e5]; exact d2
    · refine Or.inr (Or.inr (Or.inr ?_))
      exact (mirror_mirror_iff (fun y G => BoxL1b y G ∧ (H3_num y ≤ 0 ∨ H4_num y ≤ 0)) F).2 d3
    · exact Or.inr (Or.inr (Or.inl d4))
  · exact h012'
  · exact (mirror_mirror_iff (fun y G => LC012Fail y G ∨ LC012Tie y G) F).2 h012


/-! ### 4. Corner Props -/

theorem mm_inner (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (f : (Fin 7 → ℝ³) → ℝ³) (R : ℝ → Prop) :
    R ⟪(sym24 (sym24 F)).N k, f ((x ∘ pi24) ∘ pi24)⟫ ↔ R ⟪F.N k, f x⟫ :=
  mirror_mirror_iff (fun y G => R ⟪G.N k, f y⟫) F

theorem hR_of_hyp {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CoreRestDomain x F s t) :
    ¬ IsRupert (univ.image x) := fun h' => h.2.2.2.2.2.2.2 (Or.inl h')

/-- **Mixed corner (right)** from the left one, by mirror. -/
theorem g13MixR_open9_of_L (hM : G13MixL_open9) : G13MixR_open9 := by
  intro x F s t hh hb hH ht hc hL
  exact hM (x ∘ pi24) (sym24 F) t s (g13Hyp_mirror hh) hb hH ht hc
    ((mirror_mirror_iff (fun y G => BoxL1a y G) F).2 hL)

/-- Tie-tie corner, left disjunct only. -/
def G13TieTie_open9_L : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → BoxR1b x F → B1LCorner8 x F → B1LCorner8 (x ∘ pi24) (sym24 F) →
    ((H3_num x ≤ 0 ∨ H4_num x ≤ 0) ∧ LC012Tie x F) → False

theorem g13TieTie_open9_of_L (hT : G13TieTie_open9_L) : G13TieTie_open9 := by
  intro x F s t hh hbL hbR hcL hcR hd
  rcases hd with hd | hd
  · exact hT x F s t hh hbL hbR hcL hcR hd
  · exact hT (x ∘ pi24) (sym24 F) t s (g13Hyp_mirror hh) hbR
      ((mirror_mirror_iff (fun y G => BoxL1b y G) F).2 hbL) hcR
      ((mirror_mirror_iff (fun y G => B1LCorner8 y G) F).2 hcL) hd

theorem g13_leaf2_of_L (hG12 : ChainTailG12) (hML : G13MixL_open9) (hT : G13TieTie_open9_L) :
    ChainTailG13_leaf2 :=
  chainTailG13_leaf2_of_props13 hG12 hML (g13MixR_open9_of_L hML) (g13TieTie_open9_of_L hT)

/-! ### 5. G12 pieces, first disjunct -/

def ChainTailG12_12a_rem6L : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    (BoxL1 x F ∧ BoxR2 x F ∧
      (LC012Tie x F ∨ (0 < ⟪F.N 3, V012 x⟫ ∧ 0 < ⟪F.N 8, V012 x⟫)) ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
       LC025Tie (x ∘ pi24) (sym24 F) ∨
       (⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0 ∧ 0 < ⟪F.N 4, V126 x⟫ ∧
        ⟪F.N 2, V126 x⟫ ≤ 0 ∧ 0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
        0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
        ((Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) ∧
          A025 x < delta012 x) → ⟪F.N 7, V025 x⟫ < 0)))) → False

def ChainTailG12_12b_rem4L : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    (BoxL1 x F ∧ BoxR2 x F ∧
      (LC012Tie x F ∨ (0 < ⟪F.N 3, V012 x⟫ ∧ 0 < ⟪F.N 8, V012 x⟫)) ∧
      0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
      0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ((0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∧ A025 (x ∘ pi24) < delta012 (x ∘ pi24)) ∨
       (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
        ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
         (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
         LC025Tie (x ∘ pi24) (sym24 F))))) → False

def ChainTailG11b_rem7L : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC012Tie x F ∨ LC012BoxL2Fail x F) →
    (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    (0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (LC025Tie x F ∨ (0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ LC025Down7Fail x F)) ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       LC025Tie x F)) → False

theorem g12a_of_L (hL : ChainTailG12_12a_rem6L) : ChainTailG12_12a_rem6 := by
  intro x F s t hCR hFC h012 h012' h126 hd
  rcases hd with d1 | ⟨bl2, br1, hr3, hr4, hr5, hr6⟩
  · exact hL x F s t hCR hFC h012 h012' h126 d1
  · have hCRm := coreRest_mirror hCR (hR_of_hyp hCR)
    refine hL (x ∘ pi24) (sym24 F) t s hCRm
      (Minimality.TailMirror.not_facetCellF_sym (sym24 F) hFC) h012'
      ((mirror_mirror_iff (fun y G => LC012Fail y G ∨ LC012Tie y G) F).2 h012)
      (lc126_mirror F h126) ⟨br1, (mirror_mirror_iff (fun y G => BoxL2 y G) F).2 bl2, hr3,
        (mm_inner F 7 V025 (fun r => r < 0)).2 hr4, (mm_inner F 1 V025 (fun r => 0 < r)).2 hr5, ?_⟩
    rcases hr6 with ⟨c, d⟩ | ⟨c, d⟩ | e | ⟨a1, a2, a3, a4, a5, a6, a7⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [comp_pi24_pi24']; exact c
      · rw [s4p_mirror F]; exact d
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [comp_pi24_pi24']; exact c
      · rw [s5_mirror F]; exact d
    · exact Or.inr (Or.inr (Or.inl ((mirror_mirror_iff (fun y G => LC025Tie y G) F).2 e)))
    · refine Or.inr (Or.inr (Or.inr ⟨(mm_inner F 5 V025 (fun r => r ≤ 0)).2 a1, ?_, ?_, a4, a5,
        (mm_inner F 1 V025 (fun r => 0 < r)).2 a6, fun hh => a7 ⟨(yf_mirror_ineq F).1 hh.1, hh.2⟩⟩))
      · rw [lc126_atoms F 4]; exact a2
      · rw [lc126_atoms F 2]; exact a3

theorem g12b_of_L (hL : ChainTailG12_12b_rem4L) : ChainTailG12_12b_rem4 := by
  intro x F s t hCR hFC h012 h012' h126 hd
  rcases hd with d1 | ⟨bl2, br1, hr3, hr4, hr5, hr6⟩
  · exact hL x F s t hCR hFC h012 h012' h126 d1
  · have hCRm := coreRest_mirror hCR (hR_of_hyp hCR)
    refine hL (x ∘ pi24) (sym24 F) t s hCRm
      (Minimality.TailMirror.not_facetCellF_sym (sym24 F) hFC) h012'
      ((mirror_mirror_iff (fun y G => LC012Fail y G ∨ LC012Tie y G) F).2 h012)
      (lc126_mirror F h126) ⟨br1, (mirror_mirror_iff (fun y G => BoxL2 y G) F).2 bl2, hr3,
        (mm_inner F 1 V025 (fun r => 0 < r)).2 hr4, (mm_inner F 5 V025 (fun r => 0 < r)).2 hr5, ?_⟩
    rcases hr6 with ⟨c, d⟩ | ⟨c, e⟩
    · exact Or.inl ((mirror_mirror_iff (fun y G => 0 ≤ ⟪G.N 7, V025 y⟫ ∧ A025 y < delta012 y) F).2
        ⟨c, d⟩)
    · refine Or.inr ⟨(mm_inner F 7 V025 (fun r => r < 0)).2 c, ?_⟩
      rcases e with ⟨c1, d1⟩ | ⟨c1, d1⟩ | e1
      · refine Or.inl ⟨?_, ?_⟩
        · rw [comp_pi24_pi24']; exact c1
        · rw [s4p_mirror F]; exact d1
      · refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [comp_pi24_pi24']; exact c1
        · rw [s5_mirror F]; exact d1
      · exact Or.inr (Or.inr ((mirror_mirror_iff (fun y G => LC025Tie y G) F).2 e1))

theorem g11b_of_L (hL : ChainTailG11b_rem7L) : ChainTailG11b_rem7 := by
  intro x F s t hCR hFC bl2 br2 h012 h012' h126 h7 hY h5 hd
  rcases hd with A | B
  · exact hL x F s t hCR hFC bl2 br2 h012 h012' h126 h7 hY h5 A
  · have hCRm := coreRest_mirror hCR (hR_of_hyp hCR)
    refine hL (x ∘ pi24) (sym24 F) t s hCRm
      (Minimality.TailMirror.not_facetCellF_sym (sym24 F) hFC) br2
      ((mirror_mirror_iff (fun y G => BoxL2 y G) F).2 bl2) h012'
      ((mirror_mirror_iff (fun y G => LC012Tie y G ∨ LC012BoxL2Fail y G) F).2 h012)
      (lc126_mirror F h126) ?_ ((yf_mirror_ineq F).2 hY) ?_ ?_
    · rcases h7 with h | h
      · exact Or.inr ((mm_inner F 7 V025 (fun r => r < 0)).2 h)
      · exact Or.inl h
    · rcases h5 with h | h
      · exact Or.inr ((mm_inner F 5 V025 (fun r => 0 < r)).2 h)
      · exact Or.inl h
    · obtain ⟨b1, b2, b3, b4, b5⟩ := B
      refine ⟨b1, b2, b3, b4, ?_⟩
      rcases b5 with ⟨c, d, e⟩ | ⟨c, d, e⟩ | e
      · refine Or.inl ⟨c, ?_, e⟩
        rw [s5_mirror F]; exact d
      · refine Or.inr (Or.inl ⟨c, ?_, ?_⟩)
        · rw [s4p_mirror F]; exact d
        · exact (mirror_mirror_iff (fun y G => LC012Tie y G ∨ LC012BoxL2Fail_noM12 y G) F).2 e
      · exact Or.inr (Or.inr e)

end Minimality.MirrorSym
