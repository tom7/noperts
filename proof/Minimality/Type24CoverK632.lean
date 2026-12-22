module

public import Minimality.Type24CoverK632Cert
public import Minimality.Type24CoverLeaves
public import Minimality.Type24EdgeInstLex

/-!
# Type24CoverK632

Second closed per-shape OB1 cover theorem: at the type-24 tie core shape
`k00632_r0.02_13_Fm0m1m_0`, every solid `x` whose corner frame `(1, 0, 2, 6)` has frame
coordinates `Yd` (of `Type24CoverK632Cert`) and nonpositive off-diagonal frame Gram entries
(OB1) is Rupert (`k632_rupert`).

Pieces:
* `Minimality.CoverCell.ob1_frame_cover_lex` (`Type24CoverCell`),
* three lex edge-view leaves via `edgeInst_splitAny_lex` (`25346/34/2-@05-1-` padded to 3 levels,
  `04625/62/5+@05-3-1+`, `04625/50/2-@05+4+6-`),
* 16 pivot triples (`pivLeaf_poly` + `decide +kernel` on `ℚ`),
* `K632.hcert` (`Type24CoverK632Cert`, all 4,096 `(e, dd)` obligations),
* joint satisfiability at `x0 = toLp (Yd i)` (`k632_hyps`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CornerEQ Minimality.CoverOB1
  Minimality.CoverCell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell

namespace Minimality.CoverOB1.K632

/-! ### Lex helpers -/

private theorem lexPos3_of_lexPosL3 {a b c : ℝ} (h : LexPosL ![a, b, c]) : LexPos3 a b c := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact tf_lex3 (Or.inl hlpos)
  · exact tf_lex3 (Or.inr (Or.inl ⟨by simpa using hl0 0 (by decide), hlpos⟩))
  · exact tf_lex3 (Or.inr (Or.inr ⟨by simpa using hl0 0 (by decide),
      by simpa using hl0 1 (by decide), hlpos⟩))

private theorem lexPos3_of_lexPosL2_pad {a b : ℝ} (h : LexPosL ![a, b, (0 : ℝ)]) : LexPos3 a b 0 :=
  lexPos3_of_lexPosL3 h

private theorem lexRow_of_pairG {x : Fin 7 → ℝ³} (v p q r : Fin 7) (hE : (frameE x v p q r).det ≠ 0)
    (s0 s1 s2 : ℝ) (jv cc a' b' c' vv : Fin 7)
    (h : LexPosL (fun l : Fin 3 => pairG (frameGram x v p q r)
      (symOuter (fun k => (![s0, s1, s2] l) * (frameY x v p q r jv k - frameY x v p q r cc k))
                (fun k => frameY x v p q r (![a', b', c'] l) k - frameY x v p q r vv k)))) :
    LexPos3 (s0 * ⟪x jv - x cc, x a' - x vv⟫)
            (s1 * ⟪x jv - x cc, x b' - x vv⟫)
            (s2 * ⟪x jv - x cc, x c' - x vv⟫) := by
  have h0 : pairG (frameGram x v p q r)
      (symOuter (fun k => s0 * (frameY x v p q r jv k - frameY x v p q r cc k))
                (fun k => frameY x v p q r a' k - frameY x v p q r vv k)) =
      s0 * ⟪x jv - x cc, x a' - x vv⟫ := by
    rw [pairG_symOuter _ (frameGram_symm x v p q r)]
    have he := inner_frameGram x v p q r hE jv cc a' vv
    simp only [pairG, outerM, Fin.sum_univ_three, Pi.sub_apply] at he ⊢
    rw [he]
    ring
  have h1 : pairG (frameGram x v p q r)
      (symOuter (fun k => s1 * (frameY x v p q r jv k - frameY x v p q r cc k))
                (fun k => frameY x v p q r b' k - frameY x v p q r vv k)) =
      s1 * ⟪x jv - x cc, x b' - x vv⟫ := by
    rw [pairG_symOuter _ (frameGram_symm x v p q r)]
    have he := inner_frameGram x v p q r hE jv cc b' vv
    simp only [pairG, outerM, Fin.sum_univ_three, Pi.sub_apply] at he ⊢
    rw [he]
    ring
  have h2 : pairG (frameGram x v p q r)
      (symOuter (fun k => s2 * (frameY x v p q r jv k - frameY x v p q r cc k))
                (fun k => frameY x v p q r c' k - frameY x v p q r vv k)) =
      s2 * ⟪x jv - x cc, x c' - x vv⟫ := by
    rw [pairG_symOuter _ (frameGram_symm x v p q r)]
    have he := inner_frameGram x v p q r hE jv cc c' vv
    simp only [pairG, outerM, Fin.sum_univ_three, Pi.sub_apply] at he ⊢
    rw [he]
    ring
  have hL : LexPosL ![s0 * ⟪x jv - x cc, x a' - x vv⟫, s1 * ⟪x jv - x cc, x b' - x vv⟫,
      s2 * ⟪x jv - x cc, x c' - x vv⟫] := by
    obtain ⟨l, hl0, hlpos⟩ := h
    refine ⟨l, fun l' hl' => ?_, ?_⟩
    · have := hl0 l' hl'
      fin_cases l' <;> simp_all
    · fin_cases l <;> simp_all
  exact lexPos3_of_lexPosL3 hL

/-! ### Three lex edge-view instances & cover leaves -/

-- Instance 0: 25346/34/2-@05-1- (2 levels, padded to 3)

-- Instance 1: 04625/62/5+@05-3-1+ (3 levels)

-- Instance 2: 04625/50/2-@05+4+6- (3 levels)

/-! ### Shape geometry at k00632 (`Yd`) -/

def detQ (u v w : Fin 3 → ℚ) : ℚ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

private theorem detQ_cast (u v w : Fin 3 → ℚ) :
    (Matrix.of ![(fun c => (u c : ℝ)), (fun c => (v c : ℝ)), (fun c => (w c : ℝ))]).det =
      (detQ u v w : ℝ) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, detQ]
  push_cast
  ring

section frame
variable {x : Fin 7 → ℝ³}

theorem det_ne (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : (frameE x 1 0 2 6).det ≠ 0 := by
  intro h
  have h0 := hY 0
  have : (frameE x 1 0 2 6)⁻¹ = 0 := by
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact h)]
  rw [frameY, this, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 0
  norm_num [Yd, YQ] at h1

theorem sub_emb (hE : (frameE x 1 0 2 6).det ≠ 0) (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) (i j : Fin 7) :
    x i - x j = emb (frameE x 1 0 2 6) (Yd i - Yd j) := by
  rw [← hY i, ← hY j]
  rw [frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
  simp only [emb, Matrix.mulVec_sub, WithLp.toLp_sub]
  abel

theorem aff (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) = F.f t (x 1) + Yd i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yd i 1 * (F.f t (x 2) - F.f t (x 1)) + Yd i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have e1 : x i - x 1 = (Yd i 0) • (x 0 - x 1) + (Yd i 1) • (x 2 - x 1) + (Yd i 2) • (x 6 - x 1) := by
    have := sub_emb hE hY i 1
    rw [this]
    have h1 : Yd 1 = 0 := by ext c; fin_cases c <;> simp [Yd, YQ]
    ext c
    simp [emb, h1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE]
    ring
  have key : F.f t (x i) - F.f t (x 1) = ⟪F.N t, x i - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  have k0 : F.f t (x 0) - F.f t (x 1) = ⟪F.N t, x 0 - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  have k2 : F.f t (x 2) - F.f t (x 1) = ⟪F.N t, x 2 - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  have k6 : F.f t (x 6) - F.f t (x 1) = ⟪F.N t, x 6 - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  rw [e1] at key
  simp only [inner_add_right, inner_smul_right] at key
  rw [← k0, ← k2, ← k6] at key
  linarith

theorem fz (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) (h : i ∈ s0x_S24 t) : F.f t (x i) = 0 :=
  F.zero t i h
theorem fn (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) (h : i ∉ s0x_S24 t) : F.f t (x i) < 0 :=
  F.neg t i h

end frame

/-! ### 16 Pivot leaves via kernel-Q checker -/

def cA : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem cA_inj : Function.Injective cA := by decide
def qA : Fin 3 → ℚ := ![302364232118283860672154316631258146879894754503123045261876015242485,
  297041838570114799063975811303345250684725421691617362222711360382905,
  -11205675369205515402895040845721407877434899462810310190070711062176128]

def cB : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
theorem cB_inj : Function.Injective cB := by decide
def qB : Fin 3 → ℚ := ![-89322059630436328587368530487853387269893375950560458944570,
  79952704497386003504881323426301010023391363779548081039581,
  -85414222186301115660135483968844201406826716920626602834968]

def cC : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def qC : Fin 3 → ℚ := ![891085034343743325328307503716825902169146680,
  101864063063944360749783931828958650240221861,
  6920233403349910255997792689861628456294712]

def cD : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def qD : Fin 3 → ℚ := ![5776091820558423640589814844059622742529476645317763781320,
  9848921527968611146731465974311334829517553259300148603739,
  462835151048363256935603590520865003722556427433357260488]

def cE : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
def qE : Fin 3 → ℚ := ![4157576397590895699909549121394395370140869565278227935454848470895960,
  19801796837589517409634664240672034876388227699660360542158645381617,
  260505039982429282585852684628550778628954716140725819525783096658264]

def PivQOK (k : ℕ) [NeZero k] (cyc : ZMod k → Fin 7) (ρ σ q0 : Fin 3 → ℚ) : Prop :=
  (∀ i : ZMod k, ∀ w : Fin 7, w ≠ cyc i → w ≠ cyc (i + 1) →
    0 ≤ detQ (fun c => YQ (cyc (i + 1)) c - YQ (cyc i) c) (fun c => YQ w c - YQ (cyc i) c) ρ ∧
    0 < detQ (fun c => YQ (cyc (i + 1)) c - YQ (cyc i) c) (fun c => YQ w c - YQ (cyc i) c) q0) ∧
  (∀ i : ZMod k,
    0 ≤ detQ (fun c => YQ (cyc (i + 1)) c - YQ (cyc i) c) (fun c => YQ (cyc (i + 2)) c - YQ (cyc i) c) σ ∧
    0 < detQ (fun c => YQ (cyc (i + 1)) c - YQ (cyc i) c) (fun c => YQ (cyc (i + 2)) c - YQ (cyc i) c) q0)

instance (k : ℕ) [NeZero k] (cyc : ZMod k → Fin 7) (ρ σ q0 : Fin 3 → ℚ) :
    Decidable (PivQOK k cyc ρ σ q0) := by
  unfold PivQOK; infer_instance

private theorem piv_of_Q {x : Fin 7 → ℝ³} (hinj : Function.Injective x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : frameY x 1 0 2 6 = Yd) {k : ℕ} [NeZero k] (hk : 3 ≤ k) (cyc : ZMod k → Fin 7)
    (hcyc : Function.Injective cyc) (t : Fin 16) (q0 : Fin 3 → ℚ)
    (hQ : PivQOK k cyc (rhoQ t) (sigQ t) q0)
    (h : 0 < pairG (frameGram x 1 0 2 6) (Cm t)) : IsRupert (univ.image x) := by
  refine pivLeaf_poly x 1 0 2 6 hE hinj hk cyc hcyc (rho t) (sig t) (fun c => (q0 c : ℝ)) (fun c => (q0 c : ℝ))
    (fun i w h1 h2 => ?_) (fun i w h1 h2 => ?_) (fun i => ?_) (fun i => ?_) h
  · rw [hY]
    have hYd : ∀ a b, Yd a - Yd b = fun c => ((YQ a c - YQ b c : ℚ) : ℝ) := fun a b => by
      ext c; simp [Yd]
    rw [hYd, hYd]
    have : rho t = fun c => (rhoQ t c : ℝ) := rfl
    rw [this, detQ_cast]
    exact_mod_cast (hQ.1 i w h1 h2).1
  · rw [hY]
    have hYd : ∀ a b, Yd a - Yd b = fun c => ((YQ a c - YQ b c : ℚ) : ℝ) := fun a b => by
      ext c; simp [Yd]
    rw [hYd, hYd, detQ_cast]
    exact_mod_cast (hQ.1 i w h1 h2).2
  · rw [hY]
    have hYd : ∀ a b, Yd a - Yd b = fun c => ((YQ a c - YQ b c : ℚ) : ℝ) := fun a b => by
      ext c; simp [Yd]
    rw [omega, hYd, hYd]
    have : sig t = fun c => (sigQ t c : ℝ) := rfl
    rw [this, detQ_cast]
    exact_mod_cast (hQ.2 i).1
  · rw [hY]
    have hYd : ∀ a b, Yd a - Yd b = fun c => ((YQ a c - YQ b c : ℚ) : ℝ) := fun a b => by
      ext c; simp [Yd]
    rw [omega, hYd, hYd, detQ_cast]
    exact_mod_cast (hQ.2 i).2

/-! ### The closed per-shape theorem -/

/-! ### Satisfiability at an explicit solid -/

section sat

noncomputable def x0 : Fin 7 → ℝ³ := fun i => WithLp.toLp 2 (Yd i)

def NNQ : Fin 9 → Fin 3 → ℚ :=
  ![ ![(0 : ℚ), (0 : ℚ), (-1 : ℚ)]
   , ![(0 : ℚ), (-1 : ℚ), (0 : ℚ)]
   , ![(217000166412336596237801247/3574340132913875000000000000 : ℚ), (217000166412336596237801247/3574340132913875000000000000 : ℚ), (-90034660724988627109102494479/85784163189933000000000000000 : ℚ)]
   , ![(54742790599751432874947031627/62500000000000000000000000000 : ℚ), (-461030810935561433459841283/12500000000000000000000000000 : ℚ), (4789834656140582096604579969/100000000000000000000000000000 : ℚ)]
   , ![(101802989492391/1000000000000000 : ℚ), (-60337676557597/62500000000000 : ℚ), (101802989492391/1000000000000000 : ℚ)]
   , ![(-1 : ℚ), (0 : ℚ), (0 : ℚ)]
   , ![(-22499539287767459111413140993351073101159/1787170066456937500000000000000000000000000 : ℚ), (344259430093572493136341308669713337693311/357434013291387500000000000000000000000000 : ℚ), (443500335383481676620084968650862128718081/8578416318993300000000000000000000000000000 : ℚ)]
   , ![(-944479098311897/1000000000000000 : ℚ), (98659278021843/100000000000000 : ℚ), (98659278021843/100000000000000 : ℚ)]
   , ![(-1102103482988807874947031627/62500000000000000000000000000 : ℚ), (390842432833286433459841283/12500000000000000000000000000 : ℚ), (81035264730679617903395420031/100000000000000000000000000000 : ℚ)] ]

def CCQ : Fin 9 → ℚ :=
  ![ (0 : ℚ), (0 : ℚ)
   , (217000166412336596237801247/3574340132913875000000000000 : ℚ)
   , (54742790599751432874947031627/62500000000000000000000000000 : ℚ)
   , (101802989492391/1000000000000000 : ℚ), (0 : ℚ)
   , (344259430093572493136341308669713337693311/357434013291387500000000000000000000000000 : ℚ)
   , (98659278021843/100000000000000 : ℚ)
   , (81035264730679617903395420031/100000000000000000000000000000 : ℚ) ]

private theorem facQ_zero :
    ∀ t : Fin 9, ∀ i ∈ s0x_S24 t, (∑ c : Fin 3, NNQ t c * YQ i c) - CCQ t = 0 := by
  decide +kernel

private theorem facQ_neg :
    ∀ t : Fin 9, ∀ i ∉ s0x_S24 t, (∑ c : Fin 3, NNQ t c * YQ i c) - CCQ t < 0 := by
  decide +kernel

noncomputable def F0 : S0xFac 9 s0x_S24 x0 where
  f t y := ⟪WithLp.toLp 2 (fun c => (NNQ t c : ℝ)), y⟫ - (CCQ t : ℝ)
  N t := WithLp.toLp 2 (fun c => (NNQ t c : ℝ))
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    have hq : ((∑ c : Fin 3, NNQ t c * YQ i c) - CCQ t : ℚ) = 0 := facQ_zero t i hi
    have hr : (∑ c : Fin 3, (NNQ t c : ℝ) * Yd i c) - (CCQ t : ℝ) = 0 := by
      simp only [Yd]; exact_mod_cast hq
    simpa [x0, PiLp.inner_apply, mul_comm] using hr
  neg t i hi := by
    have hq : ((∑ c : Fin 3, NNQ t c * YQ i c) - CCQ t : ℚ) < 0 := facQ_neg t i hi
    have hr : (∑ c : Fin 3, (NNQ t c : ℝ) * Yd i c) - (CCQ t : ℝ) < 0 := by
      simp only [Yd]; exact_mod_cast hq
    simpa [x0, PiLp.inner_apply, mul_comm] using hr

end sat

end Minimality.CoverOB1.K632
