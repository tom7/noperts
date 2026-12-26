module

public import Compact.FieldValue

@[expose] public section

/-!
# A leaf over a number field is correct

`leaf_noPassage`: if a leaf passes the test, then the poses of its box aren't passages, except perhaps those at the lower end of `s`.
-/

namespace Compact.Field

open Compact.Local
open scoped Matrix

/-! ### Passages -/

/-- **The general leaf for passages.** The inequality isn't strict, but one of the directions isn't 0. -/
theorem not_passage_of_contacts {J ι : Type*} [Fintype ι] {V : J → Fin 3 → ℝ} {n : Fin 3 → ℝ} {q : ℝ} {u : Fin 3 → ℝ} (d : ι → Fin 3 → ℝ) (lam M : ι → ℝ) (s : ι → J)
    (hn : ∀ k, d k ⬝ᵥ n = 0) (hlam : ∀ k, 0 ≤ lam k) (hbal : ∑ k, lam k • d k = 0) (hM : ∀ k j, d k ⬝ᵥ V j ≤ M k)
    (hw : 0 ≤ ∑ k, lam k * (d k ⬝ᵥ turn q u (V (s k)) - qsq q u * M k)) (h0 : ∃ k, 0 < lam k ∧ d k ≠ 0) : ¬ Passage V n q u := by
  rintro ⟨τ, h⟩
  have hq := qsq_nonneg q u
  have hlt : ∀ k, d k ≠ 0 → d k ⬝ᵥ turn q u (V (s k)) + d k ⬝ᵥ τ < qsq q u * M k := fun k hk => by
    obtain ⟨j, hj⟩ := h (d k) (hn k) hk (s k)
    exact hj.trans_le (mul_le_mul_of_nonneg_left (hM k j) hq)
  have hle : ∀ k, lam k * (d k ⬝ᵥ turn q u (V (s k)) - qsq q u * M k + d k ⬝ᵥ τ) ≤ 0 := fun k => by
    refine mul_nonpos_of_nonneg_of_nonpos (hlam k) ?_
    by_cases hk : d k = 0
    · have := hM k (s k)
      rw [hk, zero_dotProduct] at this ⊢
      rw [zero_dotProduct, zero_sub, add_zero, neg_nonpos]
      exact mul_nonneg hq this
    · linarith [hlt k hk]
  obtain ⟨k, hk, hd⟩ := h0
  have hsum := Finset.sum_lt_sum (fun k (_ : k ∈ Finset.univ) => hle k) ⟨k, Finset.mem_univ k, by nlinarith [hlt k hd]⟩
  have e : ∑ k, lam k * (d k ⬝ᵥ τ) = 0 := by
    have : ∑ k, lam k * (d k ⬝ᵥ τ) = (∑ k, lam k • d k) ⬝ᵥ τ := by simp [sum_dotProduct, smul_dotProduct]
    rw [this, hbal, zero_dotProduct]
  simp only [mul_add, Finset.sum_add_distrib, e, add_zero, Finset.sum_const_zero] at hsum
  exact absurd hsum hw.not_gt

/-! ### The conditions for a chart -/

namespace Chart

/-- What `Chart.good` tests. -/
structure Good (C : Chart) : Prop where
  n : degs C.dn C.n0 = true ∧ degs C.dn C.n1 = true ∧ degs C.dn C.n2 = true
  q : degs C.du C.q = true ∧ degs C.du C.u0 = true ∧ degs C.du C.u1 = true ∧ degs C.du C.u2 = true
  regs : allR (degs C.dr) C.regs = true
  d3 : C.dn.x3 = 0
  d4 : C.dn.x4 = 0
  br : 0 < C.br
  df : C.df.le C.d = true
  mir : ∀ m ∈ C.mir, (C.dv.add C.dg).le C.d = true
  vs : smallV C.vm C.vs = true
  den : ∀ i : Fin 5, 0 < C.den.at i
  dB : ∀ i : Fin 5, C.den.at i ≤ C.B.at i

theorem Good.of_good {C : Chart} (h : C.good = true) : C.Good := by
  unfold Chart.good at h
  simp only [Bool.and_eq_true, Nat.blt_eq, allP] at h
  obtain ⟨⟨a0, a1, a2, -⟩, ⟨b0, b1, b2, b3, -⟩, h2, ⟨h3, h4, h5⟩, ⟨h6, h7⟩, h8, ⟨c0, c1, c2, c3, c4⟩, h9⟩ := h
  refine ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2, b3⟩, h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, h5, h6, fun m hm => ?_, h8, fun i => ?_, Deg.le_iff h9⟩
  · simpa [Option.mem_def.mp hm] using h7
  · fin_cases i <;> assumption

/-- The context for a point and digits of `b` binary digits for the degree `d`. -/
noncomputable def ctx {C : Chart} (hC : C.Good) {lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi) (b : ℕ) (d : Deg) {x : V5 ℝ} (hx : In' C.den lo hi x) : Ctx where
  lo := lo
  hi := hi
  den := C.den
  B := C.B
  Y := ys b d
  y := ⟨yOf C.den.x0 lo.x0 hi.x0 x.x0, yOf C.den.x1 lo.x1 hi.x1 x.x1, yOf C.den.x2 lo.x2 hi.x2 x.x2, yOf C.den.x3 lo.x3 hi.x3 x.x3,
    yOf C.den.x4 lo.x4 hi.x4 x.x4⟩
  x := x
  hx := fun i => by have := (yOf_spec (hx i).1 (hx i).2).1; fin_cases i <;> exact this
  hy := fun i => by have := (yOf_spec (hx i).1 (hx i).2).2; fin_cases i <;> exact this
  hl := hl
  hh := hh
  hd := hC.den
  hB := hC.dB

/-- The vertices. -/
noncomputable def verts (C : Chart) (θ : ℝ) (j : Fin C.vs.length) : Fin 3 → ℝ := Pt.val θ C.vs[j]

variable {θ : ℝ} {C : Chart} (hF : C.F.Is θ) (hC : C.Good) {K : Ctx}

section
include hC
theorem rp_n : RpV θ K C.dn (C.nv K.P K.Q) (C.nR θ K.x) := ⟨Rp.evP hC.n.1, Rp.evP hC.n.2.1, Rp.evP hC.n.2.2⟩
theorem rp_q : Rp θ K C.du (C.qv K.P K.Q) (C.qR θ K.x) := Rp.evP hC.q.1
theorem rp_u : RpV θ K C.du (C.uv K.P K.Q) (C.uR θ K.x) := ⟨Rp.evP hC.q.2.1, Rp.evP hC.q.2.2.1, Rp.evP hC.q.2.2.2⟩
include hF
theorem rp_nb (b : Pt) : RpV θ K C.dn (C.nb K.P K.Q b) (C.nR θ K.x ⨯₃ Pt.val θ b) := (rp_n hC).cross hF RpV.vec'
end

/-- `n × c` for a combination `c` of the basis. -/
theorem cross_vecR (n : Fin 3 → ℝ) (c0 c1 c2 : ℤ) :
    n ⨯₃ C.vecR θ c0 c1 c2 = (c0 : ℝ) • (n ⨯₃ Pt.val θ C.b0) + (c1 : ℝ) • (n ⨯₃ Pt.val θ C.b1) + (c2 : ℝ) • (n ⨯₃ Pt.val θ C.b2) := by
  simp only [vecR, map_add, map_smul]

/-! ### Continuity -/

theorem cts_evR : ∀ l, Cts fun x => evR θ x l
  | [] => fun _ _ => continuous_const
  | t :: l => fun x z => ((cts_mon t.e x z).mul continuous_const).add (cts_evR l x z)

theorem cts_nR (x z : V5 ℝ) (i : Fin 3) : Continuous fun ε => C.nR θ (seg x z ε) i := by
  fin_cases i
  exacts [cts_evR C.n0 x z, cts_evR C.n1 x z, cts_evR C.n2 x z]

theorem cts_uR (x z : V5 ℝ) (i : Fin 3) : Continuous fun ε => C.uR θ (seg x z ε) i := by
  fin_cases i
  exacts [cts_evR C.u0 x z, cts_evR C.u1 x z, cts_evR C.u2 x z]

theorem cts_dot {f g : ℝ → Fin 3 → ℝ} (hf : ∀ i, Continuous fun ε => f ε i) (hg : ∀ i, Continuous fun ε => g ε i) : Continuous fun ε => f ε ⬝ᵥ g ε := by
  have := hf 0; have := hf 1; have := hf 2; have := hg 0; have := hg 1; have := hg 2
  simp only [dotProduct, Fin.sum_univ_three]; fun_prop

theorem cts_cross {f g : ℝ → Fin 3 → ℝ} (hf : ∀ i, Continuous fun ε => f ε i) (hg : ∀ i, Continuous fun ε => g ε i) (i : Fin 3) : Continuous fun ε => (f ε ⨯₃ g ε) i := by
  have := hf 0; have := hf 1; have := hf 2; have := hg 0; have := hg 1; have := hg 2
  fin_cases i <;> simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

theorem cts_turn {q : ℝ → ℝ} {u : ℝ → Fin 3 → ℝ} (hq : Continuous q) (hu : ∀ i, Continuous fun ε => u ε i) (v : Fin 3 → ℝ) (i : Fin 3) :
    Continuous fun ε => turn (q ε) (u ε) v i := by
  have := hu 0; have := hu 1; have := hu 2
  simp only [turn_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

theorem cts_ineqR (l0 l1 : ℕ) (L : List (List Contact)) : Cts (C.ineqR θ l0 l1 L) := fun x z => by
  have n := cts_nR (θ := θ) (C := C) x z
  have u := cts_uR (θ := θ) (C := C) x z
  have q : Continuous fun ε => C.qR θ (seg x z ε) := cts_evR C.q x z
  refine .sub (cts_psumR (fun t => ?_) (by unfold seg; fun_prop) L 0) ?_
  · have h := cts_cross n fun i => continuous_const (y := C.cR θ t i)
    exact .sub (cts_dot h (cts_turn q u _)) (((q.pow 2).add (cts_dot u u)).mul (cts_dot h fun _ => continuous_const))
  · unfold gpartR
    cases C.mir with
    | none => exact continuous_const
    | some m =>
      have m' := fun i => continuous_const (X := ℝ) (y := Pt.val θ m i)
      exact (continuous_const.add (continuous_const.mul (cts_mon C.dv x z))).mul (((continuous_const.mul (q.pow 2)).mul (cts_dot n n)).sub
        (((q.mul (cts_dot n m')).add (cts_dot u (cts_cross m' n))).pow 2))

/-! ### The conditions of a leaf -/

section
variable {lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi)
include hF hC hl hh

theorem ineq_nonneg {b l0 l1 : ℕ} {L : List (List Contact)} (hb : 0 < b) (hL : L.length ≤ C.E + 1)
    (hp : nonneg C.F b (mask b C.d.size) (mu C.B C.d) (C.ineqN l0 l1 L (pts lo hi (ys b C.d)) (wts C.den (ys b C.d))) = true) {x : V5 ℝ} (hx : In' C.den lo hi x) :
    0 ≤ C.ineqR θ l0 l1 L x := by
  set K := ctx hC hl hh b C.d hx with hK
  have n := rp_n (θ := θ) (K := K) hC
  have q := rp_q (θ := θ) (K := K) hC
  have u := rp_u (θ := θ) (K := K) hC
  have nb := fun b => rp_nb (K := K) hF hC b
  have hS : ∀ e ≤ C.E, Rep K (Deg.s C.E) 1 (hom K.P K.Q (Deg.s C.E) (Deg.s e)) (x.x0 ^ e) := fun e he =>
    (Rep.hom (K := K) (by simp [Deg.le, Deg.s, he])).of_eq (by simp [mon, Deg.s]; rfl)
  have v := Rp.val hF hC.vs (nb C.b0) (nb C.b1) (nb C.b2) q u hS hL
  have e : (C.d.sub C.df).add ((Deg.s C.E).add (C.dn.add (C.du.add C.du))) = C.d := by
    conv_rhs => rw [← Deg.add_sub hC.df]
    exact Deg.ext' fun i => by simp only [Chart.df, Deg.at_add]; omega
  have v := (v.scale Rep.wt0).of_deg e
  refine Rp.nonneg (d' := C.d) hF hb (Deg.le_refl _) rfl (d := C.d) (x := C.ineqN l0 l1 L K.P K.Q) ?_ (Ctx.m_eq (K := K) _) hp
  unfold ineqN gopt ineqR gpartR
  have e2 : ∀ t : Contact, C.nR θ x ⨯₃ C.cR θ t = _ := fun t => cross_vecR (θ := θ) (C := C) (C.nR θ x) t.c0 t.c1 t.c2
  simp only [e2]
  cases hm : C.mir with
  | none => exact v.of_eq (by rw [one_mul, sub_zero]; rfl)
  | some m =>
    have hd := hC.mir m hm
    have g := Rp.gc hF (RpV.vec' (p := m)) n q u
    have g0 := (g.scale (Rep.wt0 (d := C.dv))).smul (Int.ofNat l0)
    have g1 := (g.scale (Rep.hom (Deg.le_refl C.dv))).smul (Int.ofNat l1)
    have e3 : (C.d.sub (C.dv.add C.dg)).add (C.dv.add C.dg) = C.d := by
      conv_rhs => rw [← Deg.add_sub hd]
      exact Deg.ext' fun i => by simp only [Deg.at_add]; omega
    refine (v.sub (((g0.add g1).scale Rep.wt0).of_deg e3)).of_eq ?_
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    show _ = _ - (l0 + l1 * mon x C.dv) * gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)
    have : K.x = x := rfl
    rw [this]; ring

theorem sup_nonneg {b : ℕ} (hb : 0 < b) {t : Contact}
    (hp : nonneg C.F b (mask b C.ds.size) (C.vs.length * mu C.B C.dn) (dif (ones (ys b C.ds).x3 C.vs) (sums (ys b C.ds).x3 C.vs)
      (Vec.lin t.c0 t.c1 t.c2 (C.nb (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)) C.b0) (C.nb (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)) C.b1)
        (C.nb (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)) C.b2)) (Pt.vec C.vm (C.vs.getD t.j default)) C.F) = true)
    {x : V5 ℝ} (hx : In' C.den lo hi x) (k : Fin C.vs.length) : 0 ≤ (C.nR θ x ⨯₃ C.cR θ t) ⬝ᵥ (vN θ C.vs t.j - C.verts θ k) := by
  set K := ctx hC hl hh b C.ds hx with hK
  have nb := fun b => rp_nb (K := K) hF hC b
  have h := RpV.lin t.c0 t.c1 t.c2 (nb C.b0) (nb C.b1) (nb C.b2)
  have e : C.verts θ k = vN θ C.vs k := by unfold verts vN; rw [← List.getElem_eq_getD (h := k.2)]; rfl
  rw [e, cR, cross_vecR]
  exact support_nonneg hF hb hC.d3 hC.d4 rfl hC.vs h (by rw [Ctx.m_eq]; rfl) hp k.2

theorem low_le {b : ℕ} (hb : 0 < b) {g0 g1 g2 : ℤ} {t : Contact}
    (hp : nonneg C.F b (mask b C.ds.size) (mu C.B C.dn) (Num.sub (Vec.dot C.F
      (Vec.lin t.c0 t.c1 t.c2 (C.nb (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)) C.b0) (C.nb (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)) C.b1)
        (C.nb (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)) C.b2)) (Vec.lin g0 g1 g2 (Pt.vec' C.b0) (Pt.vec' C.b1) (Pt.vec' C.b2)))
      (C.low lo.x0 (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)))) = true)
    {x : V5 ℝ} (hx : In' C.den lo hi x) : 0 ≤ (C.nR θ x ⨯₃ C.cR θ t) ⬝ᵥ C.vecR θ g0 g1 g2 - (C.den.x0 * x.x0 - lo.x0) ^ C.dn.x0 := by
  set K := ctx hC hl hh b C.ds hx with hK
  have nb := fun b => rp_nb (K := K) hF hC b
  have h := (RpV.lin t.c0 t.c1 t.c2 (nb C.b0) (nb C.b1) (nb C.b2)).dot hF (RpV.lin g0 g1 g2 (RpV.vec' (θ := θ) (K := K) (p := C.b0)) (RpV.vec' (p := C.b1)) (RpV.vec' (p := C.b2)))
  have l1 : Rep K (Deg.u 0 1) (C.den.x0 + lo.x0.natAbs) (Int.sub (Int.mul (Int.ofNat C.den.x0) K.P.x0) (Int.mul lo.x0 K.Q.x0)) (C.den.x0 * x.x0 - lo.x0) := by
    have a := (Rep.pt (K := K) 0).smul (Int.ofNat C.den.x0)
    have b := (Rep.wt1 (K := K) 0).smul lo.x0
    refine ((a.sub b).mono (by simp)).of_eq ?_
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, mul_one]; rfl
  have lp : ∀ k, Rep K (Deg.u 0 k) ((C.den.x0 + lo.x0.natAbs) ^ k) ((Int.sub (Int.mul (Int.ofNat C.den.x0) K.P.x0) (Int.mul lo.x0 K.Q.x0)) ^ k)
      ((C.den.x0 * x.x0 - lo.x0 : ℝ) ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, pow_zero]; exact Rep.one
    | succ k ih =>
      have := ih.mul l1
      rw [Deg.u_add] at this
      simp only [pow_succ]; exact this
  have l2 := (lp C.dn.x0).mul (Rep.wt0 (K := K) (d := ⟨0, C.dn.x1, C.dn.x2, C.dn.x3, C.dn.x4⟩))
  have e : (Deg.u 0 C.dn.x0).add ⟨0, C.dn.x1, C.dn.x2, C.dn.x3, C.dn.x4⟩ = C.dn := Deg.ext' fun i => by
    rw [Deg.at_add]; fin_cases i <;> simp [Deg.u, V5.put, V5.at]
  rw [e, mul_one, mul_one, ← pw_eq] at l2
  have l3 : Rp θ K C.dn (C.low lo.x0 K.P K.Q) ((C.den.x0 * x.x0 - lo.x0) ^ C.dn.x0) :=
    ⟨_, 0, 0, l2, Rep.zero.mono (Nat.zero_le _), Rep.zero.mono (Nat.zero_le _), by ring⟩
  have r := h.sub l3
  rw [← cross_vecR] at r
  have hd : C.dn.le C.ds = true := by simp [Deg.le, ds, hC.d3, hC.d4]
  exact Rp.nonneg hF hb hd rfl r (Ctx.m_eq (K := K) _) hp

end

/-! ### The leaf -/

/-- The sum of the vectors is 0. -/
theorem bal_flat (φ : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) (s : ℝ) : ∀ {L : List (List Contact)} (e : ℕ), (∀ l ∈ L, (l.map Contact.c).sum = 0) →
    ((flat e L).map fun a => s ^ a.1 • φ a.2.c).sum = 0
  | [], _, _ => rfl
  | l :: L, e, h => by
    have : ∀ l : List Contact, ((l.map fun t => (e, t)).map fun a => s ^ a.1 • φ a.2.c).sum = s ^ e • φ (l.map Contact.c).sum := fun l => by
      induction l with
      | nil => simp
      | cons t l ih => simp only [List.map_cons, List.sum_cons, ih, map_add, smul_add]
    rw [flat, List.map_append, List.sum_append, this, h l List.mem_cons_self, bal_flat φ s (e + 1) fun l' h' => h l' (List.mem_cons_of_mem _ h')]
    simp

theorem first_mem : ∀ {L : List (List Contact)} {t : Contact} (e : ℕ), first L = some t → ∃ a ∈ flat e L, a.2 = t
  | [] :: L, t, e, h => first_mem (L := L) (e + 1) h
  | (t :: l) :: L, t', e, h => ⟨(e, t), by simp [flat], Option.some.inj h⟩

/-- The conditions of a leaf for the vertices `v`: the vectors sum to 0, the vertices exist, the outer vertices are extreme, the sum over the contacts isn't negative, and one direction
isn't 0. -/
structure Leaf (C : Chart) (θ : ℝ) (L : List (List Contact)) (x : V5 ℝ) (n : ℕ) (v : ℕ → Fin 3 → ℝ) : Prop where
  bal : ∀ l ∈ L, (l.map Contact.c).sum = 0
  inner : ∀ l ∈ L, ∀ t ∈ l, t.i < n
  sup : ∀ l ∈ L, ∀ t ∈ l, ∀ k < n, 0 ≤ (C.nR θ x ⨯₃ C.cR θ t) ⬝ᵥ (v t.j - v k)
  sum : 0 ≤ psumR (fun t => (C.nR θ x ⨯₃ C.cR θ t) ⬝ᵥ turn (C.qR θ x) (C.uR θ x) (v t.i) - qsq (C.qR θ x) (C.uR θ x) * ((C.nR θ x ⨯₃ C.cR θ t) ⬝ᵥ v t.j)) x.x0 0 L
  nonzero : ∃ t, first L = some t ∧ C.nR θ x ⨯₃ C.cR θ t ≠ 0

section
variable {lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi) {x : V5 ℝ} (hx : In C.den lo hi x)
include hF hC hl hh hx

theorem sup_of_test {b : ℕ} (hb : 0 < b) {L : List (List Contact)}
    (h : allL (allC (C.sup b (mask b C.ds.size) (Nat.mul C.vs.length (mu C.B C.dn)) (C.nb (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)) C.b0)
      (C.nb (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)) C.b1) (C.nb (pts lo hi (ys b C.ds)) (wts C.den (ys b C.ds)) C.b2)
      (ones (ys b C.ds).x3 C.vs) (sums (ys b C.ds).x3 C.vs))) L = true) :
    ∀ l ∈ L, ∀ t ∈ l, t.i < C.vs.length ∧ ∀ k < C.vs.length, 0 ≤ (C.nR θ x ⨯₃ C.cR θ t) ⬝ᵥ (vN θ C.vs t.j - vN θ C.vs k) := by
  have hsup := fun l hl t ht => allC_iff (allL_iff h l hl) t ht
  simp only [sup, Bool.and_eq_true, Nat.blt_eq] at hsup
  refine fun l hl' t ht => ⟨(hsup l hl' t ht).1, fun k hk => ?_⟩
  have e : vN θ C.vs k = C.verts θ ⟨k, hk⟩ := by unfold verts vN; rw [← List.getElem_eq_getD (h := hk)]; rfl
  rw [e]
  refine closed_of_half (F := fun x => (C.nR θ x ⨯₃ C.cR θ t) ⬝ᵥ (vN θ C.vs t.j - C.verts θ ⟨k, hk⟩)) (fun x z => ?_) hC.den
    (fun x hx => sup_nonneg hF hC hl hh hb (hsup l hl' t ht).2 hx ⟨k, hk⟩) hx
  exact cts_dot (cts_cross (cts_nR x z) fun _ => continuous_const) fun _ => continuous_const

theorem sum_of_test {b l0 l1 : ℕ} {L : List (List Contact)} (hb : 0 < b) (hL : L.length ≤ C.E + 1)
    (h : nonneg C.F b (mask b C.d.size) (mu C.B C.d) (C.ineqN l0 l1 L (pts lo hi (ys b C.d)) (wts C.den (ys b C.d))) = true)
    (hcell : ∀ m ∈ C.mir, 0 ≤ mon x C.dv ∧ 0 ≤ gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)) :
    0 ≤ psumR (fun t => cvR θ C.vs (C.nR θ x ⨯₃ C.cR θ t) (C.qR θ x) (C.uR θ x) t) x.x0 0 L := by
  have hI : 0 ≤ C.ineqR θ l0 l1 L x := closed_of_half (cts_ineqR l0 l1 L) hC.den (fun x hx => ineq_nonneg hF hC hl hh hb hL h hx) hx
  unfold ineqR at hI
  have : 0 ≤ C.gpartR θ l0 l1 x := by
    unfold gpartR
    split
    · exact le_rfl
    · next m hm => exact mul_nonneg (by have := (hcell m hm).1; positivity) (hcell m hm).2
  linarith

/-- The test shows the conditions for the vertices of the chart. -/
theorem leaf_of_test {b bs : ℕ} {g0 g1 g2 : ℤ} {l0 l1 : ℕ} {L : List (List Contact)}
    (h : C.leafOk b bs g0 g1 g2 l0 l1 L lo hi = true) (h0 : lo.x0 < C.den.x0 * x.x0)
    (hcell : ∀ m ∈ C.mir, 0 ≤ mon x C.dv ∧ 0 ≤ gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)) : C.Leaf θ L x C.vs.length (vN θ C.vs) := by
  unfold leafOk dirs at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨hb, hbs, hL⟩, h3, ⟨h7, h9⟩, h8⟩ := h
  have hS := sup_of_test hF hC hl hh hx hbs h7
  refine ⟨fun l hl => ?_, fun l hl t ht => (hS l hl t ht).1, fun l hl t ht => (hS l hl t ht).2, sum_of_test hF hC hl hh hx hb hL h8 hcell, ?_⟩
  · have := bal_iff (allL_iff h3 l hl)
    have e : ![((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)] = 0 := by funext i; fin_cases i <;> simp
    rwa [e, zero_add] at this
  -- a direction that isn't 0
  cases ht : first L with
  | none => rw [ht] at h9; exact absurd h9 (by simp [Chart.nonzero])
  | some t =>
    rw [ht] at h9
    refine ⟨t, rfl, fun h1 => ?_⟩
    have := closed_of_half (F := fun x => (C.nR θ x ⨯₃ C.cR θ t) ⬝ᵥ C.vecR θ g0 g1 g2 - (C.den.x0 * x.x0 - lo.x0) ^ C.dn.x0) (fun x z => ?_) hC.den
      (fun x hx => low_le hF hC hl hh hbs h9 hx) hx
    · simp only [h1, zero_dotProduct] at this
      have := pow_pos (sub_pos.mpr h0) C.dn.x0
      linarith
    · refine .sub (cts_dot (cts_cross (cts_nR x z) fun _ => continuous_const) fun _ => continuous_const) ?_
      unfold seg; fun_prop

end

/-- **The conditions of a leaf exclude a passage.** -/
theorem Leaf.noPassage {L : List (List Contact)} {x : V5 ℝ} {n : ℕ} {v : ℕ → Fin 3 → ℝ} (h : C.Leaf θ L x n v) (hs : 0 < x.x0) :
    ¬ Passage (fun i : Fin n => v i) (C.nR θ x) (C.qR θ x) (C.uR θ x) := by
  obtain ⟨hbal, hi, hS, hV, t, ht, hd⟩ := h
  set f := flat 0 L with hf
  have sum' : ∀ {M : Type} [AddCommMonoid M] (g : ℕ × Contact → M), ∑ i : Fin f.length, g f[i] = (f.map g).sum := fun g => Fin.sum_univ_fun_getElem f g
  have mem : ∀ i : Fin f.length, ∃ l ∈ L, f[i].2 ∈ l := fun i => mem_flat (List.getElem_mem i.2 : f[i] ∈ f)
  have hi : ∀ i : Fin f.length, f[i].2.i < n := fun i => let ⟨l, h9, h10⟩ := mem i; hi l h9 _ h10
  refine not_passage_of_contacts (ι := Fin f.length) (fun i => C.nR θ x ⨯₃ C.cR θ f[i].2) (fun i => x.x0 ^ f[i].1) (fun i => (C.nR θ x ⨯₃ C.cR θ f[i].2) ⬝ᵥ v f[i].2.j)
    (fun i => ⟨f[i].2.i, hi i⟩) ?_ (fun i => pow_nonneg hs.le _) ?_ ?_ ?_ ?_
  · intro i; rw [dotProduct_comm]; exact dot_self_cross _ _
  · rw [sum' fun a => x.x0 ^ a.1 • (C.nR θ x ⨯₃ C.cR θ a.2)]
    let φ : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ := (crossProduct (C.nR θ x)) ∘ₗ ((LinearMap.proj 0).smulRight (Pt.val θ C.b0) + (LinearMap.proj 1).smulRight (Pt.val θ C.b1) +
      (LinearMap.proj 2).smulRight (Pt.val θ C.b2))
    exact bal_flat φ _ 0 hbal
  · intro i j
    obtain ⟨l, h9, h10⟩ := mem i
    have := hS l h9 _ h10 j j.2
    rw [dotProduct_sub] at this
    exact sub_nonneg.mp this
  · rw [psumR_flat, ← hf, ← sum' fun a => x.x0 ^ a.1 * ((C.nR θ x ⨯₃ C.cR θ a.2) ⬝ᵥ turn (C.qR θ x) (C.uR θ x) (v a.2.i) -
      qsq (C.qR θ x) (C.uR θ x) * ((C.nR θ x ⨯₃ C.cR θ a.2) ⬝ᵥ v a.2.j))] at hV
    exact hV
  · obtain ⟨a, ha, rfl⟩ := first_mem 0 ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ⟨⟨i, hi⟩, pow_pos hs _, hd⟩

include hF hC in
/-- **The leaf is correct.** -/
theorem leaf_noPassage {lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi) {b bs : ℕ} {g0 g1 g2 : ℤ} {l0 l1 : ℕ} {L : List (List Contact)}
    (h : C.leafOk b bs g0 g1 g2 l0 l1 L lo hi = true) {x : V5 ℝ} (hx : In C.den lo hi x) (h0 : lo.x0 < C.den.x0 * x.x0) (hs : 0 < x.x0)
    (hcell : ∀ m ∈ C.mir, 0 ≤ mon x C.dv ∧ 0 ≤ gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)) : ¬ Passage (C.verts θ) (C.nR θ x) (C.qR θ x) (C.uR θ x) := by
  have e : C.verts θ = fun i : Fin C.vs.length => vN θ C.vs i := by funext i; unfold verts vN; rw [← List.getElem_eq_getD (h := i.2)]; rfl
  rw [e]
  exact (leaf_of_test hF hC hl hh hx h h0 hcell).noPassage hs

end Chart
end Compact.Field

end
