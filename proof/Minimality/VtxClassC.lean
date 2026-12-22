module

public import Minimality.VtxSlide
public import Minimality.EdgeClassC

@[expose] public section

/-!
# Class `c` at a vertex view (`FEWER-FACES-PROOFS.md` Lemma 22.4)

As `EdgeConf.isRupert_classC`: a horizontal double normal `F − Z ∥ N_a` from the open side
`(v, a)` of the quadrilateral `F_a` to a far corner `F` strictly farthest from `F_a` makes the set
Rupert: on `F_b`'s circle the slide rim `v p a c b` (the upper middle `p` poked out, `q` hidden)
has a depth-separated pair.

* `VtxConf.quint_inj_of_dist`, `VtxConf.isRupert_classC`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace VtxConf

variable {V : Finset ℝ³} {u v a c b p q n Na Nb : ℝ³} {κa κb : ℝ}

/-- The slide rim `v m a c b` (`m` a middle of `F_a`) has distinct depths if `V` has. -/
theorem quint_inj_of_dist (E : VtxConf V u v a c b p q n Na Nb κa κb) {m : ℝ³}
    (hm : m = p ∨ m = q) (hdist : ∀ y ∈ V, ∀ y' ∈ V, y ≠ y' → ⟪y, u⟫ ≠ ⟪y', u⟫) :
    Function.Injective (fun i => ⟪quint v m a c b i, u⟫) := by
  obtain ⟨hva, hvc, hvb, hvp, hvq, hvn, hac, hab, hap, haq, han, hcb, hcp, hcq, hcn, hbp,
    hbq, hbn, hpq, hpn, hqn⟩ := E.ne7
  have hmV : m ∈ V := by rcases hm with rfl | rfl; exacts [E.hp, E.hq]
  have hmv : m ≠ v := by rcases hm with rfl | rfl; exacts [hvp.symm, hvq.symm]
  have hma : m ≠ a := by rcases hm with rfl | rfl; exacts [hap.symm, haq.symm]
  have hmc : m ≠ c := by rcases hm with rfl | rfl; exacts [hcp.symm, hcq.symm]
  have hmb : m ≠ b := by rcases hm with rfl | rfl; exacts [hbp.symm, hbq.symm]
  have hinjq : Function.Injective (quint v m a c b) := by
    intro i j hij
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [quint_0, quint_1, quint_2, quint_3, quint_4] at hij <;>
      first | rfl | (exfalso; simp_all)
  intro i j hij
  by_contra hne
  exact hdist _ (E.quint_mem hmV i) _ (E.quint_mem hmV j) (hinjq.ne hne) hij

/-- **Lemma 22.4 at a vertex view (class `c` is never an exception).**  All depths at `u` distinct, `K_v` without a weak saddle, and
at most one direction of horizontal double normals at `u`.  A horizontal double normal
`F − Z ∥ N_a` from the open side `(v, a)` to a far corner `F` strictly farthest from `F_a` makes
the set Rupert (the slide rim `v m a c b` on `F_b`'s circle has a depth-separated pair). -/
theorem isRupert_classC (E : VtxConf V u v a c b p q n Na Nb κa κb)
    (hdist : ∀ y ∈ V, ∀ y' ∈ V, y ≠ y' → ⟪y, u⟫ ≠ ⟪y', u⟫)
    (hz : NWS4 (quad ⟪v, u⟫ ⟪a, u⟫ ⟪c, u⟫ ⟪b, u⟫)) (hone : OneHDNDir V u)
    {Z F : ℝ³} (hZ : Z ∈ segment ℝ v a) (hZv : Z ≠ v) (hZa : Z ≠ a)
    (hF : (F = c ∧ ⟪Na, c⟫ < ⟪Na, b⟫) ∨ (F = b ∧ ⟪Na, b⟫ < ⟪Na, c⟫))
    {r : ℝ} (hFZ : F - Z = r • Na) {ℓ₀ : ℝ³} (hdir : HDNDir V u ℓ₀) (hℓa : cross ℓ₀ Na = 0) :
    IsRupert V := by
  classical
  obtain ⟨hva', hvc, hvb, hvp, hvq, hvn, hac, hab, hap, haq, han, hcb, hcp, hcq, hcn, hbp,
    hbq, hbn, hpq, hpn, hqn⟩ := E.ne7
  set m := p with hmdef
  obtain ⟨s, δ, hs0, hs1, hδ, hmeq⟩ := E.p_coords
  obtain ⟨s', δ', hs0', hs1', hδ', hmeq'⟩ := E.q_coords
  have hinj := E.quint_inj_of_dist (Or.inl rfl) hdist
  obtain ⟨b0, b1, b2, b3, b4⟩ := zmod5_add_one
  -- no persistent double normal on `F_b`'s circle
  have hbad : NoPersistHDN (quint v m a c b) u (b - v) := by
    refine noPersist_of_one _ (E.quint_mem E.hp) (fun z hz => suppIn_quint (E.supp z hz)) hone
      hdir (N := Na) hℓa E.Na_bv.ne
  refine E.isRupert_slide5 (m := p) (m' := q) (Or.inl ⟨rfl, rfl⟩) hs0 hs1 hs0' hs1' hmeq hmeq'
    (lam := 1) (by linarith) (by linarith) hinj (Or.inr ?_) hbad
  exact classC_core hs0 hs1 hmeq hinj hz E.Na_u (hdist v E.hv a E.ha hva')
    (hdist m E.hp c E.hc hcp.symm) (hdist m E.hp b E.hb hbp.symm)
    (E.det_a_pos E.hc hvc.symm hac.symm hcp hcq)
    (E.det_a_pos E.hb hvb.symm hab.symm hbp hbq)
    E.det_a_rel E.Na_bv E.dab_pos hZ hZv hZa hF hFZ

end VtxConf

end Minimality

end
