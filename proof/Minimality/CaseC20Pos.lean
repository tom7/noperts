module

public import Minimality.CaseC20Alg

@[expose] public section

/-!
# Type 20, acute case (c): the positivity facts of a shape

The fourteen elementary positivity facts about a `Shape20` that nearly every
inequality proof of the case needs, bundled once (dedup H12): use
`obtain ⟨htp, htm, hsp, hsm, hhp, hhm, hkp, hkm, htp1, htm1, hsp1, hsm1, rp, rm⟩ := S.pos_facts`.
-/

namespace Minimality.CaseC20
namespace Shape20

theorem pos_facts (S : Shape20) :
    0 < S.tp ∧ 0 < S.tm ∧ 0 < S.sp ∧ 0 < S.sm ∧ 0 < S.hp ∧ 0 < S.hm ∧ 0 < S.kp ∧ 0 < S.km ∧
    0 < 1 - S.tp ∧ 0 < 1 - S.tm ∧ 0 < 1 - S.sp ∧ 0 < 1 - S.sm ∧
    0 < S.hp * (1 - S.sp) - S.kp * (1 - S.tp) ∧ 0 < S.km * (1 - S.tm) - S.hm * (1 - S.sm) :=
  ⟨S.tp_pos, S.tm_pos, S.sp_pos, S.sm_pos, S.hp_pos, S.hm_pos, S.kp_pos, S.km_pos,
    sub_pos.2 S.tp_lt, sub_pos.2 S.tm_lt, sub_pos.2 S.sp_lt, sub_pos.2 S.sm_lt,
    sub_pos.2 S.roof_p', sub_pos.2 S.roof_m'⟩

end Shape20
end Minimality.CaseC20
