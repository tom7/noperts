module

public import MathlibSubset
public import MinimalityExtra.SeptopertsNeedSymmetry
public import MinimalityExtra.ClassicMirrorData

/-!
# The test of the cover for Septopert Classic: tree

The kernel runs `check` on the tree of `ClassicMirrorData.lean`, in integer arithmetic.
-/

@[expose] public section

namespace NearSept.Classic

theorem check_tree : check SymReq.classic tree [(H, false)] = true := by decide +kernel

end NearSept.Classic
