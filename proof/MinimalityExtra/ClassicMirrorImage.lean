module

public import MathlibSubset
public import MinimalityExtra.SeptopertsNeedSymmetry
public import MinimalityExtra.ClassicMirrorData
-- Not used here: it keeps a build from running both kernel checks (6 GB each) at the same time.
import MinimalityExtra.ClassicMirrorTree

/-!
# The test of the cover for Septopert Classic: mirror image of the tree

The kernel runs `check` on the mirror image of the tree of `ClassicMirrorData.lean`, in integer arithmetic.
-/

@[expose] public section

namespace NearSept.Classic

theorem check_mirror : check SymReq.classic tree.mirror [(H.neg, false)] = true := by decide +kernel

end NearSept.Classic
