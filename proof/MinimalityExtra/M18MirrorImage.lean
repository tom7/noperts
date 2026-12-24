module

public import MathlibSubset
public import MinimalityExtra.M18MirrorData
-- Not used here: it keeps a build from running both kernel checks at the same time.
import MinimalityExtra.M18MirrorTree

/-!
# The test of the cover for the SeptopertM18: mirror image of the tree

The kernel runs `check` on the mirror image of the tree of `M18MirrorData.lean`, in integer arithmetic.
-/

@[expose] public section

namespace NearSept.M18

theorem check_mirror : check points tree.mirror [(H.neg, false)] = true := by decide +kernel

end NearSept.M18
