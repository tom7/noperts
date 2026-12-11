module

public import Minimality.TailK1aClose
public import Minimality.TailK1aZ16Base

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace Minimality.TailK1aZ16
open scoped Matrix
open Minimality Minimality.TailK1aClose Minimality.TailK1Facts

theorem c12 (a b c d e f s t : ℝ) :
    Z16Id !![0,0,0;0,0,1;0,1,0] (P3v a b c d e f s t) ![a,b,c] ![d,e,f] s t := by z16s

end Minimality.TailK1aZ16
