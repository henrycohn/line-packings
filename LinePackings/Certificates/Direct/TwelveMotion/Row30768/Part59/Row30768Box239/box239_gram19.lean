module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

/-! # Motion replay on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram18_left.bind (run (encodedSigns sides) 30 0xb186b8a586a58195a574b1a3a89391839853a943a743a1438672a7b1b3a1b3817381b8714351754153418731763175316531b590a130713031207310))).map Grid.toRows)
private def box239_gram19_run0 : Option (Grid 12) := box239_gram19_run0Rows.map Grid.ofRows
private theorem box239_gram19_run0_eq : (box239_gram18_left.bind (run (encodedSigns sides) 30 0xb186b8a586a58195a574b1a3a89391839853a943a743a1438672a7b1b3a1b3817381b8714351754153418731763175316531b590a130713031207310)) = box239_gram19_run0 := by decide +kernel

private theorem box239_gram19_run : box239_gram18_left.bind (run (encodedSigns sides) 30 0xb186b8a586a58195a574b1a3a89391839853a943a743a1438672a7b1b3a1b3817381b8714351754153418731763175316531b590a130713031207310) = box239_gram19_run0 :=
  box239_gram19_run0_eq

def box239_gram19 : Tree 12 := .close 30 0xb186b8a586a58195a574b1a3a89391839853a943a743a1438672a7b1b3a1b3817381b8714351754153418731763175316531b590a130713031207310
theorem box239_gram19_checked : box239_gram19.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram18_left = true :=
  Tree.checkToFrom_close_eq box239_gram19_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
