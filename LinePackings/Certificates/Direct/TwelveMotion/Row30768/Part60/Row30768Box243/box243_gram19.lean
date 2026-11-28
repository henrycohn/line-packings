module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box243.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box243.Bounds

/-! # Motion replay on coherence interval 243
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box243_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram18_left.bind (run (encodedSigns sides) 31 0x81b6b8a686a58195a574b1a3a8939183a943a743a643a1438672a7b1b3a173816381b871b37143714351754187317631753165316431a130713031207310))).map Grid.toRows)
private def box243_gram19_run0 : Option (Grid 12) := box243_gram19_run0Rows.map Grid.ofRows
private theorem box243_gram19_run0_eq : (box243_gram18_left.bind (run (encodedSigns sides) 31 0x81b6b8a686a58195a574b1a3a8939183a943a743a643a1438672a7b1b3a173816381b871b37143714351754187317631753165316431a130713031207310)) = box243_gram19_run0 := by decide +kernel

private theorem box243_gram19_run : box243_gram18_left.bind (run (encodedSigns sides) 31 0x81b6b8a686a58195a574b1a3a8939183a943a743a643a1438672a7b1b3a173816381b871b37143714351754187317631753165316431a130713031207310) = box243_gram19_run0 :=
  box243_gram19_run0_eq

def box243_gram19 : Tree 12 := .close 31 0x81b6b8a686a58195a574b1a3a8939183a943a743a643a1438672a7b1b3a173816381b871b37143714351754187317631753165316431a130713031207310
theorem box243_gram19_checked : box243_gram19.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram18_left = true :=
  Tree.checkToFrom_close_eq box243_gram19_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
