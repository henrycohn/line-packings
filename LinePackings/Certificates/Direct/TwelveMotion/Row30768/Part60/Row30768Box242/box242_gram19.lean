module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box242.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box242.Bounds

/-! # Motion replay on coherence interval 242
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box242_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram18_left.bind (run (encodedSigns sides) 28 0x81b6b8a686a58195a574b1a3a8939183a943a743a643a1438672a7b1b3a1b38173816381b871437143517631753165318730a13071307310))).map Grid.toRows)
private def box242_gram19_run0 : Option (Grid 12) := box242_gram19_run0Rows.map Grid.ofRows
private theorem box242_gram19_run0_eq : (box242_gram18_left.bind (run (encodedSigns sides) 28 0x81b6b8a686a58195a574b1a3a8939183a943a743a643a1438672a7b1b3a1b38173816381b871437143517631753165318730a13071307310)) = box242_gram19_run0 := by decide +kernel

private theorem box242_gram19_run : box242_gram18_left.bind (run (encodedSigns sides) 28 0x81b6b8a686a58195a574b1a3a8939183a943a743a643a1438672a7b1b3a1b38173816381b871437143517631753165318730a13071307310) = box242_gram19_run0 :=
  box242_gram19_run0_eq

def box242_gram19 : Tree 12 := .close 28 0x81b6b8a686a58195a574b1a3a8939183a943a743a643a1438672a7b1b3a1b38173816381b871437143517631753165318730a13071307310
theorem box242_gram19_checked : box242_gram19.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram18_left = true :=
  Tree.checkToFrom_close_eq box242_gram19_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
