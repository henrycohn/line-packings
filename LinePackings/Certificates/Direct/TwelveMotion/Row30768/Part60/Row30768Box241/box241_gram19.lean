module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box241.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box241.Bounds

/-! # Motion replay on coherence interval 241
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box241_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram18_left.bind (run (encodedSigns sides) 19 0x81b6b8a68195b1a3a8939183a943a643a1438672b3a16381b371437143517631a13071307310))).map Grid.toRows)
private def box241_gram19_run0 : Option (Grid 12) := box241_gram19_run0Rows.map Grid.ofRows
private theorem box241_gram19_run0_eq : (box241_gram18_left.bind (run (encodedSigns sides) 19 0x81b6b8a68195b1a3a8939183a943a643a1438672b3a16381b371437143517631a13071307310)) = box241_gram19_run0 := by decide +kernel

private theorem box241_gram19_run : box241_gram18_left.bind (run (encodedSigns sides) 19 0x81b6b8a68195b1a3a8939183a943a643a1438672b3a16381b371437143517631a13071307310) = box241_gram19_run0 :=
  box241_gram19_run0_eq

def box241_gram19 : Tree 12 := .close 19 0x81b6b8a68195b1a3a8939183a943a643a1438672b3a16381b371437143517631a13071307310
theorem box241_gram19_checked : box241_gram19.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram18_left = true :=
  Tree.checkToFrom_close_eq box241_gram19_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
