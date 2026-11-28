module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

/-! # Motion replay on coherence interval 217
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box217_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram46_right.bind (run (encodedSigns sides) 8 0x6021216021303186602121306310328160212130))).map Grid.toRows)
private def box217_gram94_run0 : Option (Grid 12) := box217_gram94_run0Rows.map Grid.ofRows
private theorem box217_gram94_run0_eq : (box217_gram46_right.bind (run (encodedSigns sides) 8 0x6021216021303186602121306310328160212130)) = box217_gram94_run0 := by decide +kernel

private def box217_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram94_run0.bind (run (encodedSigns sides) 2 0x60212160))).map Grid.toRows)
private def box217_gram94_run8 : Option (Grid 12) := box217_gram94_run8Rows.map Grid.ofRows
private theorem box217_gram94_run8_eq : (box217_gram94_run0.bind (run (encodedSigns sides) 2 0x60212160)) = box217_gram94_run8 := by decide +kernel

private theorem box217_gram94_run : box217_gram46_right.bind (run (encodedSigns sides) 10 0x6021216021303186602121306310328160212130) = box217_gram94_run8 :=
  run_from_eq (encodedSigns sides) 8 2 0x6021216021303186602121306310328160212130 box217_gram94_run0_eq (box217_gram94_run8_eq)

def box217_gram94 : Tree 12 := .close 10 0x6021216021303186602121306310328160212130
theorem box217_gram94_checked : box217_gram94.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram46_right = true :=
  Tree.checkToFrom_close_eq box217_gram94_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
