module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box216.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box216.Bounds

/-! # Motion replay on coherence interval 216
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box216_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram46_right.bind (run (encodedSigns sides) 8 0x6021216021303186602121306310328160212130))).map Grid.toRows)
private def box216_gram94_run0 : Option (Grid 12) := box216_gram94_run0Rows.map Grid.ofRows
private theorem box216_gram94_run0_eq : (box216_gram46_right.bind (run (encodedSigns sides) 8 0x6021216021303186602121306310328160212130)) = box216_gram94_run0 := by decide +kernel

private def box216_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram94_run0.bind (run (encodedSigns sides) 2 0x60212160))).map Grid.toRows)
private def box216_gram94_run8 : Option (Grid 12) := box216_gram94_run8Rows.map Grid.ofRows
private theorem box216_gram94_run8_eq : (box216_gram94_run0.bind (run (encodedSigns sides) 2 0x60212160)) = box216_gram94_run8 := by decide +kernel

private theorem box216_gram94_run : box216_gram46_right.bind (run (encodedSigns sides) 10 0x6021216021303186602121306310328160212130) = box216_gram94_run8 :=
  run_from_eq (encodedSigns sides) 8 2 0x6021216021303186602121306310328160212130 box216_gram94_run0_eq (box216_gram94_run8_eq)

def box216_gram94 : Tree 12 := .close 10 0x6021216021303186602121306310328160212130
theorem box216_gram94_checked : box216_gram94.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram46_right = true :=
  Tree.checkToFrom_close_eq box216_gram94_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
