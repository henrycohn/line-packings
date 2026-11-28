module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box218.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box218.Bounds

/-! # Motion replay on coherence interval 218
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box218_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram46_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box218_gram94_run0 : Option (Grid 12) := box218_gram94_run0Rows.map Grid.ofRows
private theorem box218_gram94_run0_eq : (box218_gram46_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box218_gram94_run0 := by decide +kernel

private theorem box218_gram94_run : box218_gram46_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box218_gram94_run0 :=
  box218_gram94_run0_eq

def box218_gram94 : Tree 12 := .close 4 0x6210602121303281
theorem box218_gram94_checked : box218_gram94.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram46_right = true :=
  Tree.checkToFrom_close_eq box218_gram94_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
