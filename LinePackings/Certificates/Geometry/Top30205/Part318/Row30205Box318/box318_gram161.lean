module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

/-! # Gram and frame checks on coherence interval 318
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box318_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box318_gram153_right.bind (run signs 12 0x635253b732b6b296926595b365b395436582543131208210))).map Grid.toRows)
private def box318_gram161_run0 : Option (Grid 12) := box318_gram161_run0Rows.map Grid.ofRows
private theorem box318_gram161_run0_eq : (box318_gram153_right.bind (run signs 12 0x635253b732b6b296926595b365b395436582543131208210)) = box318_gram161_run0 := by decide +kernel

private theorem box318_gram161_run : box318_gram153_right.bind (run signs 12 0x635253b732b6b296926595b365b395436582543131208210) = box318_gram161_run0 :=
  box318_gram161_run0_eq

def box318_gram161 : Tree 12 := .close 12 0x635253b732b6b296926595b365b395436582543131208210
theorem box318_gram161_checked : box318_gram161.checkToFrom signs ((TwelveFrame.finish placements) bounds318) box318_gram153_right = true :=
  Tree.checkToFrom_close_eq box318_gram161_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
