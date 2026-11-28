module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19787 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19787_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19787Pattern row19787Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box19787_0_start : Option (Grid 12) := box19787_0_startRows.map Grid.ofRows
private theorem box19787_0_start_eq : (some (angleStart row19787Pattern row19787Cuts (203787883138514, 204157319045446))) = box19787_0_start := by decide +kernel

private def box19787_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_0_start.bind (run row19787Orientation.signs 15 0x2153a1522130321021532130321021532130321021532130321021302153))).map Grid.toRows)
private def box19787_0_gram0_run0 : Option (Grid 12) := box19787_0_gram0_run0Rows.map Grid.ofRows
private theorem box19787_0_gram0_run0_eq : (box19787_0_start.bind (run row19787Orientation.signs 15 0x2153a1522130321021532130321021532130321021532130321021302153)) = box19787_0_gram0_run0 := by decide +kernel

private theorem box19787_0_gram0_run : box19787_0_start.bind (run row19787Orientation.signs 15 0x2153a1522130321021532130321021532130321021532130321021302153) = box19787_0_gram0_run0 :=
  box19787_0_gram0_run0_eq

private def box19787_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_0_gram0_run0 0 0 3 10 (-104174497601607) false).map Grid.toRows)
private def box19787_0_gram0_left : Option (Grid 12) := box19787_0_gram0_leftRows.map Grid.ofRows
private theorem box19787_0_gram0_left_eq : splitChild? row19787Orientation.signs box19787_0_gram0_run0 0 0 3 10 (-104174497601607) false = box19787_0_gram0_left := by decide +kernel

private def box19787_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_0_gram0_run0 0 0 3 10 (-104174497601607) true).map Grid.toRows)
private def box19787_0_gram0_right : Option (Grid 12) := box19787_0_gram0_rightRows.map Grid.ofRows
private theorem box19787_0_gram0_right_eq : splitChild? row19787Orientation.signs box19787_0_gram0_run0 0 0 3 10 (-104174497601607) true = box19787_0_gram0_right := by decide +kernel

private def box19787_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_0_gram0_left.bind (run row19787Orientation.signs 13 0xb35232b1b23121303210b3a821a5ba53a352a132b32121303210))).map Grid.toRows)
private def box19787_0_gram1_run0 : Option (Grid 12) := box19787_0_gram1_run0Rows.map Grid.ofRows
private theorem box19787_0_gram1_run0_eq : (box19787_0_gram0_left.bind (run row19787Orientation.signs 13 0xb35232b1b23121303210b3a821a5ba53a352a132b32121303210)) = box19787_0_gram1_run0 := by decide +kernel

private theorem box19787_0_gram1_run : box19787_0_gram0_left.bind (run row19787Orientation.signs 13 0xb35232b1b23121303210b3a821a5ba53a352a132b32121303210) = box19787_0_gram1_run0 :=
  box19787_0_gram1_run0_eq

def box19787_0_gram1 : Tree 12 := .close 13 0xb35232b1b23121303210b3a821a5ba53a352a132b32121303210
private theorem box19787_0_gram1_checked : box19787_0_gram1.checkToFrom row19787Orientation.signs (fun _ => false) box19787_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box19787_0_gram1_run (by decide +kernel)

private def box19787_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_0_gram0_right.bind (run row19787Orientation.signs 32 0xb183b35281b03210b2a8b0842153b052b481b271ba2150212180821032102153a13281322180321082b581b38573827372532153b352b27121303210b7a887a37253ba2121303210))).map Grid.toRows)
private def box19787_0_gram2_run0 : Option (Grid 12) := box19787_0_gram2_run0Rows.map Grid.ofRows
private theorem box19787_0_gram2_run0_eq : (box19787_0_gram0_right.bind (run row19787Orientation.signs 32 0xb183b35281b03210b2a8b0842153b052b481b271ba2150212180821032102153a13281322180321082b581b38573827372532153b352b27121303210b7a887a37253ba2121303210)) = box19787_0_gram2_run0 := by decide +kernel

private def box19787_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_0_gram2_run0.bind (run row19787Orientation.signs 4 0xb183b35281b03210))).map Grid.toRows)
private def box19787_0_gram2_run32 : Option (Grid 12) := box19787_0_gram2_run32Rows.map Grid.ofRows
private theorem box19787_0_gram2_run32_eq : (box19787_0_gram2_run0.bind (run row19787Orientation.signs 4 0xb183b35281b03210)) = box19787_0_gram2_run32 := by decide +kernel

private theorem box19787_0_gram2_run : box19787_0_gram0_right.bind (run row19787Orientation.signs 36 0xb183b35281b03210b2a8b0842153b052b481b271ba2150212180821032102153a13281322180321082b581b38573827372532153b352b27121303210b7a887a37253ba2121303210) = box19787_0_gram2_run32 :=
  run_from_eq row19787Orientation.signs 32 4 0xb183b35281b03210b2a8b0842153b052b481b271ba2150212180821032102153a13281322180321082b581b38573827372532153b352b27121303210b7a887a37253ba2121303210 box19787_0_gram2_run0_eq (box19787_0_gram2_run32_eq)

def box19787_0_gram2 : Tree 12 := .close 36 0xb183b35281b03210b2a8b0842153b052b481b271ba2150212180821032102153a13281322180321082b581b38573827372532153b352b27121303210b7a887a37253ba2121303210
private theorem box19787_0_gram2_checked : box19787_0_gram2.checkToFrom row19787Orientation.signs (fun _ => false) box19787_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box19787_0_gram2_run (by decide +kernel)

def box19787_0_gram0 : Tree 12 := .split 15 0x2153a1522130321021532130321021532130321021532130321021302153 3 10 (-104174497601607) box19787_0_gram1 box19787_0_gram2
private theorem box19787_0_gram0_checked : box19787_0_gram0.checkToFrom row19787Orientation.signs (fun _ => false) box19787_0_start = true :=
  Tree.checkToFrom_split_eq box19787_0_gram0_run box19787_0_gram0_left_eq box19787_0_gram0_right_eq box19787_0_gram1_checked box19787_0_gram2_checked

def box19787_0 : CoherenceTree 12 := .box box19787_0_gram0

theorem box19787_0_checked : box19787_0.withAngles row19787Pattern row19787Orientation.signs row19787Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19787Pattern) (s := row19787Orientation.signs) (cuts := row19787Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box19787_0_gram0)
    box19787_0_start_eq box19787_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
