module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box11136_1_start : Option (Grid 12) := box11136_1_startRows.map Grid.ofRows
private theorem box11136_1_start_eq : (some (angleStart row11136Pattern row11136Cuts (204526754952379, 205265626766245))) = box11136_1_start := by decide +kernel

private def box11136_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_1_start.bind (run row11136Orientation.signs 5 0x214086b993a853a754b6))).map Grid.toRows)
private def box11136_1_gram0_run0 : Option (Grid 12) := box11136_1_gram0_run0Rows.map Grid.ofRows
private theorem box11136_1_gram0_run0_eq : (box11136_1_start.bind (run row11136Orientation.signs 5 0x214086b993a853a754b6)) = box11136_1_gram0_run0 := by decide +kernel

private theorem box11136_1_gram0_run : box11136_1_start.bind (run row11136Orientation.signs 5 0x214086b993a853a754b6) = box11136_1_gram0_run0 :=
  box11136_1_gram0_run0_eq

private def box11136_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_1_gram0_run0 0 0 4 7 (-124936360520233) false).map Grid.toRows)
private def box11136_1_gram0_left : Option (Grid 12) := box11136_1_gram0_leftRows.map Grid.ofRows
private theorem box11136_1_gram0_left_eq : splitChild? row11136Orientation.signs box11136_1_gram0_run0 0 0 4 7 (-124936360520233) false = box11136_1_gram0_left := by decide +kernel

private def box11136_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_1_gram0_run0 0 0 4 7 (-124936360520233) true).map Grid.toRows)
private def box11136_1_gram0_right : Option (Grid 12) := box11136_1_gram0_rightRows.map Grid.ofRows
private theorem box11136_1_gram0_right_eq : splitChild? row11136Orientation.signs box11136_1_gram0_run0 0 0 4 7 (-124936360520233) true = box11136_1_gram0_right := by decide +kernel

private def box11136_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_1_gram0_left.bind (run row11136Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11136_1_gram1_run0 : Option (Grid 12) := box11136_1_gram1_run0Rows.map Grid.ofRows
private theorem box11136_1_gram1_run0_eq : (box11136_1_gram0_left.bind (run row11136Orientation.signs 3 0x321021404031)) = box11136_1_gram1_run0 := by decide +kernel

private theorem box11136_1_gram1_run : box11136_1_gram0_left.bind (run row11136Orientation.signs 3 0x321021404031) = box11136_1_gram1_run0 :=
  box11136_1_gram1_run0_eq

private def box11136_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_1_gram1_run0 0 0 4 7 (-165100993643239) false).map Grid.toRows)
private def box11136_1_gram1_left : Option (Grid 12) := box11136_1_gram1_leftRows.map Grid.ofRows
private theorem box11136_1_gram1_left_eq : splitChild? row11136Orientation.signs box11136_1_gram1_run0 0 0 4 7 (-165100993643239) false = box11136_1_gram1_left := by decide +kernel

private def box11136_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_1_gram1_run0 0 0 4 7 (-165100993643239) true).map Grid.toRows)
private def box11136_1_gram1_right : Option (Grid 12) := box11136_1_gram1_rightRows.map Grid.ofRows
private theorem box11136_1_gram1_right_eq : splitChild? row11136Orientation.signs box11136_1_gram1_run0 0 0 4 7 (-165100993643239) true = box11136_1_gram1_right := by decide +kernel

private def box11136_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_1_gram1_left.bind (run row11136Orientation.signs 20 0x321021b6b186b254325486a9b19853b7b9a754a7a6978194a674b374b1749174976484a391434371))).map Grid.toRows)
private def box11136_1_gram2_run0 : Option (Grid 12) := box11136_1_gram2_run0Rows.map Grid.ofRows
private theorem box11136_1_gram2_run0_eq : (box11136_1_gram1_left.bind (run row11136Orientation.signs 20 0x321021b6b186b254325486a9b19853b7b9a754a7a6978194a674b374b1749174976484a391434371)) = box11136_1_gram2_run0 := by decide +kernel

private theorem box11136_1_gram2_run : box11136_1_gram1_left.bind (run row11136Orientation.signs 20 0x321021b6b186b254325486a9b19853b7b9a754a7a6978194a674b374b1749174976484a391434371) = box11136_1_gram2_run0 :=
  box11136_1_gram2_run0_eq

def box11136_1_gram2 : Tree 12 := .close 20 0x321021b6b186b254325486a9b19853b7b9a754a7a6978194a674b374b1749174976484a391434371
private theorem box11136_1_gram2_checked : box11136_1_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_1_gram2_run (by decide +kernel)

private def box11136_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_1_gram1_right.bind (run row11136Orientation.signs 32 0xa15451a3a18354727452814251427261213032a8a39784b682b6849682964276a2b5b25472548193924386a993a8b698b9a7b4a754a753a7a3974397a6749764))).map Grid.toRows)
private def box11136_1_gram3_run0 : Option (Grid 12) := box11136_1_gram3_run0Rows.map Grid.ofRows
private theorem box11136_1_gram3_run0_eq : (box11136_1_gram1_right.bind (run row11136Orientation.signs 32 0xa15451a3a18354727452814251427261213032a8a39784b682b6849682964276a2b5b25472548193924386a993a8b698b9a7b4a754a753a7a3974397a6749764)) = box11136_1_gram3_run0 := by decide +kernel

private theorem box11136_1_gram3_run : box11136_1_gram1_right.bind (run row11136Orientation.signs 32 0xa15451a3a18354727452814251427261213032a8a39784b682b6849682964276a2b5b25472548193924386a993a8b698b9a7b4a754a753a7a3974397a6749764) = box11136_1_gram3_run0 :=
  box11136_1_gram3_run0_eq

def box11136_1_gram3 : Tree 12 := .close 32 0xa15451a3a18354727452814251427261213032a8a39784b682b6849682964276a2b5b25472548193924386a993a8b698b9a7b4a754a753a7a3974397a6749764
private theorem box11136_1_gram3_checked : box11136_1_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box11136_1_gram3_run (by decide +kernel)

def box11136_1_gram1 : Tree 12 := .split 3 0x321021404031 4 7 (-165100993643239) box11136_1_gram2 box11136_1_gram3
private theorem box11136_1_gram1_checked : box11136_1_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_1_gram1_run box11136_1_gram1_left_eq box11136_1_gram1_right_eq box11136_1_gram2_checked box11136_1_gram3_checked

private def box11136_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_1_gram0_right.bind (run row11136Orientation.signs 3 0xa67565a7a674))).map Grid.toRows)
private def box11136_1_gram4_run0 : Option (Grid 12) := box11136_1_gram4_run0Rows.map Grid.ofRows
private theorem box11136_1_gram4_run0_eq : (box11136_1_gram0_right.bind (run row11136Orientation.signs 3 0xa67565a7a674)) = box11136_1_gram4_run0 := by decide +kernel

private theorem box11136_1_gram4_run : box11136_1_gram0_right.bind (run row11136Orientation.signs 3 0xa67565a7a674) = box11136_1_gram4_run0 :=
  box11136_1_gram4_run0_eq

private def box11136_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_1_gram4_run0 0 0 4 7 (-87940325767753) false).map Grid.toRows)
private def box11136_1_gram4_left : Option (Grid 12) := box11136_1_gram4_leftRows.map Grid.ofRows
private theorem box11136_1_gram4_left_eq : splitChild? row11136Orientation.signs box11136_1_gram4_run0 0 0 4 7 (-87940325767753) false = box11136_1_gram4_left := by decide +kernel

private def box11136_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_1_gram4_run0 0 0 4 7 (-87940325767753) true).map Grid.toRows)
private def box11136_1_gram4_right : Option (Grid 12) := box11136_1_gram4_rightRows.map Grid.ofRows
private theorem box11136_1_gram4_right_eq : splitChild? row11136Orientation.signs box11136_1_gram4_run0 0 0 4 7 (-87940325767753) true = box11136_1_gram4_right := by decide +kernel

private def box11136_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_1_gram4_left.bind (run row11136Orientation.signs 20 0x64b9b698b4a774b6b986b96486a9b698a6b7b964a964b698a6b7b964b698b9a7b4a7a674a9649764))).map Grid.toRows)
private def box11136_1_gram5_run0 : Option (Grid 12) := box11136_1_gram5_run0Rows.map Grid.ofRows
private theorem box11136_1_gram5_run0_eq : (box11136_1_gram4_left.bind (run row11136Orientation.signs 20 0x64b9b698b4a774b6b986b96486a9b698a6b7b964a964b698a6b7b964b698b9a7b4a7a674a9649764)) = box11136_1_gram5_run0 := by decide +kernel

private theorem box11136_1_gram5_run : box11136_1_gram4_left.bind (run row11136Orientation.signs 20 0x64b9b698b4a774b6b986b96486a9b698a6b7b964a964b698a6b7b964b698b9a7b4a7a674a9649764) = box11136_1_gram5_run0 :=
  box11136_1_gram5_run0_eq

def box11136_1_gram5 : Tree 12 := .close 20 0x64b9b698b4a774b6b986b96486a9b698a6b7b964a964b698a6b7b964b698b9a7b4a7a674a9649764
private theorem box11136_1_gram5_checked : box11136_1_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11136_1_gram5_run (by decide +kernel)

private def box11136_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_1_gram4_right.bind (run row11136Orientation.signs 10 0x321032a993a82196a276a67492749174a9647264))).map Grid.toRows)
private def box11136_1_gram6_run0 : Option (Grid 12) := box11136_1_gram6_run0Rows.map Grid.ofRows
private theorem box11136_1_gram6_run0_eq : (box11136_1_gram4_right.bind (run row11136Orientation.signs 10 0x321032a993a82196a276a67492749174a9647264)) = box11136_1_gram6_run0 := by decide +kernel

private theorem box11136_1_gram6_run : box11136_1_gram4_right.bind (run row11136Orientation.signs 10 0x321032a993a82196a276a67492749174a9647264) = box11136_1_gram6_run0 :=
  box11136_1_gram6_run0_eq

def box11136_1_gram6 : Tree 12 := .close 10 0x321032a993a82196a276a67492749174a9647264
private theorem box11136_1_gram6_checked : box11136_1_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11136_1_gram6_run (by decide +kernel)

def box11136_1_gram4 : Tree 12 := .split 3 0xa67565a7a674 4 7 (-87940325767753) box11136_1_gram5 box11136_1_gram6
private theorem box11136_1_gram4_checked : box11136_1_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_1_gram4_run box11136_1_gram4_left_eq box11136_1_gram4_right_eq box11136_1_gram5_checked box11136_1_gram6_checked

def box11136_1_gram0 : Tree 12 := .split 5 0x214086b993a853a754b6 4 7 (-124936360520233) box11136_1_gram1 box11136_1_gram4
private theorem box11136_1_gram0_checked : box11136_1_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_1_start = true :=
  Tree.checkToFrom_split_eq box11136_1_gram0_run box11136_1_gram0_left_eq box11136_1_gram0_right_eq box11136_1_gram1_checked box11136_1_gram4_checked

def box11136_1 : CoherenceTree 12 := .box box11136_1_gram0

theorem box11136_1_checked : box11136_1.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box11136_1_gram0)
    box11136_1_start_eq box11136_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
