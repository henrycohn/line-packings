module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box11136_0_start : Option (Grid 12) := box11136_0_startRows.map Grid.ofRows
private theorem box11136_0_start_eq : (some (angleStart row11136Pattern row11136Cuts (203787883138514, 204526754952379))) = box11136_0_start := by decide +kernel

private def box11136_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_0_start.bind (run row11136Orientation.signs 5 0x321093a854b6214086b9))).map Grid.toRows)
private def box11136_0_gram0_run0 : Option (Grid 12) := box11136_0_gram0_run0Rows.map Grid.ofRows
private theorem box11136_0_gram0_run0_eq : (box11136_0_start.bind (run row11136Orientation.signs 5 0x321093a854b6214086b9)) = box11136_0_gram0_run0 := by decide +kernel

private theorem box11136_0_gram0_run : box11136_0_start.bind (run row11136Orientation.signs 5 0x321093a854b6214086b9) = box11136_0_gram0_run0 :=
  box11136_0_gram0_run0_eq

private def box11136_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_0_gram0_run0 0 0 4 7 (-123680246228921) false).map Grid.toRows)
private def box11136_0_gram0_left : Option (Grid 12) := box11136_0_gram0_leftRows.map Grid.ofRows
private theorem box11136_0_gram0_left_eq : splitChild? row11136Orientation.signs box11136_0_gram0_run0 0 0 4 7 (-123680246228921) false = box11136_0_gram0_left := by decide +kernel

private def box11136_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_0_gram0_run0 0 0 4 7 (-123680246228921) true).map Grid.toRows)
private def box11136_0_gram0_right : Option (Grid 12) := box11136_0_gram0_rightRows.map Grid.ofRows
private theorem box11136_0_gram0_right_eq : splitChild? row11136Orientation.signs box11136_0_gram0_run0 0 0 4 7 (-123680246228921) true = box11136_0_gram0_right := by decide +kernel

private def box11136_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_0_gram0_left.bind (run row11136Orientation.signs 3 0x829692434397))).map Grid.toRows)
private def box11136_0_gram1_run0 : Option (Grid 12) := box11136_0_gram1_run0Rows.map Grid.ofRows
private theorem box11136_0_gram1_run0_eq : (box11136_0_gram0_left.bind (run row11136Orientation.signs 3 0x829692434397)) = box11136_0_gram1_run0 := by decide +kernel

private theorem box11136_0_gram1_run : box11136_0_gram0_left.bind (run row11136Orientation.signs 3 0x829692434397) = box11136_0_gram1_run0 :=
  box11136_0_gram1_run0_eq

private def box11136_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_0_gram1_run0 0 0 4 7 (-164103500590650) false).map Grid.toRows)
private def box11136_0_gram1_left : Option (Grid 12) := box11136_0_gram1_leftRows.map Grid.ofRows
private theorem box11136_0_gram1_left_eq : splitChild? row11136Orientation.signs box11136_0_gram1_run0 0 0 4 7 (-164103500590650) false = box11136_0_gram1_left := by decide +kernel

private def box11136_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_0_gram1_run0 0 0 4 7 (-164103500590650) true).map Grid.toRows)
private def box11136_0_gram1_right : Option (Grid 12) := box11136_0_gram1_rightRows.map Grid.ofRows
private theorem box11136_0_gram1_right_eq : splitChild? row11136Orientation.signs box11136_0_gram1_run0 0 0 4 7 (-164103500590650) true = box11136_0_gram1_right := by decide +kernel

private def box11136_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_0_gram1_left.bind (run row11136Orientation.signs 20 0xb08660b4b0544053504353425042403186a953b7b4a754a753a7a697a3974397a674b37497644371))).map Grid.toRows)
private def box11136_0_gram2_run0 : Option (Grid 12) := box11136_0_gram2_run0Rows.map Grid.ofRows
private theorem box11136_0_gram2_run0_eq : (box11136_0_gram1_left.bind (run row11136Orientation.signs 20 0xb08660b4b0544053504353425042403186a953b7b4a754a753a7a697a3974397a674b37497644371)) = box11136_0_gram2_run0 := by decide +kernel

private theorem box11136_0_gram2_run : box11136_0_gram1_left.bind (run row11136Orientation.signs 20 0xb08660b4b0544053504353425042403186a953b7b4a754a753a7a697a3974397a674b37497644371) = box11136_0_gram2_run0 :=
  box11136_0_gram2_run0_eq

def box11136_0_gram2 : Tree 12 := .close 20 0xb08660b4b0544053504353425042403186a953b7b4a754a753a7a697a3974397a674b37497644371
private theorem box11136_0_gram2_checked : box11136_0_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_0_gram2_run (by decide +kernel)

private def box11136_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_0_gram1_right.bind (run row11136Orientation.signs 14 0x312032a8a39782b62176a2b5b254725486a9b698b9a754a7a6749764))).map Grid.toRows)
private def box11136_0_gram3_run0 : Option (Grid 12) := box11136_0_gram3_run0Rows.map Grid.ofRows
private theorem box11136_0_gram3_run0_eq : (box11136_0_gram1_right.bind (run row11136Orientation.signs 14 0x312032a8a39782b62176a2b5b254725486a9b698b9a754a7a6749764)) = box11136_0_gram3_run0 := by decide +kernel

private theorem box11136_0_gram3_run : box11136_0_gram1_right.bind (run row11136Orientation.signs 14 0x312032a8a39782b62176a2b5b254725486a9b698b9a754a7a6749764) = box11136_0_gram3_run0 :=
  box11136_0_gram3_run0_eq

def box11136_0_gram3 : Tree 12 := .close 14 0x312032a8a39782b62176a2b5b254725486a9b698b9a754a7a6749764
private theorem box11136_0_gram3_checked : box11136_0_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11136_0_gram3_run (by decide +kernel)

def box11136_0_gram1 : Tree 12 := .split 3 0x829692434397 4 7 (-164103500590650) box11136_0_gram2 box11136_0_gram3
private theorem box11136_0_gram1_checked : box11136_0_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_0_gram1_run box11136_0_gram1_left_eq box11136_0_gram1_right_eq box11136_0_gram2_checked box11136_0_gram3_checked

private theorem box11136_0_gram4_run : box11136_0_gram0_right.bind (run row11136Orientation.signs 0 0x0) = box11136_0_gram0_right :=
  run_from_zero row11136Orientation.signs 0 box11136_0_gram0_right

private def box11136_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_0_gram0_right 0 0 4 7 (-84539150579063) false).map Grid.toRows)
private def box11136_0_gram4_left : Option (Grid 12) := box11136_0_gram4_leftRows.map Grid.ofRows
private theorem box11136_0_gram4_left_eq : splitChild? row11136Orientation.signs box11136_0_gram0_right 0 0 4 7 (-84539150579063) false = box11136_0_gram4_left := by decide +kernel

private def box11136_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_0_gram0_right 0 0 4 7 (-84539150579063) true).map Grid.toRows)
private def box11136_0_gram4_right : Option (Grid 12) := box11136_0_gram4_rightRows.map Grid.ofRows
private theorem box11136_0_gram4_right_eq : splitChild? row11136Orientation.signs box11136_0_gram0_right 0 0 4 7 (-84539150579063) true = box11136_0_gram4_right := by decide +kernel

private def box11136_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_0_gram4_left.bind (run row11136Orientation.signs 18 0x64b9b698b4a774b6b986b96486a9b698a6b7b964b698b964a964b698b9a7b4a7a6749764))).map Grid.toRows)
private def box11136_0_gram5_run0 : Option (Grid 12) := box11136_0_gram5_run0Rows.map Grid.ofRows
private theorem box11136_0_gram5_run0_eq : (box11136_0_gram4_left.bind (run row11136Orientation.signs 18 0x64b9b698b4a774b6b986b96486a9b698a6b7b964b698b964a964b698b9a7b4a7a6749764)) = box11136_0_gram5_run0 := by decide +kernel

private theorem box11136_0_gram5_run : box11136_0_gram4_left.bind (run row11136Orientation.signs 18 0x64b9b698b4a774b6b986b96486a9b698a6b7b964b698b964a964b698b9a7b4a7a6749764) = box11136_0_gram5_run0 :=
  box11136_0_gram5_run0_eq

def box11136_0_gram5 : Tree 12 := .close 18 0x64b9b698b4a774b6b986b96486a9b698a6b7b964b698b964a964b698b9a7b4a7a6749764
private theorem box11136_0_gram5_checked : box11136_0_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11136_0_gram5_run (by decide +kernel)

private def box11136_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_0_gram4_right.bind (run row11136Orientation.signs 8 0x321032a92196a276a674927491747264))).map Grid.toRows)
private def box11136_0_gram6_run0 : Option (Grid 12) := box11136_0_gram6_run0Rows.map Grid.ofRows
private theorem box11136_0_gram6_run0_eq : (box11136_0_gram4_right.bind (run row11136Orientation.signs 8 0x321032a92196a276a674927491747264)) = box11136_0_gram6_run0 := by decide +kernel

private theorem box11136_0_gram6_run : box11136_0_gram4_right.bind (run row11136Orientation.signs 8 0x321032a92196a276a674927491747264) = box11136_0_gram6_run0 :=
  box11136_0_gram6_run0_eq

def box11136_0_gram6 : Tree 12 := .close 8 0x321032a92196a276a674927491747264
private theorem box11136_0_gram6_checked : box11136_0_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box11136_0_gram6_run (by decide +kernel)

def box11136_0_gram4 : Tree 12 := .split 0 0x0 4 7 (-84539150579063) box11136_0_gram5 box11136_0_gram6
private theorem box11136_0_gram4_checked : box11136_0_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_0_gram4_run box11136_0_gram4_left_eq box11136_0_gram4_right_eq box11136_0_gram5_checked box11136_0_gram6_checked

def box11136_0_gram0 : Tree 12 := .split 5 0x321093a854b6214086b9 4 7 (-123680246228921) box11136_0_gram1 box11136_0_gram4
private theorem box11136_0_gram0_checked : box11136_0_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_0_start = true :=
  Tree.checkToFrom_split_eq box11136_0_gram0_run box11136_0_gram0_left_eq box11136_0_gram0_right_eq box11136_0_gram1_checked box11136_0_gram4_checked

def box11136_0 : CoherenceTree 12 := .box box11136_0_gram0

theorem box11136_0_checked : box11136_0.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box11136_0_gram0)
    box11136_0_start_eq box11136_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
