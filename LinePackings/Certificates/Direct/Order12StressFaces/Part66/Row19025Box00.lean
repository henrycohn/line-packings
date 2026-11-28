module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box19025_0_start : Option (Grid 12) := box19025_0_startRows.map Grid.ofRows
private theorem box19025_0_start_eq : (some (angleStart row19025Pattern row19025Cuts (203787883138514, 204157319045446))) = box19025_0_start := by decide +kernel

private def box19025_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_start.bind (run row19025Orientation.signs 14 0x21538230213032102153a15221303210215321303210215321303210))).map Grid.toRows)
private def box19025_0_gram0_run0 : Option (Grid 12) := box19025_0_gram0_run0Rows.map Grid.ofRows
private theorem box19025_0_gram0_run0_eq : (box19025_0_start.bind (run row19025Orientation.signs 14 0x21538230213032102153a15221303210215321303210215321303210)) = box19025_0_gram0_run0 := by decide +kernel

private theorem box19025_0_gram0_run : box19025_0_start.bind (run row19025Orientation.signs 14 0x21538230213032102153a15221303210215321303210215321303210) = box19025_0_gram0_run0 :=
  box19025_0_gram0_run0_eq

private def box19025_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram0_run0 0 0 1 10 (125882191798788) false).map Grid.toRows)
private def box19025_0_gram0_left : Option (Grid 12) := box19025_0_gram0_leftRows.map Grid.ofRows
private theorem box19025_0_gram0_left_eq : splitChild? row19025Orientation.signs box19025_0_gram0_run0 0 0 1 10 (125882191798788) false = box19025_0_gram0_left := by decide +kernel

private def box19025_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram0_run0 0 0 1 10 (125882191798788) true).map Grid.toRows)
private def box19025_0_gram0_right : Option (Grid 12) := box19025_0_gram0_rightRows.map Grid.ofRows
private theorem box19025_0_gram0_right_eq : splitChild? row19025Orientation.signs box19025_0_gram0_run0 0 0 1 10 (125882191798788) true = box19025_0_gram0_right := by decide +kernel

private def box19025_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram0_left.bind (run row19025Orientation.signs 17 0xa2b3ba73b352b231a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210))).map Grid.toRows)
private def box19025_0_gram1_run0 : Option (Grid 12) := box19025_0_gram1_run0Rows.map Grid.ofRows
private theorem box19025_0_gram1_run0_eq : (box19025_0_gram0_left.bind (run row19025Orientation.signs 17 0xa2b3ba73b352b231a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210)) = box19025_0_gram1_run0 := by decide +kernel

private theorem box19025_0_gram1_run : box19025_0_gram0_left.bind (run row19025Orientation.signs 17 0xa2b3ba73b352b231a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210) = box19025_0_gram1_run0 :=
  box19025_0_gram1_run0_eq

def box19025_0_gram1 : Tree 12 := .close 17 0xa2b3ba73b352b231a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210
private theorem box19025_0_gram1_checked : box19025_0_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_0_gram1_run (by decide +kernel)

private def box19025_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram0_right.bind (run row19025Orientation.signs 15 0xb35260523210b28582532153a3215480213032102153ba71502121303210))).map Grid.toRows)
private def box19025_0_gram2_run0 : Option (Grid 12) := box19025_0_gram2_run0Rows.map Grid.ofRows
private theorem box19025_0_gram2_run0_eq : (box19025_0_gram0_right.bind (run row19025Orientation.signs 15 0xb35260523210b28582532153a3215480213032102153ba71502121303210)) = box19025_0_gram2_run0 := by decide +kernel

private theorem box19025_0_gram2_run : box19025_0_gram0_right.bind (run row19025Orientation.signs 15 0xb35260523210b28582532153a3215480213032102153ba71502121303210) = box19025_0_gram2_run0 :=
  box19025_0_gram2_run0_eq

private def box19025_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram2_run0 0 0 3 10 (-68694333691572) false).map Grid.toRows)
private def box19025_0_gram2_left : Option (Grid 12) := box19025_0_gram2_leftRows.map Grid.ofRows
private theorem box19025_0_gram2_left_eq : splitChild? row19025Orientation.signs box19025_0_gram2_run0 0 0 3 10 (-68694333691572) false = box19025_0_gram2_left := by decide +kernel

private def box19025_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram2_run0 0 0 3 10 (-68694333691572) true).map Grid.toRows)
private def box19025_0_gram2_right : Option (Grid 12) := box19025_0_gram2_rightRows.map Grid.ofRows
private theorem box19025_0_gram2_right_eq : splitChild? row19025Orientation.signs box19025_0_gram2_run0 0 0 3 10 (-68694333691572) true = box19025_0_gram2_right := by decide +kernel

private def box19025_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram2_left.bind (run row19025Orientation.signs 12 0x32baa3b7b3a7a2b5b2a3ba73b352ba32b231b3a7b1a5a132))).map Grid.toRows)
private def box19025_0_gram3_run0 : Option (Grid 12) := box19025_0_gram3_run0Rows.map Grid.ofRows
private theorem box19025_0_gram3_run0_eq : (box19025_0_gram2_left.bind (run row19025Orientation.signs 12 0x32baa3b7b3a7a2b5b2a3ba73b352ba32b231b3a7b1a5a132)) = box19025_0_gram3_run0 := by decide +kernel

private theorem box19025_0_gram3_run : box19025_0_gram2_left.bind (run row19025Orientation.signs 12 0x32baa3b7b3a7a2b5b2a3ba73b352ba32b231b3a7b1a5a132) = box19025_0_gram3_run0 :=
  box19025_0_gram3_run0_eq

def box19025_0_gram3 : Tree 12 := .close 12 0x32baa3b7b3a7a2b5b2a3ba73b352ba32b231b3a7b1a5a132
private theorem box19025_0_gram3_checked : box19025_0_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_0_gram3_run (by decide +kernel)

private def box19025_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram2_right.bind (run row19025Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box19025_0_gram4_run0 : Option (Grid 12) := box19025_0_gram4_run0Rows.map Grid.ofRows
private theorem box19025_0_gram4_run0_eq : (box19025_0_gram2_right.bind (run row19025Orientation.signs 1 0x63a7)) = box19025_0_gram4_run0 := by decide +kernel

private theorem box19025_0_gram4_run : box19025_0_gram2_right.bind (run row19025Orientation.signs 1 0x63a7) = box19025_0_gram4_run0 :=
  box19025_0_gram4_run0_eq

private def box19025_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram4_run0 0 0 1 10 (165019755422117) false).map Grid.toRows)
private def box19025_0_gram4_left : Option (Grid 12) := box19025_0_gram4_leftRows.map Grid.ofRows
private theorem box19025_0_gram4_left_eq : splitChild? row19025Orientation.signs box19025_0_gram4_run0 0 0 1 10 (165019755422117) false = box19025_0_gram4_left := by decide +kernel

private def box19025_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram4_run0 0 0 1 10 (165019755422117) true).map Grid.toRows)
private def box19025_0_gram4_right : Option (Grid 12) := box19025_0_gram4_rightRows.map Grid.ofRows
private theorem box19025_0_gram4_right_eq : splitChild? row19025Orientation.signs box19025_0_gram4_run0 0 0 1 10 (165019755422117) true = box19025_0_gram4_right := by decide +kernel

private def box19025_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram4_left.bind (run row19025Orientation.signs 5 0x4251b1a554a1a051ba21))).map Grid.toRows)
private def box19025_0_gram5_run0 : Option (Grid 12) := box19025_0_gram5_run0Rows.map Grid.ofRows
private theorem box19025_0_gram5_run0_eq : (box19025_0_gram4_left.bind (run row19025Orientation.signs 5 0x4251b1a554a1a051ba21)) = box19025_0_gram5_run0 := by decide +kernel

private theorem box19025_0_gram5_run : box19025_0_gram4_left.bind (run row19025Orientation.signs 5 0x4251b1a554a1a051ba21) = box19025_0_gram5_run0 :=
  box19025_0_gram5_run0_eq

private def box19025_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram5_run0 0 0 3 10 (-41152105882741) false).map Grid.toRows)
private def box19025_0_gram5_left : Option (Grid 12) := box19025_0_gram5_leftRows.map Grid.ofRows
private theorem box19025_0_gram5_left_eq : splitChild? row19025Orientation.signs box19025_0_gram5_run0 0 0 3 10 (-41152105882741) false = box19025_0_gram5_left := by decide +kernel

private def box19025_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram5_run0 0 0 3 10 (-41152105882741) true).map Grid.toRows)
private def box19025_0_gram5_right : Option (Grid 12) := box19025_0_gram5_rightRows.map Grid.ofRows
private theorem box19025_0_gram5_right_eq : splitChild? row19025Orientation.signs box19025_0_gram5_run0 0 0 3 10 (-41152105882741) true = box19025_0_gram5_right := by decide +kernel

private def box19025_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram5_left.bind (run row19025Orientation.signs 27 0x80b68673607360b263726072b052763272b170b1b03163b8b3a7b1a587b3b2a3ba73b352b052ba32b23172a086708730b3a772a370a3))).map Grid.toRows)
private def box19025_0_gram6_run0 : Option (Grid 12) := box19025_0_gram6_run0Rows.map Grid.ofRows
private theorem box19025_0_gram6_run0_eq : (box19025_0_gram5_left.bind (run row19025Orientation.signs 27 0x80b68673607360b263726072b052763272b170b1b03163b8b3a7b1a587b3b2a3ba73b352b052ba32b23172a086708730b3a772a370a3)) = box19025_0_gram6_run0 := by decide +kernel

private theorem box19025_0_gram6_run : box19025_0_gram5_left.bind (run row19025Orientation.signs 27 0x80b68673607360b263726072b052763272b170b1b03163b8b3a7b1a587b3b2a3ba73b352b052ba32b23172a086708730b3a772a370a3) = box19025_0_gram6_run0 :=
  box19025_0_gram6_run0_eq

def box19025_0_gram6 : Tree 12 := .close 27 0x80b68673607360b263726072b052763272b170b1b03163b8b3a7b1a587b3b2a3ba73b352b052ba32b23172a086708730b3a772a370a3
private theorem box19025_0_gram6_checked : box19025_0_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box19025_0_gram6_run (by decide +kernel)

private def box19025_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram5_right.bind (run row19025Orientation.signs 13 0xa4323241432142a943a2a42142a992a6a480a6b7a853a873a253))).map Grid.toRows)
private def box19025_0_gram7_run0 : Option (Grid 12) := box19025_0_gram7_run0Rows.map Grid.ofRows
private theorem box19025_0_gram7_run0_eq : (box19025_0_gram5_right.bind (run row19025Orientation.signs 13 0xa4323241432142a943a2a42142a992a6a480a6b7a853a873a253)) = box19025_0_gram7_run0 := by decide +kernel

private theorem box19025_0_gram7_run : box19025_0_gram5_right.bind (run row19025Orientation.signs 13 0xa4323241432142a943a2a42142a992a6a480a6b7a853a873a253) = box19025_0_gram7_run0 :=
  box19025_0_gram7_run0_eq

def box19025_0_gram7 : Tree 12 := .close 13 0xa4323241432142a943a2a42142a992a6a480a6b7a853a873a253
private theorem box19025_0_gram7_checked : box19025_0_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box19025_0_gram7_run (by decide +kernel)

def box19025_0_gram5 : Tree 12 := .split 5 0x4251b1a554a1a051ba21 3 10 (-41152105882741) box19025_0_gram6 box19025_0_gram7
private theorem box19025_0_gram5_checked : box19025_0_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box19025_0_gram5_run box19025_0_gram5_left_eq box19025_0_gram5_right_eq box19025_0_gram6_checked box19025_0_gram7_checked

private def box19025_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram4_right.bind (run row19025Orientation.signs 7 0x92a64251a6b754a1ba71a451a051))).map Grid.toRows)
private def box19025_0_gram8_run0 : Option (Grid 12) := box19025_0_gram8_run0Rows.map Grid.ofRows
private theorem box19025_0_gram8_run0_eq : (box19025_0_gram4_right.bind (run row19025Orientation.signs 7 0x92a64251a6b754a1ba71a451a051)) = box19025_0_gram8_run0 := by decide +kernel

private theorem box19025_0_gram8_run : box19025_0_gram4_right.bind (run row19025Orientation.signs 7 0x92a64251a6b754a1ba71a451a051) = box19025_0_gram8_run0 :=
  box19025_0_gram8_run0_eq

private def box19025_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram8_run0 0 0 3 10 (-40998500833548) false).map Grid.toRows)
private def box19025_0_gram8_left : Option (Grid 12) := box19025_0_gram8_leftRows.map Grid.ofRows
private theorem box19025_0_gram8_left_eq : splitChild? row19025Orientation.signs box19025_0_gram8_run0 0 0 3 10 (-40998500833548) false = box19025_0_gram8_left := by decide +kernel

private def box19025_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_0_gram8_run0 0 0 3 10 (-40998500833548) true).map Grid.toRows)
private def box19025_0_gram8_right : Option (Grid 12) := box19025_0_gram8_rightRows.map Grid.ofRows
private theorem box19025_0_gram8_right_eq : splitChild? row19025Orientation.signs box19025_0_gram8_run0 0 0 3 10 (-40998500833548) true = box19025_0_gram8_right := by decide +kernel

private def box19025_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram8_left.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_0_gram9_run0 : Option (Grid 12) := box19025_0_gram9_run0Rows.map Grid.ofRows
private theorem box19025_0_gram9_run0_eq : (box19025_0_gram8_left.bind (run row19025Orientation.signs 1 0xa031)) = box19025_0_gram9_run0 := by decide +kernel

private theorem box19025_0_gram9_run : box19025_0_gram8_left.bind (run row19025Orientation.signs 1 0xa031) = box19025_0_gram9_run0 :=
  box19025_0_gram9_run0_eq

def box19025_0_gram9 : Tree 12 := .close 1 0xa031
private theorem box19025_0_gram9_checked : box19025_0_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box19025_0_gram9_run (by decide +kernel)

private def box19025_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_0_gram8_right.bind (run row19025Orientation.signs 10 0x312032a882b686a0a840a853a04242a9a873a253))).map Grid.toRows)
private def box19025_0_gram10_run0 : Option (Grid 12) := box19025_0_gram10_run0Rows.map Grid.ofRows
private theorem box19025_0_gram10_run0_eq : (box19025_0_gram8_right.bind (run row19025Orientation.signs 10 0x312032a882b686a0a840a853a04242a9a873a253)) = box19025_0_gram10_run0 := by decide +kernel

private theorem box19025_0_gram10_run : box19025_0_gram8_right.bind (run row19025Orientation.signs 10 0x312032a882b686a0a840a853a04242a9a873a253) = box19025_0_gram10_run0 :=
  box19025_0_gram10_run0_eq

def box19025_0_gram10 : Tree 12 := .close 10 0x312032a882b686a0a840a853a04242a9a873a253
private theorem box19025_0_gram10_checked : box19025_0_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_0_gram10_run (by decide +kernel)

def box19025_0_gram8 : Tree 12 := .split 7 0x92a64251a6b754a1ba71a451a051 3 10 (-40998500833548) box19025_0_gram9 box19025_0_gram10
private theorem box19025_0_gram8_checked : box19025_0_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_0_gram8_run box19025_0_gram8_left_eq box19025_0_gram8_right_eq box19025_0_gram9_checked box19025_0_gram10_checked

def box19025_0_gram4 : Tree 12 := .split 1 0x63a7 1 10 (165019755422117) box19025_0_gram5 box19025_0_gram8
private theorem box19025_0_gram4_checked : box19025_0_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_0_gram4_run box19025_0_gram4_left_eq box19025_0_gram4_right_eq box19025_0_gram5_checked box19025_0_gram8_checked

def box19025_0_gram2 : Tree 12 := .split 15 0xb35260523210b28582532153a3215480213032102153ba71502121303210 3 10 (-68694333691572) box19025_0_gram3 box19025_0_gram4
private theorem box19025_0_gram2_checked : box19025_0_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_0_gram2_run box19025_0_gram2_left_eq box19025_0_gram2_right_eq box19025_0_gram3_checked box19025_0_gram4_checked

def box19025_0_gram0 : Tree 12 := .split 14 0x21538230213032102153a15221303210215321303210215321303210 1 10 (125882191798788) box19025_0_gram1 box19025_0_gram2
private theorem box19025_0_gram0_checked : box19025_0_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_0_start = true :=
  Tree.checkToFrom_split_eq box19025_0_gram0_run box19025_0_gram0_left_eq box19025_0_gram0_right_eq box19025_0_gram1_checked box19025_0_gram2_checked

def box19025_0 : CoherenceTree 12 := .box box19025_0_gram0

theorem box19025_0_checked : box19025_0.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box19025_0_gram0)
    box19025_0_start_eq box19025_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
