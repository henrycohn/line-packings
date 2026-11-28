module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box19025_2_start : Option (Grid 12) := box19025_2_startRows.map Grid.ofRows
private theorem box19025_2_start_eq : (some (angleStart row19025Pattern row19025Cuts (204526754952379, 204896190859312))) = box19025_2_start := by decide +kernel

private def box19025_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_start.bind (run row19025Orientation.signs 23 0x2153a15221303210215321303210823021303210215321303210215321303210215321303210a853215321303210))).map Grid.toRows)
private def box19025_2_gram0_run0 : Option (Grid 12) := box19025_2_gram0_run0Rows.map Grid.ofRows
private theorem box19025_2_gram0_run0_eq : (box19025_2_start.bind (run row19025Orientation.signs 23 0x2153a15221303210215321303210823021303210215321303210215321303210215321303210a853215321303210)) = box19025_2_gram0_run0 := by decide +kernel

private theorem box19025_2_gram0_run : box19025_2_start.bind (run row19025Orientation.signs 23 0x2153a15221303210215321303210823021303210215321303210215321303210215321303210a853215321303210) = box19025_2_gram0_run0 :=
  box19025_2_gram0_run0_eq

private def box19025_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram0_run0 0 0 1 10 (126494649676577) false).map Grid.toRows)
private def box19025_2_gram0_left : Option (Grid 12) := box19025_2_gram0_leftRows.map Grid.ofRows
private theorem box19025_2_gram0_left_eq : splitChild? row19025Orientation.signs box19025_2_gram0_run0 0 0 1 10 (126494649676577) false = box19025_2_gram0_left := by decide +kernel

private def box19025_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram0_run0 0 0 1 10 (126494649676577) true).map Grid.toRows)
private def box19025_2_gram0_right : Option (Grid 12) := box19025_2_gram0_rightRows.map Grid.ofRows
private theorem box19025_2_gram0_right_eq : splitChild? row19025Orientation.signs box19025_2_gram0_run0 0 0 1 10 (126494649676577) true = box19025_2_gram0_right := by decide +kernel

private def box19025_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram0_left.bind (run row19025Orientation.signs 22 0x32baa3b7b3a7a2b5b2a3ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210))).map Grid.toRows)
private def box19025_2_gram1_run0 : Option (Grid 12) := box19025_2_gram1_run0Rows.map Grid.ofRows
private theorem box19025_2_gram1_run0_eq : (box19025_2_gram0_left.bind (run row19025Orientation.signs 22 0x32baa3b7b3a7a2b5b2a3ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210)) = box19025_2_gram1_run0 := by decide +kernel

private theorem box19025_2_gram1_run : box19025_2_gram0_left.bind (run row19025Orientation.signs 22 0x32baa3b7b3a7a2b5b2a3ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210) = box19025_2_gram1_run0 :=
  box19025_2_gram1_run0_eq

def box19025_2_gram1 : Tree 12 := .close 22 0x32baa3b7b3a7a2b5b2a3ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210
private theorem box19025_2_gram1_checked : box19025_2_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_2_gram1_run (by decide +kernel)

private def box19025_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram0_right.bind (run row19025Orientation.signs 9 0x3210825321536052ba71a321502121303210))).map Grid.toRows)
private def box19025_2_gram2_run0 : Option (Grid 12) := box19025_2_gram2_run0Rows.map Grid.ofRows
private theorem box19025_2_gram2_run0_eq : (box19025_2_gram0_right.bind (run row19025Orientation.signs 9 0x3210825321536052ba71a321502121303210)) = box19025_2_gram2_run0 := by decide +kernel

private theorem box19025_2_gram2_run : box19025_2_gram0_right.bind (run row19025Orientation.signs 9 0x3210825321536052ba71a321502121303210) = box19025_2_gram2_run0 :=
  box19025_2_gram2_run0_eq

private def box19025_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram2_run0 0 0 3 10 (-69399956061773) false).map Grid.toRows)
private def box19025_2_gram2_left : Option (Grid 12) := box19025_2_gram2_leftRows.map Grid.ofRows
private theorem box19025_2_gram2_left_eq : splitChild? row19025Orientation.signs box19025_2_gram2_run0 0 0 3 10 (-69399956061773) false = box19025_2_gram2_left := by decide +kernel

private def box19025_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram2_run0 0 0 3 10 (-69399956061773) true).map Grid.toRows)
private def box19025_2_gram2_right : Option (Grid 12) := box19025_2_gram2_rightRows.map Grid.ofRows
private theorem box19025_2_gram2_right_eq : splitChild? row19025Orientation.signs box19025_2_gram2_run0 0 0 3 10 (-69399956061773) true = box19025_2_gram2_right := by decide +kernel

private def box19025_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram2_left.bind (run row19025Orientation.signs 4 0x312032b5b2a3b3a7))).map Grid.toRows)
private def box19025_2_gram3_run0 : Option (Grid 12) := box19025_2_gram3_run0Rows.map Grid.ofRows
private theorem box19025_2_gram3_run0_eq : (box19025_2_gram2_left.bind (run row19025Orientation.signs 4 0x312032b5b2a3b3a7)) = box19025_2_gram3_run0 := by decide +kernel

private theorem box19025_2_gram3_run : box19025_2_gram2_left.bind (run row19025Orientation.signs 4 0x312032b5b2a3b3a7) = box19025_2_gram3_run0 :=
  box19025_2_gram3_run0_eq

def box19025_2_gram3 : Tree 12 := .close 4 0x312032b5b2a3b3a7
private theorem box19025_2_gram3_checked : box19025_2_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_2_gram3_run (by decide +kernel)

private def box19025_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram2_right.bind (run row19025Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box19025_2_gram4_run0 : Option (Grid 12) := box19025_2_gram4_run0Rows.map Grid.ofRows
private theorem box19025_2_gram4_run0_eq : (box19025_2_gram2_right.bind (run row19025Orientation.signs 1 0x63a7)) = box19025_2_gram4_run0 := by decide +kernel

private theorem box19025_2_gram4_run : box19025_2_gram2_right.bind (run row19025Orientation.signs 1 0x63a7) = box19025_2_gram4_run0 :=
  box19025_2_gram4_run0_eq

private def box19025_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram4_run0 0 0 1 10 (165695420267944) false).map Grid.toRows)
private def box19025_2_gram4_left : Option (Grid 12) := box19025_2_gram4_leftRows.map Grid.ofRows
private theorem box19025_2_gram4_left_eq : splitChild? row19025Orientation.signs box19025_2_gram4_run0 0 0 1 10 (165695420267944) false = box19025_2_gram4_left := by decide +kernel

private def box19025_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram4_run0 0 0 1 10 (165695420267944) true).map Grid.toRows)
private def box19025_2_gram4_right : Option (Grid 12) := box19025_2_gram4_rightRows.map Grid.ofRows
private theorem box19025_2_gram4_right_eq : splitChild? row19025Orientation.signs box19025_2_gram4_run0 0 0 1 10 (165695420267944) true = box19025_2_gram4_right := by decide +kernel

private def box19025_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram4_left.bind (run row19025Orientation.signs 7 0x92a64251a6b7b1a554a1a051ba21))).map Grid.toRows)
private def box19025_2_gram5_run0 : Option (Grid 12) := box19025_2_gram5_run0Rows.map Grid.ofRows
private theorem box19025_2_gram5_run0_eq : (box19025_2_gram4_left.bind (run row19025Orientation.signs 7 0x92a64251a6b7b1a554a1a051ba21)) = box19025_2_gram5_run0 := by decide +kernel

private theorem box19025_2_gram5_run : box19025_2_gram4_left.bind (run row19025Orientation.signs 7 0x92a64251a6b7b1a554a1a051ba21) = box19025_2_gram5_run0 :=
  box19025_2_gram5_run0_eq

private def box19025_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram5_run0 0 0 3 10 (-42576742992830) false).map Grid.toRows)
private def box19025_2_gram5_left : Option (Grid 12) := box19025_2_gram5_leftRows.map Grid.ofRows
private theorem box19025_2_gram5_left_eq : splitChild? row19025Orientation.signs box19025_2_gram5_run0 0 0 3 10 (-42576742992830) false = box19025_2_gram5_left := by decide +kernel

private def box19025_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram5_run0 0 0 3 10 (-42576742992830) true).map Grid.toRows)
private def box19025_2_gram5_right : Option (Grid 12) := box19025_2_gram5_rightRows.map Grid.ofRows
private theorem box19025_2_gram5_right_eq : splitChild? row19025Orientation.signs box19025_2_gram5_run0 0 0 3 10 (-42576742992830) true = box19025_2_gram5_right := by decide +kernel

private def box19025_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram5_left.bind (run row19025Orientation.signs 18 0x85323251213032b882b686b5b265b352653263b8b2a3ba73b352b23186708730b3a770a3))).map Grid.toRows)
private def box19025_2_gram6_run0 : Option (Grid 12) := box19025_2_gram6_run0Rows.map Grid.ofRows
private theorem box19025_2_gram6_run0_eq : (box19025_2_gram5_left.bind (run row19025Orientation.signs 18 0x85323251213032b882b686b5b265b352653263b8b2a3ba73b352b23186708730b3a770a3)) = box19025_2_gram6_run0 := by decide +kernel

private theorem box19025_2_gram6_run : box19025_2_gram5_left.bind (run row19025Orientation.signs 18 0x85323251213032b882b686b5b265b352653263b8b2a3ba73b352b23186708730b3a770a3) = box19025_2_gram6_run0 :=
  box19025_2_gram6_run0_eq

def box19025_2_gram6 : Tree 12 := .close 18 0x85323251213032b882b686b5b265b352653263b8b2a3ba73b352b23186708730b3a770a3
private theorem box19025_2_gram6_checked : box19025_2_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box19025_2_gram6_run (by decide +kernel)

private def box19025_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram5_right.bind (run row19025Orientation.signs 7 0x42a9a480a840a480a853a873a253))).map Grid.toRows)
private def box19025_2_gram7_run0 : Option (Grid 12) := box19025_2_gram7_run0Rows.map Grid.ofRows
private theorem box19025_2_gram7_run0_eq : (box19025_2_gram5_right.bind (run row19025Orientation.signs 7 0x42a9a480a840a480a853a873a253)) = box19025_2_gram7_run0 := by decide +kernel

private theorem box19025_2_gram7_run : box19025_2_gram5_right.bind (run row19025Orientation.signs 7 0x42a9a480a840a480a853a873a253) = box19025_2_gram7_run0 :=
  box19025_2_gram7_run0_eq

private def box19025_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram7_run0 0 0 1 10 (146095034972260) false).map Grid.toRows)
private def box19025_2_gram7_left : Option (Grid 12) := box19025_2_gram7_leftRows.map Grid.ofRows
private theorem box19025_2_gram7_left_eq : splitChild? row19025Orientation.signs box19025_2_gram7_run0 0 0 1 10 (146095034972260) false = box19025_2_gram7_left := by decide +kernel

private def box19025_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram7_run0 0 0 1 10 (146095034972260) true).map Grid.toRows)
private def box19025_2_gram7_right : Option (Grid 12) := box19025_2_gram7_rightRows.map Grid.ofRows
private theorem box19025_2_gram7_right_eq : splitChild? row19025Orientation.signs box19025_2_gram7_run0 0 0 1 10 (146095034972260) true = box19025_2_gram7_right := by decide +kernel

private def box19025_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram7_left.bind (run row19025Orientation.signs 10 0xa43232a14321a2302130321042a921a3a231a031))).map Grid.toRows)
private def box19025_2_gram8_run0 : Option (Grid 12) := box19025_2_gram8_run0Rows.map Grid.ofRows
private theorem box19025_2_gram8_run0_eq : (box19025_2_gram7_left.bind (run row19025Orientation.signs 10 0xa43232a14321a2302130321042a921a3a231a031)) = box19025_2_gram8_run0 := by decide +kernel

private theorem box19025_2_gram8_run : box19025_2_gram7_left.bind (run row19025Orientation.signs 10 0xa43232a14321a2302130321042a921a3a231a031) = box19025_2_gram8_run0 :=
  box19025_2_gram8_run0_eq

def box19025_2_gram8 : Tree 12 := .close 10 0xa43232a14321a2302130321042a921a3a231a031
private theorem box19025_2_gram8_checked : box19025_2_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box19025_2_gram8_run (by decide +kernel)

private def box19025_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram7_right.bind (run row19025Orientation.signs 17 0x4321213042a992a621a592a4a25343a2a142a42132a042a9a6b742a1a051ba21a421))).map Grid.toRows)
private def box19025_2_gram9_run0 : Option (Grid 12) := box19025_2_gram9_run0Rows.map Grid.ofRows
private theorem box19025_2_gram9_run0_eq : (box19025_2_gram7_right.bind (run row19025Orientation.signs 17 0x4321213042a992a621a592a4a25343a2a142a42132a042a9a6b742a1a051ba21a421)) = box19025_2_gram9_run0 := by decide +kernel

private theorem box19025_2_gram9_run : box19025_2_gram7_right.bind (run row19025Orientation.signs 17 0x4321213042a992a621a592a4a25343a2a142a42132a042a9a6b742a1a051ba21a421) = box19025_2_gram9_run0 :=
  box19025_2_gram9_run0_eq

def box19025_2_gram9 : Tree 12 := .close 17 0x4321213042a992a621a592a4a25343a2a142a42132a042a9a6b742a1a051ba21a421
private theorem box19025_2_gram9_checked : box19025_2_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box19025_2_gram9_run (by decide +kernel)

def box19025_2_gram7 : Tree 12 := .split 7 0x42a9a480a840a480a853a873a253 1 10 (146095034972260) box19025_2_gram8 box19025_2_gram9
private theorem box19025_2_gram7_checked : box19025_2_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box19025_2_gram7_run box19025_2_gram7_left_eq box19025_2_gram7_right_eq box19025_2_gram8_checked box19025_2_gram9_checked

def box19025_2_gram5 : Tree 12 := .split 7 0x92a64251a6b7b1a554a1a051ba21 3 10 (-42576742992830) box19025_2_gram6 box19025_2_gram7
private theorem box19025_2_gram5_checked : box19025_2_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box19025_2_gram5_run box19025_2_gram5_left_eq box19025_2_gram5_right_eq box19025_2_gram6_checked box19025_2_gram7_checked

private def box19025_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram4_right.bind (run row19025Orientation.signs 8 0x4251a6b792a6a6b554a1ba71a451a051))).map Grid.toRows)
private def box19025_2_gram10_run0 : Option (Grid 12) := box19025_2_gram10_run0Rows.map Grid.ofRows
private theorem box19025_2_gram10_run0_eq : (box19025_2_gram4_right.bind (run row19025Orientation.signs 8 0x4251a6b792a6a6b554a1ba71a451a051)) = box19025_2_gram10_run0 := by decide +kernel

private theorem box19025_2_gram10_run : box19025_2_gram4_right.bind (run row19025Orientation.signs 8 0x4251a6b792a6a6b554a1ba71a451a051) = box19025_2_gram10_run0 :=
  box19025_2_gram10_run0_eq

private def box19025_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram10_run0 0 0 3 10 (-41209386773734) false).map Grid.toRows)
private def box19025_2_gram10_left : Option (Grid 12) := box19025_2_gram10_leftRows.map Grid.ofRows
private theorem box19025_2_gram10_left_eq : splitChild? row19025Orientation.signs box19025_2_gram10_run0 0 0 3 10 (-41209386773734) false = box19025_2_gram10_left := by decide +kernel

private def box19025_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_2_gram10_run0 0 0 3 10 (-41209386773734) true).map Grid.toRows)
private def box19025_2_gram10_right : Option (Grid 12) := box19025_2_gram10_rightRows.map Grid.ofRows
private theorem box19025_2_gram10_right_eq : splitChild? row19025Orientation.signs box19025_2_gram10_run0 0 0 3 10 (-41209386773734) true = box19025_2_gram10_right := by decide +kernel

private def box19025_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram10_left.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_2_gram11_run0 : Option (Grid 12) := box19025_2_gram11_run0Rows.map Grid.ofRows
private theorem box19025_2_gram11_run0_eq : (box19025_2_gram10_left.bind (run row19025Orientation.signs 1 0xa031)) = box19025_2_gram11_run0 := by decide +kernel

private theorem box19025_2_gram11_run : box19025_2_gram10_left.bind (run row19025Orientation.signs 1 0xa031) = box19025_2_gram11_run0 :=
  box19025_2_gram11_run0_eq

def box19025_2_gram11 : Tree 12 := .close 1 0xa031
private theorem box19025_2_gram11_checked : box19025_2_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box19025_2_gram11_run (by decide +kernel)

private def box19025_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_2_gram10_right.bind (run row19025Orientation.signs 17 0x10a3a142a421213042a932a882b686a0a480b28582a3a85342a0a840a873a253a031))).map Grid.toRows)
private def box19025_2_gram12_run0 : Option (Grid 12) := box19025_2_gram12_run0Rows.map Grid.ofRows
private theorem box19025_2_gram12_run0_eq : (box19025_2_gram10_right.bind (run row19025Orientation.signs 17 0x10a3a142a421213042a932a882b686a0a480b28582a3a85342a0a840a873a253a031)) = box19025_2_gram12_run0 := by decide +kernel

private theorem box19025_2_gram12_run : box19025_2_gram10_right.bind (run row19025Orientation.signs 17 0x10a3a142a421213042a932a882b686a0a480b28582a3a85342a0a840a873a253a031) = box19025_2_gram12_run0 :=
  box19025_2_gram12_run0_eq

def box19025_2_gram12 : Tree 12 := .close 17 0x10a3a142a421213042a932a882b686a0a480b28582a3a85342a0a840a873a253a031
private theorem box19025_2_gram12_checked : box19025_2_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box19025_2_gram12_run (by decide +kernel)

def box19025_2_gram10 : Tree 12 := .split 8 0x4251a6b792a6a6b554a1ba71a451a051 3 10 (-41209386773734) box19025_2_gram11 box19025_2_gram12
private theorem box19025_2_gram10_checked : box19025_2_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_2_gram10_run box19025_2_gram10_left_eq box19025_2_gram10_right_eq box19025_2_gram11_checked box19025_2_gram12_checked

def box19025_2_gram4 : Tree 12 := .split 1 0x63a7 1 10 (165695420267944) box19025_2_gram5 box19025_2_gram10
private theorem box19025_2_gram4_checked : box19025_2_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_2_gram4_run box19025_2_gram4_left_eq box19025_2_gram4_right_eq box19025_2_gram5_checked box19025_2_gram10_checked

def box19025_2_gram2 : Tree 12 := .split 9 0x3210825321536052ba71a321502121303210 3 10 (-69399956061773) box19025_2_gram3 box19025_2_gram4
private theorem box19025_2_gram2_checked : box19025_2_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_2_gram2_run box19025_2_gram2_left_eq box19025_2_gram2_right_eq box19025_2_gram3_checked box19025_2_gram4_checked

def box19025_2_gram0 : Tree 12 := .split 23 0x2153a15221303210215321303210823021303210215321303210215321303210215321303210a853215321303210 1 10 (126494649676577) box19025_2_gram1 box19025_2_gram2
private theorem box19025_2_gram0_checked : box19025_2_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_2_start = true :=
  Tree.checkToFrom_split_eq box19025_2_gram0_run box19025_2_gram0_left_eq box19025_2_gram0_right_eq box19025_2_gram1_checked box19025_2_gram2_checked

def box19025_2 : CoherenceTree 12 := .box box19025_2_gram0

theorem box19025_2_checked : box19025_2.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box19025_2_gram0)
    box19025_2_start_eq box19025_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
