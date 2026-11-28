module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box18175_3_start : Option (Grid 12) := box18175_3_startRows.map Grid.ofRows
private theorem box18175_3_start_eq : (some (angleStart row18175Pattern row18175Cuts (204896190859312, 205265626766245))) = box18175_3_start := by decide +kernel

private def box18175_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_start.bind (run row18175Orientation.signs 17 0x2153a15221303210215354324231213032102153423021303210215387b121303210))).map Grid.toRows)
private def box18175_3_gram0_run0 : Option (Grid 12) := box18175_3_gram0_run0Rows.map Grid.ofRows
private theorem box18175_3_gram0_run0_eq : (box18175_3_start.bind (run row18175Orientation.signs 17 0x2153a15221303210215354324231213032102153423021303210215387b121303210)) = box18175_3_gram0_run0 := by decide +kernel

private theorem box18175_3_gram0_run : box18175_3_start.bind (run row18175Orientation.signs 17 0x2153a15221303210215354324231213032102153423021303210215387b121303210) = box18175_3_gram0_run0 :=
  box18175_3_gram0_run0_eq

private def box18175_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram0_run0 0 0 1 10 (126800636333439) false).map Grid.toRows)
private def box18175_3_gram0_left : Option (Grid 12) := box18175_3_gram0_leftRows.map Grid.ofRows
private theorem box18175_3_gram0_left_eq : splitChild? row18175Orientation.signs box18175_3_gram0_run0 0 0 1 10 (126800636333439) false = box18175_3_gram0_left := by decide +kernel

private def box18175_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram0_run0 0 0 1 10 (126800636333439) true).map Grid.toRows)
private def box18175_3_gram0_right : Option (Grid 12) := box18175_3_gram0_rightRows.map Grid.ofRows
private theorem box18175_3_gram0_right_eq : splitChild? row18175Orientation.signs box18175_3_gram0_run0 0 0 1 10 (126800636333439) true = box18175_3_gram0_right := by decide +kernel

private def box18175_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram0_left.bind (run row18175Orientation.signs 24 0xa3212130321032baa3b7b3a7a2b5ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210))).map Grid.toRows)
private def box18175_3_gram1_run0 : Option (Grid 12) := box18175_3_gram1_run0Rows.map Grid.ofRows
private theorem box18175_3_gram1_run0_eq : (box18175_3_gram0_left.bind (run row18175Orientation.signs 24 0xa3212130321032baa3b7b3a7a2b5ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210)) = box18175_3_gram1_run0 := by decide +kernel

private theorem box18175_3_gram1_run : box18175_3_gram0_left.bind (run row18175Orientation.signs 24 0xa3212130321032baa3b7b3a7a2b5ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210) = box18175_3_gram1_run0 :=
  box18175_3_gram1_run0_eq

def box18175_3_gram1 : Tree 12 := .close 24 0xa3212130321032baa3b7b3a7a2b5ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210
private theorem box18175_3_gram1_checked : box18175_3_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_3_gram1_run (by decide +kernel)

private def box18175_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram0_right.bind (run row18175Orientation.signs 8 0x2130541032102153502121303210ba71))).map Grid.toRows)
private def box18175_3_gram2_run0 : Option (Grid 12) := box18175_3_gram2_run0Rows.map Grid.ofRows
private theorem box18175_3_gram2_run0_eq : (box18175_3_gram0_right.bind (run row18175Orientation.signs 8 0x2130541032102153502121303210ba71)) = box18175_3_gram2_run0 := by decide +kernel

private theorem box18175_3_gram2_run : box18175_3_gram0_right.bind (run row18175Orientation.signs 8 0x2130541032102153502121303210ba71) = box18175_3_gram2_run0 :=
  box18175_3_gram2_run0_eq

private def box18175_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram2_run0 0 0 3 10 (-69162635351695) false).map Grid.toRows)
private def box18175_3_gram2_left : Option (Grid 12) := box18175_3_gram2_leftRows.map Grid.ofRows
private theorem box18175_3_gram2_left_eq : splitChild? row18175Orientation.signs box18175_3_gram2_run0 0 0 3 10 (-69162635351695) false = box18175_3_gram2_left := by decide +kernel

private def box18175_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram2_run0 0 0 3 10 (-69162635351695) true).map Grid.toRows)
private def box18175_3_gram2_right : Option (Grid 12) := box18175_3_gram2_rightRows.map Grid.ofRows
private theorem box18175_3_gram2_right_eq : splitChild? row18175Orientation.signs box18175_3_gram2_run0 0 0 3 10 (-69162635351695) true = box18175_3_gram2_right := by decide +kernel

private def box18175_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram2_left.bind (run row18175Orientation.signs 13 0x312021b832b5b2a3ba73b352a341b231823183b7b3a7b1a5a132))).map Grid.toRows)
private def box18175_3_gram3_run0 : Option (Grid 12) := box18175_3_gram3_run0Rows.map Grid.ofRows
private theorem box18175_3_gram3_run0_eq : (box18175_3_gram2_left.bind (run row18175Orientation.signs 13 0x312021b832b5b2a3ba73b352a341b231823183b7b3a7b1a5a132)) = box18175_3_gram3_run0 := by decide +kernel

private theorem box18175_3_gram3_run : box18175_3_gram2_left.bind (run row18175Orientation.signs 13 0x312021b832b5b2a3ba73b352a341b231823183b7b3a7b1a5a132) = box18175_3_gram3_run0 :=
  box18175_3_gram3_run0_eq

def box18175_3_gram3 : Tree 12 := .close 13 0x312021b832b5b2a3ba73b352a341b231823183b7b3a7b1a5a132
private theorem box18175_3_gram3_checked : box18175_3_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_3_gram3_run (by decide +kernel)

private def box18175_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram2_right.bind (run row18175Orientation.signs 5 0x92a6a69292a6925395a3))).map Grid.toRows)
private def box18175_3_gram4_run0 : Option (Grid 12) := box18175_3_gram4_run0Rows.map Grid.ofRows
private theorem box18175_3_gram4_run0_eq : (box18175_3_gram2_right.bind (run row18175Orientation.signs 5 0x92a6a69292a6925395a3)) = box18175_3_gram4_run0 := by decide +kernel

private theorem box18175_3_gram4_run : box18175_3_gram2_right.bind (run row18175Orientation.signs 5 0x92a6a69292a6925395a3) = box18175_3_gram4_run0 :=
  box18175_3_gram4_run0_eq

private def box18175_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram4_run0 0 0 1 10 (166033131549842) false).map Grid.toRows)
private def box18175_3_gram4_left : Option (Grid 12) := box18175_3_gram4_leftRows.map Grid.ofRows
private theorem box18175_3_gram4_left_eq : splitChild? row18175Orientation.signs box18175_3_gram4_run0 0 0 1 10 (166033131549842) false = box18175_3_gram4_left := by decide +kernel

private def box18175_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram4_run0 0 0 1 10 (166033131549842) true).map Grid.toRows)
private def box18175_3_gram4_right : Option (Grid 12) := box18175_3_gram4_rightRows.map Grid.ofRows
private theorem box18175_3_gram4_right_eq : splitChild? row18175Orientation.signs box18175_3_gram4_run0 0 0 1 10 (166033131549842) true = box18175_3_gram4_right := by decide +kernel

private def box18175_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram4_left.bind (run row18175Orientation.signs 9 0x82a1a8b7a8b187b185b175b1b1a5a051ba21))).map Grid.toRows)
private def box18175_3_gram5_run0 : Option (Grid 12) := box18175_3_gram5_run0Rows.map Grid.ofRows
private theorem box18175_3_gram5_run0_eq : (box18175_3_gram4_left.bind (run row18175Orientation.signs 9 0x82a1a8b7a8b187b185b175b1b1a5a051ba21)) = box18175_3_gram5_run0 := by decide +kernel

private theorem box18175_3_gram5_run : box18175_3_gram4_left.bind (run row18175Orientation.signs 9 0x82a1a8b7a8b187b185b175b1b1a5a051ba21) = box18175_3_gram5_run0 :=
  box18175_3_gram5_run0_eq

private def box18175_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram5_run0 0 0 3 10 (-42995450254169) false).map Grid.toRows)
private def box18175_3_gram5_left : Option (Grid 12) := box18175_3_gram5_leftRows.map Grid.ofRows
private theorem box18175_3_gram5_left_eq : splitChild? row18175Orientation.signs box18175_3_gram5_run0 0 0 3 10 (-42995450254169) false = box18175_3_gram5_left := by decide +kernel

private def box18175_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram5_run0 0 0 3 10 (-42995450254169) true).map Grid.toRows)
private def box18175_3_gram5_right : Option (Grid 12) := box18175_3_gram5_rightRows.map Grid.ofRows
private theorem box18175_3_gram5_right_eq : splitChild? row18175Orientation.signs box18175_3_gram5_run0 0 0 3 10 (-42995450254169) true = box18175_3_gram5_right := by decide +kernel

private def box18175_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram5_left.bind (run row18175Orientation.signs 14 0x2187829672b5b2a375937293987172a0b3a7918797a395a392a370a3))).map Grid.toRows)
private def box18175_3_gram6_run0 : Option (Grid 12) := box18175_3_gram6_run0Rows.map Grid.ofRows
private theorem box18175_3_gram6_run0_eq : (box18175_3_gram5_left.bind (run row18175Orientation.signs 14 0x2187829672b5b2a375937293987172a0b3a7918797a395a392a370a3)) = box18175_3_gram6_run0 := by decide +kernel

private theorem box18175_3_gram6_run : box18175_3_gram5_left.bind (run row18175Orientation.signs 14 0x2187829672b5b2a375937293987172a0b3a7918797a395a392a370a3) = box18175_3_gram6_run0 :=
  box18175_3_gram6_run0_eq

def box18175_3_gram6 : Tree 12 := .close 14 0x2187829672b5b2a375937293987172a0b3a7918797a395a392a370a3
private theorem box18175_3_gram6_checked : box18175_3_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box18175_3_gram6_run (by decide +kernel)

private def box18175_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram5_right.bind (run row18175Orientation.signs 32 0xb2818271b25172302130321081a991a821a89187a896829691a5708497a395a392a3a873a6928392809298628052827182969354905495a374a392a372a390a3a453a253))).map Grid.toRows)
private def box18175_3_gram7_run0 : Option (Grid 12) := box18175_3_gram7_run0Rows.map Grid.ofRows
private theorem box18175_3_gram7_run0_eq : (box18175_3_gram5_right.bind (run row18175Orientation.signs 32 0xb2818271b25172302130321081a991a821a89187a896829691a5708497a395a392a3a873a6928392809298628052827182969354905495a374a392a372a390a3a453a253)) = box18175_3_gram7_run0 := by decide +kernel

private def box18175_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram7_run0.bind (run row18175Orientation.signs 2 0xb2818271))).map Grid.toRows)
private def box18175_3_gram7_run32 : Option (Grid 12) := box18175_3_gram7_run32Rows.map Grid.ofRows
private theorem box18175_3_gram7_run32_eq : (box18175_3_gram7_run0.bind (run row18175Orientation.signs 2 0xb2818271)) = box18175_3_gram7_run32 := by decide +kernel

private theorem box18175_3_gram7_run : box18175_3_gram5_right.bind (run row18175Orientation.signs 34 0xb2818271b25172302130321081a991a821a89187a896829691a5708497a395a392a3a873a6928392809298628052827182969354905495a374a392a372a390a3a453a253) = box18175_3_gram7_run32 :=
  run_from_eq row18175Orientation.signs 32 2 0xb2818271b25172302130321081a991a821a89187a896829691a5708497a395a392a3a873a6928392809298628052827182969354905495a374a392a372a390a3a453a253 box18175_3_gram7_run0_eq (box18175_3_gram7_run32_eq)

def box18175_3_gram7 : Tree 12 := .close 34 0xb2818271b25172302130321081a991a821a89187a896829691a5708497a395a392a3a873a6928392809298628052827182969354905495a374a392a372a390a3a453a253
private theorem box18175_3_gram7_checked : box18175_3_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box18175_3_gram7_run (by decide +kernel)

def box18175_3_gram5 : Tree 12 := .split 9 0x82a1a8b7a8b187b185b175b1b1a5a051ba21 3 10 (-42995450254169) box18175_3_gram6 box18175_3_gram7
private theorem box18175_3_gram5_checked : box18175_3_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box18175_3_gram5_run box18175_3_gram5_left_eq box18175_3_gram5_right_eq box18175_3_gram6_checked box18175_3_gram7_checked

private theorem box18175_3_gram8_run : box18175_3_gram4_right.bind (run row18175Orientation.signs 0 0x0) = box18175_3_gram4_right :=
  run_from_zero row18175Orientation.signs 0 box18175_3_gram4_right

private def box18175_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram4_right 0 0 3 10 (-36824029687214) false).map Grid.toRows)
private def box18175_3_gram8_left : Option (Grid 12) := box18175_3_gram8_leftRows.map Grid.ofRows
private theorem box18175_3_gram8_left_eq : splitChild? row18175Orientation.signs box18175_3_gram4_right 0 0 3 10 (-36824029687214) false = box18175_3_gram8_left := by decide +kernel

private def box18175_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_3_gram4_right 0 0 3 10 (-36824029687214) true).map Grid.toRows)
private def box18175_3_gram8_right : Option (Grid 12) := box18175_3_gram8_rightRows.map Grid.ofRows
private theorem box18175_3_gram8_right_eq : splitChild? row18175Orientation.signs box18175_3_gram4_right 0 0 3 10 (-36824029687214) true = box18175_3_gram8_right := by decide +kernel

private def box18175_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram8_left.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_3_gram9_run0 : Option (Grid 12) := box18175_3_gram9_run0Rows.map Grid.ofRows
private theorem box18175_3_gram9_run0_eq : (box18175_3_gram8_left.bind (run row18175Orientation.signs 1 0xa031)) = box18175_3_gram9_run0 := by decide +kernel

private theorem box18175_3_gram9_run : box18175_3_gram8_left.bind (run row18175Orientation.signs 1 0xa031) = box18175_3_gram9_run0 :=
  box18175_3_gram9_run0_eq

def box18175_3_gram9 : Tree 12 := .close 1 0xa031
private theorem box18175_3_gram9_checked : box18175_3_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box18175_3_gram9_run (by decide +kernel)

private def box18175_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_3_gram8_right.bind (run row18175Orientation.signs 6 0xa2737281829692a372a3a253))).map Grid.toRows)
private def box18175_3_gram10_run0 : Option (Grid 12) := box18175_3_gram10_run0Rows.map Grid.ofRows
private theorem box18175_3_gram10_run0_eq : (box18175_3_gram8_right.bind (run row18175Orientation.signs 6 0xa2737281829692a372a3a253)) = box18175_3_gram10_run0 := by decide +kernel

private theorem box18175_3_gram10_run : box18175_3_gram8_right.bind (run row18175Orientation.signs 6 0xa2737281829692a372a3a253) = box18175_3_gram10_run0 :=
  box18175_3_gram10_run0_eq

def box18175_3_gram10 : Tree 12 := .close 6 0xa2737281829692a372a3a253
private theorem box18175_3_gram10_checked : box18175_3_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box18175_3_gram10_run (by decide +kernel)

def box18175_3_gram8 : Tree 12 := .split 0 0x0 3 10 (-36824029687214) box18175_3_gram9 box18175_3_gram10
private theorem box18175_3_gram8_checked : box18175_3_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box18175_3_gram8_run box18175_3_gram8_left_eq box18175_3_gram8_right_eq box18175_3_gram9_checked box18175_3_gram10_checked

def box18175_3_gram4 : Tree 12 := .split 5 0x92a6a69292a6925395a3 1 10 (166033131549842) box18175_3_gram5 box18175_3_gram8
private theorem box18175_3_gram4_checked : box18175_3_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_3_gram4_run box18175_3_gram4_left_eq box18175_3_gram4_right_eq box18175_3_gram5_checked box18175_3_gram8_checked

def box18175_3_gram2 : Tree 12 := .split 8 0x2130541032102153502121303210ba71 3 10 (-69162635351695) box18175_3_gram3 box18175_3_gram4
private theorem box18175_3_gram2_checked : box18175_3_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_3_gram2_run box18175_3_gram2_left_eq box18175_3_gram2_right_eq box18175_3_gram3_checked box18175_3_gram4_checked

def box18175_3_gram0 : Tree 12 := .split 17 0x2153a15221303210215354324231213032102153423021303210215387b121303210 1 10 (126800636333439) box18175_3_gram1 box18175_3_gram2
private theorem box18175_3_gram0_checked : box18175_3_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_3_start = true :=
  Tree.checkToFrom_split_eq box18175_3_gram0_run box18175_3_gram0_left_eq box18175_3_gram0_right_eq box18175_3_gram1_checked box18175_3_gram2_checked

def box18175_3 : CoherenceTree 12 := .box box18175_3_gram0

theorem box18175_3_checked : box18175_3.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box18175_3_gram0)
    box18175_3_start_eq box18175_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
