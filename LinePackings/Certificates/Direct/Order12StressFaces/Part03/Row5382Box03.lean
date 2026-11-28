module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box5382_3_start : Option (Grid 12) := box5382_3_startRows.map Grid.ofRows
private theorem box5382_3_start_eq : (some (angleStart row5382Pattern row5382Cuts (204896190859312, 205265626766245))) = box5382_3_start := by decide +kernel

private def box5382_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_start.bind (run row5382Orientation.signs 8 0x657276206032326132102130326121303210b2a5a29551633261213051203210))).map Grid.toRows)
private def box5382_3_gram0_run0 : Option (Grid 12) := box5382_3_gram0_run0Rows.map Grid.ofRows
private theorem box5382_3_gram0_run0_eq : (box5382_3_start.bind (run row5382Orientation.signs 8 0x657276206032326132102130326121303210b2a5a29551633261213051203210)) = box5382_3_gram0_run0 := by decide +kernel

private def box5382_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram0_run0.bind (run row5382Orientation.signs 8 0x65727620603232613210213032612130))).map Grid.toRows)
private def box5382_3_gram0_run8 : Option (Grid 12) := box5382_3_gram0_run8Rows.map Grid.ofRows
private theorem box5382_3_gram0_run8_eq : (box5382_3_gram0_run0.bind (run row5382Orientation.signs 8 0x65727620603232613210213032612130)) = box5382_3_gram0_run8 := by decide +kernel

private theorem box5382_3_gram0_run : box5382_3_start.bind (run row5382Orientation.signs 16 0x657276206032326132102130326121303210b2a5a29551633261213051203210) = box5382_3_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 8 0x657276206032326132102130326121303210b2a5a29551633261213051203210 box5382_3_gram0_run0_eq (box5382_3_gram0_run8_eq)

private def box5382_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_3_gram0_run8 0 0 5 6 (105566850434610) false).map Grid.toRows)
private def box5382_3_gram0_left : Option (Grid 12) := box5382_3_gram0_leftRows.map Grid.ofRows
private theorem box5382_3_gram0_left_eq : splitChild? row5382Orientation.signs box5382_3_gram0_run8 0 0 5 6 (105566850434610) false = box5382_3_gram0_left := by decide +kernel

private def box5382_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_3_gram0_run8 0 0 5 6 (105566850434610) true).map Grid.toRows)
private def box5382_3_gram0_right : Option (Grid 12) := box5382_3_gram0_rightRows.map Grid.ofRows
private theorem box5382_3_gram0_right_eq : splitChild? row5382Orientation.signs box5382_3_gram0_run8 0 0 5 6 (105566850434610) true = box5382_3_gram0_right := by decide +kernel

private def box5382_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321076b532612130))).map Grid.toRows)
private def box5382_3_gram1_run0 : Option (Grid 12) := box5382_3_gram1_run0Rows.map Grid.ofRows
private theorem box5382_3_gram1_run0_eq : (box5382_3_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321076b532612130)) = box5382_3_gram1_run0 := by decide +kernel

private def box5382_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram1_run0.bind (run row5382Orientation.signs 3 0x936260323210))).map Grid.toRows)
private def box5382_3_gram1_run8 : Option (Grid 12) := box5382_3_gram1_run8Rows.map Grid.ofRows
private theorem box5382_3_gram1_run8_eq : (box5382_3_gram1_run0.bind (run row5382Orientation.signs 3 0x936260323210)) = box5382_3_gram1_run8 := by decide +kernel

private theorem box5382_3_gram1_run : box5382_3_gram0_left.bind (run row5382Orientation.signs 11 0x9362603232102130321032612130321076b532612130) = box5382_3_gram1_run8 :=
  run_from_eq row5382Orientation.signs 8 3 0x9362603232102130321032612130321076b532612130 box5382_3_gram1_run0_eq (box5382_3_gram1_run8_eq)

private def box5382_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_3_gram1_run8 0 0 6 7 (115631117929283) false).map Grid.toRows)
private def box5382_3_gram1_left : Option (Grid 12) := box5382_3_gram1_leftRows.map Grid.ofRows
private theorem box5382_3_gram1_left_eq : splitChild? row5382Orientation.signs box5382_3_gram1_run8 0 0 6 7 (115631117929283) false = box5382_3_gram1_left := by decide +kernel

private def box5382_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_3_gram1_run8 0 0 6 7 (115631117929283) true).map Grid.toRows)
private def box5382_3_gram1_right : Option (Grid 12) := box5382_3_gram1_rightRows.map Grid.ofRows
private theorem box5382_3_gram1_right_eq : splitChild? row5382Orientation.signs box5382_3_gram1_run8 0 0 6 7 (115631117929283) true = box5382_3_gram1_right := by decide +kernel

private theorem box5382_3_gram2_run : box5382_3_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_3_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_3_gram1_left

private def box5382_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_3_gram1_left 0 0 5 6 (61197557795626) false).map Grid.toRows)
private def box5382_3_gram2_left : Option (Grid 12) := box5382_3_gram2_leftRows.map Grid.ofRows
private theorem box5382_3_gram2_left_eq : splitChild? row5382Orientation.signs box5382_3_gram1_left 0 0 5 6 (61197557795626) false = box5382_3_gram2_left := by decide +kernel

private def box5382_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_3_gram1_left 0 0 5 6 (61197557795626) true).map Grid.toRows)
private def box5382_3_gram2_right : Option (Grid 12) := box5382_3_gram2_rightRows.map Grid.ofRows
private theorem box5382_3_gram2_right_eq : splitChild? row5382Orientation.signs box5382_3_gram1_left 0 0 5 6 (61197557795626) true = box5382_3_gram2_right := by decide +kernel

private def box5382_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675))).map Grid.toRows)
private def box5382_3_gram3_run0 : Option (Grid 12) := box5382_3_gram3_run0Rows.map Grid.ofRows
private theorem box5382_3_gram3_run0_eq : (box5382_3_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675)) = box5382_3_gram3_run0 := by decide +kernel

private theorem box5382_3_gram3_run : box5382_3_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675) = box5382_3_gram3_run0 :=
  box5382_3_gram3_run0_eq

private def box5382_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_3_gram3_run0 0 0 6 7 (78867197907575) false).map Grid.toRows)
private def box5382_3_gram3_left : Option (Grid 12) := box5382_3_gram3_leftRows.map Grid.ofRows
private theorem box5382_3_gram3_left_eq : splitChild? row5382Orientation.signs box5382_3_gram3_run0 0 0 6 7 (78867197907575) false = box5382_3_gram3_left := by decide +kernel

private def box5382_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_3_gram3_run0 0 0 6 7 (78867197907575) true).map Grid.toRows)
private def box5382_3_gram3_right : Option (Grid 12) := box5382_3_gram3_rightRows.map Grid.ofRows
private theorem box5382_3_gram3_right_eq : splitChild? row5382Orientation.signs box5382_3_gram3_run0 0 0 6 7 (78867197907575) true = box5382_3_gram3_right := by decide +kernel

private def box5382_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram3_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_3_gram4_run0 : Option (Grid 12) := box5382_3_gram4_run0Rows.map Grid.ofRows
private theorem box5382_3_gram4_run0_eq : (box5382_3_gram3_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_3_gram4_run0 := by decide +kernel

private theorem box5382_3_gram4_run : box5382_3_gram3_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_3_gram4_run0 :=
  box5382_3_gram4_run0_eq

def box5382_3_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5382_3_gram4_checked : box5382_3_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_3_gram4_run (by decide +kernel)

private def box5382_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram3_right.bind (run row5382Orientation.signs 8 0x31203297937697a2a275726332606072))).map Grid.toRows)
private def box5382_3_gram5_run0 : Option (Grid 12) := box5382_3_gram5_run0Rows.map Grid.ofRows
private theorem box5382_3_gram5_run0_eq : (box5382_3_gram3_right.bind (run row5382Orientation.signs 8 0x31203297937697a2a275726332606072)) = box5382_3_gram5_run0 := by decide +kernel

private theorem box5382_3_gram5_run : box5382_3_gram3_right.bind (run row5382Orientation.signs 8 0x31203297937697a2a275726332606072) = box5382_3_gram5_run0 :=
  box5382_3_gram5_run0_eq

def box5382_3_gram5 : Tree 12 := .close 8 0x31203297937697a2a275726332606072
private theorem box5382_3_gram5_checked : box5382_3_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box5382_3_gram5_run (by decide +kernel)

def box5382_3_gram3 : Tree 12 := .split 3 0xa2b5b265b675 6 7 (78867197907575) box5382_3_gram4 box5382_3_gram5
private theorem box5382_3_gram3_checked : box5382_3_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_3_gram3_run box5382_3_gram3_left_eq box5382_3_gram3_right_eq box5382_3_gram4_checked box5382_3_gram5_checked

private def box5382_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram2_right.bind (run row5382Orientation.signs 8 0x30b7b375b0755362b0523260b3875063605350626032326060535062))).map Grid.toRows)
private def box5382_3_gram6_run0 : Option (Grid 12) := box5382_3_gram6_run0Rows.map Grid.ofRows
private theorem box5382_3_gram6_run0_eq : (box5382_3_gram2_right.bind (run row5382Orientation.signs 8 0x30b7b375b0755362b0523260b3875063605350626032326060535062)) = box5382_3_gram6_run0 := by decide +kernel

private def box5382_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram6_run0.bind (run row5382Orientation.signs 6 0x30b7b375b0755362b0523260))).map Grid.toRows)
private def box5382_3_gram6_run8 : Option (Grid 12) := box5382_3_gram6_run8Rows.map Grid.ofRows
private theorem box5382_3_gram6_run8_eq : (box5382_3_gram6_run0.bind (run row5382Orientation.signs 6 0x30b7b375b0755362b0523260)) = box5382_3_gram6_run8 := by decide +kernel

private theorem box5382_3_gram6_run : box5382_3_gram2_right.bind (run row5382Orientation.signs 14 0x30b7b375b0755362b0523260b3875063605350626032326060535062) = box5382_3_gram6_run8 :=
  run_from_eq row5382Orientation.signs 8 6 0x30b7b375b0755362b0523260b3875063605350626032326060535062 box5382_3_gram6_run0_eq (box5382_3_gram6_run8_eq)

def box5382_3_gram6 : Tree 12 := .close 14 0x30b7b375b0755362b0523260b3875063605350626032326060535062
private theorem box5382_3_gram6_checked : box5382_3_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box5382_3_gram6_run (by decide +kernel)

def box5382_3_gram2 : Tree 12 := .split 0 0x0 5 6 (61197557795626) box5382_3_gram3 box5382_3_gram6
private theorem box5382_3_gram2_checked : box5382_3_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_3_gram2_run box5382_3_gram2_left_eq box5382_3_gram2_right_eq box5382_3_gram3_checked box5382_3_gram6_checked

private def box5382_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram1_right.bind (run row5382Orientation.signs 8 0x75a995a797a5953295a7937697a595a79763))).map Grid.toRows)
private def box5382_3_gram7_run0 : Option (Grid 12) := box5382_3_gram7_run0Rows.map Grid.ofRows
private theorem box5382_3_gram7_run0_eq : (box5382_3_gram1_right.bind (run row5382Orientation.signs 8 0x75a995a797a5953295a7937697a595a79763)) = box5382_3_gram7_run0 := by decide +kernel

private def box5382_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram7_run0.bind (run row5382Orientation.signs 1 0x75a9))).map Grid.toRows)
private def box5382_3_gram7_run8 : Option (Grid 12) := box5382_3_gram7_run8Rows.map Grid.ofRows
private theorem box5382_3_gram7_run8_eq : (box5382_3_gram7_run0.bind (run row5382Orientation.signs 1 0x75a9)) = box5382_3_gram7_run8 := by decide +kernel

private theorem box5382_3_gram7_run : box5382_3_gram1_right.bind (run row5382Orientation.signs 9 0x75a995a797a5953295a7937697a595a79763) = box5382_3_gram7_run8 :=
  run_from_eq row5382Orientation.signs 8 1 0x75a995a797a5953295a7937697a595a79763 box5382_3_gram7_run0_eq (box5382_3_gram7_run8_eq)

def box5382_3_gram7 : Tree 12 := .close 9 0x75a995a797a5953295a7937697a595a79763
private theorem box5382_3_gram7_checked : box5382_3_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box5382_3_gram7_run (by decide +kernel)

def box5382_3_gram1 : Tree 12 := .split 11 0x9362603232102130321032612130321076b532612130 6 7 (115631117929283) box5382_3_gram2 box5382_3_gram7
private theorem box5382_3_gram1_checked : box5382_3_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_3_gram1_run box5382_3_gram1_left_eq box5382_3_gram1_right_eq box5382_3_gram2_checked box5382_3_gram7_checked

private def box5382_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram0_right.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b65260522130))).map Grid.toRows)
private def box5382_3_gram8_run0 : Option (Grid 12) := box5382_3_gram8_run0Rows.map Grid.ofRows
private theorem box5382_3_gram8_run0_eq : (box5382_3_gram0_right.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b65260522130)) = box5382_3_gram8_run0 := by decide +kernel

private def box5382_3_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram8_run0.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a052603251303210a3b765a7b387))).map Grid.toRows)
private def box5382_3_gram8_run8 : Option (Grid 12) := box5382_3_gram8_run8Rows.map Grid.ofRows
private theorem box5382_3_gram8_run8_eq : (box5382_3_gram8_run0.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a052603251303210a3b765a7b387)) = box5382_3_gram8_run8 := by decide +kernel

private def box5382_3_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_3_gram8_run8.bind (run row5382Orientation.signs 5 0x10a5a175a075a1737153))).map Grid.toRows)
private def box5382_3_gram8_run16 : Option (Grid 12) := box5382_3_gram8_run16Rows.map Grid.ofRows
private theorem box5382_3_gram8_run16_eq : (box5382_3_gram8_run8.bind (run row5382Orientation.signs 5 0x10a5a175a075a1737153)) = box5382_3_gram8_run16 := by decide +kernel

private theorem box5382_3_gram8_run : box5382_3_gram0_right.bind (run row5382Orientation.signs 21 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b65260522130) = box5382_3_gram8_run16 :=
  run_from_eq row5382Orientation.signs 8 13 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b65260522130 box5382_3_gram8_run0_eq (run_from_eq row5382Orientation.signs 8 5 0x10a5a175a075a17371535062a052603251303210a3b765a7b387 box5382_3_gram8_run8_eq (box5382_3_gram8_run16_eq))

def box5382_3_gram8 : Tree 12 := .close 21 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b65260522130
private theorem box5382_3_gram8_checked : box5382_3_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_3_gram8_run (by decide +kernel)

def box5382_3_gram0 : Tree 12 := .split 16 0x657276206032326132102130326121303210b2a5a29551633261213051203210 5 6 (105566850434610) box5382_3_gram1 box5382_3_gram8
private theorem box5382_3_gram0_checked : box5382_3_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_3_start = true :=
  Tree.checkToFrom_split_eq box5382_3_gram0_run box5382_3_gram0_left_eq box5382_3_gram0_right_eq box5382_3_gram1_checked box5382_3_gram8_checked

def box5382_3 : CoherenceTree 12 := .box box5382_3_gram0

theorem box5382_3_checked : box5382_3.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box5382_3_gram0)
    box5382_3_start_eq box5382_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
