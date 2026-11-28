module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box18175_6_start : Option (Grid 12) := box18175_6_startRows.map Grid.ofRows
private theorem box18175_6_start_eq : (some (angleStart row18175Pattern row18175Cuts (206004498580110, 206373934487043))) = box18175_6_start := by decide +kernel

private def box18175_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_start.bind (run row18175Orientation.signs 20 0x213032102153213032102153a1523210215342312130321021534230213032102153804121303210))).map Grid.toRows)
private def box18175_6_gram0_run0 : Option (Grid 12) := box18175_6_gram0_run0Rows.map Grid.ofRows
private theorem box18175_6_gram0_run0_eq : (box18175_6_start.bind (run row18175Orientation.signs 20 0x213032102153213032102153a1523210215342312130321021534230213032102153804121303210)) = box18175_6_gram0_run0 := by decide +kernel

private theorem box18175_6_gram0_run : box18175_6_start.bind (run row18175Orientation.signs 20 0x213032102153213032102153a1523210215342312130321021534230213032102153804121303210) = box18175_6_gram0_run0 :=
  box18175_6_gram0_run0_eq

private def box18175_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram0_run0 0 0 1 10 (127717173041943) false).map Grid.toRows)
private def box18175_6_gram0_left : Option (Grid 12) := box18175_6_gram0_leftRows.map Grid.ofRows
private theorem box18175_6_gram0_left_eq : splitChild? row18175Orientation.signs box18175_6_gram0_run0 0 0 1 10 (127717173041943) false = box18175_6_gram0_left := by decide +kernel

private def box18175_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram0_run0 0 0 1 10 (127717173041943) true).map Grid.toRows)
private def box18175_6_gram0_right : Option (Grid 12) := box18175_6_gram0_rightRows.map Grid.ofRows
private theorem box18175_6_gram0_right_eq : splitChild? row18175Orientation.signs box18175_6_gram0_run0 0 0 1 10 (127717173041943) true = box18175_6_gram0_right := by decide +kernel

private def box18175_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram0_left.bind (run row18175Orientation.signs 31 0x312032baa3b7b3a7a2b521a5a2b3ba73b352ba32b231a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b721a5b352a152b2a1ba2121303210))).map Grid.toRows)
private def box18175_6_gram1_run0 : Option (Grid 12) := box18175_6_gram1_run0Rows.map Grid.ofRows
private theorem box18175_6_gram1_run0_eq : (box18175_6_gram0_left.bind (run row18175Orientation.signs 31 0x312032baa3b7b3a7a2b521a5a2b3ba73b352ba32b231a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b721a5b352a152b2a1ba2121303210)) = box18175_6_gram1_run0 := by decide +kernel

private theorem box18175_6_gram1_run : box18175_6_gram0_left.bind (run row18175Orientation.signs 31 0x312032baa3b7b3a7a2b521a5a2b3ba73b352ba32b231a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b721a5b352a152b2a1ba2121303210) = box18175_6_gram1_run0 :=
  box18175_6_gram1_run0_eq

def box18175_6_gram1 : Tree 12 := .close 31 0x312032baa3b7b3a7a2b521a5a2b3ba73b352ba32b231a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b721a5b352a152b2a1ba2121303210
private theorem box18175_6_gram1_checked : box18175_6_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_6_gram1_run (by decide +kernel)

private def box18175_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram0_right.bind (run row18175Orientation.signs 17 0x2130421032102153213032102153213032102153213032102153ba71502121303210))).map Grid.toRows)
private def box18175_6_gram2_run0 : Option (Grid 12) := box18175_6_gram2_run0Rows.map Grid.ofRows
private theorem box18175_6_gram2_run0_eq : (box18175_6_gram0_right.bind (run row18175Orientation.signs 17 0x2130421032102153213032102153213032102153213032102153ba71502121303210)) = box18175_6_gram2_run0 := by decide +kernel

private theorem box18175_6_gram2_run : box18175_6_gram0_right.bind (run row18175Orientation.signs 17 0x2130421032102153213032102153213032102153213032102153ba71502121303210) = box18175_6_gram2_run0 :=
  box18175_6_gram2_run0_eq

private def box18175_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram2_run0 0 0 3 10 (-69272801517319) false).map Grid.toRows)
private def box18175_6_gram2_left : Option (Grid 12) := box18175_6_gram2_leftRows.map Grid.ofRows
private theorem box18175_6_gram2_left_eq : splitChild? row18175Orientation.signs box18175_6_gram2_run0 0 0 3 10 (-69272801517319) false = box18175_6_gram2_left := by decide +kernel

private def box18175_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram2_run0 0 0 3 10 (-69272801517319) true).map Grid.toRows)
private def box18175_6_gram2_right : Option (Grid 12) := box18175_6_gram2_rightRows.map Grid.ofRows
private theorem box18175_6_gram2_right_eq : splitChild? row18175Orientation.signs box18175_6_gram2_run0 0 0 3 10 (-69272801517319) true = box18175_6_gram2_right := by decide +kernel

private def box18175_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram2_left.bind (run row18175Orientation.signs 7 0x53212130532032b5b2a3a341b3a7))).map Grid.toRows)
private def box18175_6_gram3_run0 : Option (Grid 12) := box18175_6_gram3_run0Rows.map Grid.ofRows
private theorem box18175_6_gram3_run0_eq : (box18175_6_gram2_left.bind (run row18175Orientation.signs 7 0x53212130532032b5b2a3a341b3a7)) = box18175_6_gram3_run0 := by decide +kernel

private theorem box18175_6_gram3_run : box18175_6_gram2_left.bind (run row18175Orientation.signs 7 0x53212130532032b5b2a3a341b3a7) = box18175_6_gram3_run0 :=
  box18175_6_gram3_run0_eq

def box18175_6_gram3 : Tree 12 := .close 7 0x53212130532032b5b2a3a341b3a7
private theorem box18175_6_gram3_checked : box18175_6_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_6_gram3_run (by decide +kernel)

private def box18175_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram2_right.bind (run row18175Orientation.signs 9 0x913292a6a69292a6a69292a6a69292a692a3))).map Grid.toRows)
private def box18175_6_gram4_run0 : Option (Grid 12) := box18175_6_gram4_run0Rows.map Grid.ofRows
private theorem box18175_6_gram4_run0_eq : (box18175_6_gram2_right.bind (run row18175Orientation.signs 9 0x913292a6a69292a6a69292a6a69292a692a3)) = box18175_6_gram4_run0 := by decide +kernel

private theorem box18175_6_gram4_run : box18175_6_gram2_right.bind (run row18175Orientation.signs 9 0x913292a6a69292a6a69292a6a69292a692a3) = box18175_6_gram4_run0 :=
  box18175_6_gram4_run0_eq

private def box18175_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram4_run0 0 0 1 10 (167045553764493) false).map Grid.toRows)
private def box18175_6_gram4_left : Option (Grid 12) := box18175_6_gram4_leftRows.map Grid.ofRows
private theorem box18175_6_gram4_left_eq : splitChild? row18175Orientation.signs box18175_6_gram4_run0 0 0 1 10 (167045553764493) false = box18175_6_gram4_left := by decide +kernel

private def box18175_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram4_run0 0 0 1 10 (167045553764493) true).map Grid.toRows)
private def box18175_6_gram4_right : Option (Grid 12) := box18175_6_gram4_rightRows.map Grid.ofRows
private theorem box18175_6_gram4_right_eq : splitChild? row18175Orientation.signs box18175_6_gram4_run0 0 0 1 10 (167045553764493) true = box18175_6_gram4_right := by decide +kernel

private def box18175_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram4_left.bind (run row18175Orientation.signs 10 0x82b182a1a8b7a8b187b175b1b251b1a5a051ba21))).map Grid.toRows)
private def box18175_6_gram5_run0 : Option (Grid 12) := box18175_6_gram5_run0Rows.map Grid.ofRows
private theorem box18175_6_gram5_run0_eq : (box18175_6_gram4_left.bind (run row18175Orientation.signs 10 0x82b182a1a8b7a8b187b175b1b251b1a5a051ba21)) = box18175_6_gram5_run0 := by decide +kernel

private theorem box18175_6_gram5_run : box18175_6_gram4_left.bind (run row18175Orientation.signs 10 0x82b182a1a8b7a8b187b175b1b251b1a5a051ba21) = box18175_6_gram5_run0 :=
  box18175_6_gram5_run0_eq

private def box18175_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram5_run0 0 0 3 10 (-44668454801649) false).map Grid.toRows)
private def box18175_6_gram5_left : Option (Grid 12) := box18175_6_gram5_leftRows.map Grid.ofRows
private theorem box18175_6_gram5_left_eq : splitChild? row18175Orientation.signs box18175_6_gram5_run0 0 0 3 10 (-44668454801649) false = box18175_6_gram5_left := by decide +kernel

private def box18175_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram5_run0 0 0 3 10 (-44668454801649) true).map Grid.toRows)
private def box18175_6_gram5_right : Option (Grid 12) := box18175_6_gram5_rightRows.map Grid.ofRows
private theorem box18175_6_gram5_right_eq : splitChild? row18175Orientation.signs box18175_6_gram5_run0 0 0 3 10 (-44668454801649) true = box18175_6_gram5_right := by decide +kernel

private def box18175_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram5_left.bind (run row18175Orientation.signs 32 0x879298729862973287b172b1728182712130321021878296928672b5b1a5b2a392a375937293ba73b352953282b19871ba212130321021878296928672b5b2a3759372939132987172a0b3a797a395a392a370a3))).map Grid.toRows)
private def box18175_6_gram6_run0 : Option (Grid 12) := box18175_6_gram6_run0Rows.map Grid.ofRows
private theorem box18175_6_gram6_run0_eq : (box18175_6_gram5_left.bind (run row18175Orientation.signs 32 0x879298729862973287b172b1728182712130321021878296928672b5b1a5b2a392a375937293ba73b352953282b19871ba212130321021878296928672b5b2a3759372939132987172a0b3a797a395a392a370a3)) = box18175_6_gram6_run0 := by decide +kernel

private def box18175_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram6_run0.bind (run row18175Orientation.signs 10 0x879298729862973287b172b17281827121303210))).map Grid.toRows)
private def box18175_6_gram6_run32 : Option (Grid 12) := box18175_6_gram6_run32Rows.map Grid.ofRows
private theorem box18175_6_gram6_run32_eq : (box18175_6_gram6_run0.bind (run row18175Orientation.signs 10 0x879298729862973287b172b17281827121303210)) = box18175_6_gram6_run32 := by decide +kernel

private theorem box18175_6_gram6_run : box18175_6_gram5_left.bind (run row18175Orientation.signs 42 0x879298729862973287b172b1728182712130321021878296928672b5b1a5b2a392a375937293ba73b352953282b19871ba212130321021878296928672b5b2a3759372939132987172a0b3a797a395a392a370a3) = box18175_6_gram6_run32 :=
  run_from_eq row18175Orientation.signs 32 10 0x879298729862973287b172b1728182712130321021878296928672b5b1a5b2a392a375937293ba73b352953282b19871ba212130321021878296928672b5b2a3759372939132987172a0b3a797a395a392a370a3 box18175_6_gram6_run0_eq (box18175_6_gram6_run32_eq)

def box18175_6_gram6 : Tree 12 := .close 42 0x879298729862973287b172b1728182712130321021878296928672b5b1a5b2a392a375937293ba73b352953282b19871ba212130321021878296928672b5b2a3759372939132987172a0b3a797a395a392a370a3
private theorem box18175_6_gram6_checked : box18175_6_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box18175_6_gram6_run (by decide +kernel)

private def box18175_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram5_right.bind (run row18175Orientation.signs 10 0x21404296649892a6a6929862827192a372a3a253))).map Grid.toRows)
private def box18175_6_gram7_run0 : Option (Grid 12) := box18175_6_gram7_run0Rows.map Grid.ofRows
private theorem box18175_6_gram7_run0_eq : (box18175_6_gram5_right.bind (run row18175Orientation.signs 10 0x21404296649892a6a6929862827192a372a3a253)) = box18175_6_gram7_run0 := by decide +kernel

private theorem box18175_6_gram7_run : box18175_6_gram5_right.bind (run row18175Orientation.signs 10 0x21404296649892a6a6929862827192a372a3a253) = box18175_6_gram7_run0 :=
  box18175_6_gram7_run0_eq

def box18175_6_gram7 : Tree 12 := .close 10 0x21404296649892a6a6929862827192a372a3a253
private theorem box18175_6_gram7_checked : box18175_6_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box18175_6_gram7_run (by decide +kernel)

def box18175_6_gram5 : Tree 12 := .split 10 0x82b182a1a8b7a8b187b175b1b251b1a5a051ba21 3 10 (-44668454801649) box18175_6_gram6 box18175_6_gram7
private theorem box18175_6_gram5_checked : box18175_6_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box18175_6_gram5_run box18175_6_gram5_left_eq box18175_6_gram5_right_eq box18175_6_gram6_checked box18175_6_gram7_checked

private def box18175_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram4_right.bind (run row18175Orientation.signs 9 0x807187b190a370a3a043ba71a451a041a431))).map Grid.toRows)
private def box18175_6_gram8_run0 : Option (Grid 12) := box18175_6_gram8_run0Rows.map Grid.ofRows
private theorem box18175_6_gram8_run0_eq : (box18175_6_gram4_right.bind (run row18175Orientation.signs 9 0x807187b190a370a3a043ba71a451a041a431)) = box18175_6_gram8_run0 := by decide +kernel

private theorem box18175_6_gram8_run : box18175_6_gram4_right.bind (run row18175Orientation.signs 9 0x807187b190a370a3a043ba71a451a041a431) = box18175_6_gram8_run0 :=
  box18175_6_gram8_run0_eq

private def box18175_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram8_run0 0 0 1 10 (186709744125768) false).map Grid.toRows)
private def box18175_6_gram8_left : Option (Grid 12) := box18175_6_gram8_leftRows.map Grid.ofRows
private theorem box18175_6_gram8_left_eq : splitChild? row18175Orientation.signs box18175_6_gram8_run0 0 0 1 10 (186709744125768) false = box18175_6_gram8_left := by decide +kernel

private def box18175_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_6_gram8_run0 0 0 1 10 (186709744125768) true).map Grid.toRows)
private def box18175_6_gram8_right : Option (Grid 12) := box18175_6_gram8_rightRows.map Grid.ofRows
private theorem box18175_6_gram8_right_eq : splitChild? row18175Orientation.signs box18175_6_gram8_run0 0 0 1 10 (186709744125768) true = box18175_6_gram8_right := by decide +kernel

private def box18175_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram8_left.bind (run row18175Orientation.signs 29 0xa8212130a820a8b78296a894809492a3a253986287b18271807132a09840b1a59354905495a392a372a371a370a3a25354a1a051a341a041a431))).map Grid.toRows)
private def box18175_6_gram9_run0 : Option (Grid 12) := box18175_6_gram9_run0Rows.map Grid.ofRows
private theorem box18175_6_gram9_run0_eq : (box18175_6_gram8_left.bind (run row18175Orientation.signs 29 0xa8212130a820a8b78296a894809492a3a253986287b18271807132a09840b1a59354905495a392a372a371a370a3a25354a1a051a341a041a431)) = box18175_6_gram9_run0 := by decide +kernel

private theorem box18175_6_gram9_run : box18175_6_gram8_left.bind (run row18175Orientation.signs 29 0xa8212130a820a8b78296a894809492a3a253986287b18271807132a09840b1a59354905495a392a372a371a370a3a25354a1a051a341a041a431) = box18175_6_gram9_run0 :=
  box18175_6_gram9_run0_eq

def box18175_6_gram9 : Tree 12 := .close 29 0xa8212130a820a8b78296a894809492a3a253986287b18271807132a09840b1a59354905495a392a372a371a370a3a25354a1a051a341a041a431
private theorem box18175_6_gram9_checked : box18175_6_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box18175_6_gram9_run (by decide +kernel)

private def box18175_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_6_gram8_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_6_gram10_run0 : Option (Grid 12) := box18175_6_gram10_run0Rows.map Grid.ofRows
private theorem box18175_6_gram10_run0_eq : (box18175_6_gram8_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_6_gram10_run0 := by decide +kernel

private theorem box18175_6_gram10_run : box18175_6_gram8_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_6_gram10_run0 :=
  box18175_6_gram10_run0_eq

def box18175_6_gram10 : Tree 12 := .close 1 0xa031
private theorem box18175_6_gram10_checked : box18175_6_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box18175_6_gram10_run (by decide +kernel)

def box18175_6_gram8 : Tree 12 := .split 9 0x807187b190a370a3a043ba71a451a041a431 1 10 (186709744125768) box18175_6_gram9 box18175_6_gram10
private theorem box18175_6_gram8_checked : box18175_6_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box18175_6_gram8_run box18175_6_gram8_left_eq box18175_6_gram8_right_eq box18175_6_gram9_checked box18175_6_gram10_checked

def box18175_6_gram4 : Tree 12 := .split 9 0x913292a6a69292a6a69292a6a69292a692a3 1 10 (167045553764493) box18175_6_gram5 box18175_6_gram8
private theorem box18175_6_gram4_checked : box18175_6_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_6_gram4_run box18175_6_gram4_left_eq box18175_6_gram4_right_eq box18175_6_gram5_checked box18175_6_gram8_checked

def box18175_6_gram2 : Tree 12 := .split 17 0x2130421032102153213032102153213032102153213032102153ba71502121303210 3 10 (-69272801517319) box18175_6_gram3 box18175_6_gram4
private theorem box18175_6_gram2_checked : box18175_6_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_6_gram2_run box18175_6_gram2_left_eq box18175_6_gram2_right_eq box18175_6_gram3_checked box18175_6_gram4_checked

def box18175_6_gram0 : Tree 12 := .split 20 0x213032102153213032102153a1523210215342312130321021534230213032102153804121303210 1 10 (127717173041943) box18175_6_gram1 box18175_6_gram2
private theorem box18175_6_gram0_checked : box18175_6_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_6_start = true :=
  Tree.checkToFrom_split_eq box18175_6_gram0_run box18175_6_gram0_left_eq box18175_6_gram0_right_eq box18175_6_gram1_checked box18175_6_gram2_checked

def box18175_6 : CoherenceTree 12 := .box box18175_6_gram0

theorem box18175_6_checked : box18175_6.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box18175_6_gram0)
    box18175_6_start_eq box18175_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
