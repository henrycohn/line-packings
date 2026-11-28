module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box18175_7_start : Option (Grid 12) := box18175_7_startRows.map Grid.ofRows
private theorem box18175_7_start_eq : (some (angleStart row18175Pattern row18175Cuts (206373934487043, 206743370393976))) = box18175_7_start := by decide +kernel

private def box18175_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_start.bind (run row18175Orientation.signs 19 0x2130321021532130321021533210215342312130321021534230213032102153804121303210))).map Grid.toRows)
private def box18175_7_gram0_run0 : Option (Grid 12) := box18175_7_gram0_run0Rows.map Grid.ofRows
private theorem box18175_7_gram0_run0_eq : (box18175_7_start.bind (run row18175Orientation.signs 19 0x2130321021532130321021533210215342312130321021534230213032102153804121303210)) = box18175_7_gram0_run0 := by decide +kernel

private theorem box18175_7_gram0_run : box18175_7_start.bind (run row18175Orientation.signs 19 0x2130321021532130321021533210215342312130321021534230213032102153804121303210) = box18175_7_gram0_run0 :=
  box18175_7_gram0_run0_eq

private def box18175_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram0_run0 0 0 1 10 (128022070358675) false).map Grid.toRows)
private def box18175_7_gram0_left : Option (Grid 12) := box18175_7_gram0_leftRows.map Grid.ofRows
private theorem box18175_7_gram0_left_eq : splitChild? row18175Orientation.signs box18175_7_gram0_run0 0 0 1 10 (128022070358675) false = box18175_7_gram0_left := by decide +kernel

private def box18175_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram0_run0 0 0 1 10 (128022070358675) true).map Grid.toRows)
private def box18175_7_gram0_right : Option (Grid 12) := box18175_7_gram0_rightRows.map Grid.ofRows
private theorem box18175_7_gram0_right_eq : splitChild? row18175Orientation.signs box18175_7_gram0_run0 0 0 1 10 (128022070358675) true = box18175_7_gram0_right := by decide +kernel

private def box18175_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram0_left.bind (run row18175Orientation.signs 20 0xa152a231a3b7ba73b352b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5))).map Grid.toRows)
private def box18175_7_gram1_run0 : Option (Grid 12) := box18175_7_gram1_run0Rows.map Grid.ofRows
private theorem box18175_7_gram1_run0_eq : (box18175_7_gram0_left.bind (run row18175Orientation.signs 20 0xa152a231a3b7ba73b352b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5)) = box18175_7_gram1_run0 := by decide +kernel

private theorem box18175_7_gram1_run : box18175_7_gram0_left.bind (run row18175Orientation.signs 20 0xa152a231a3b7ba73b352b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5) = box18175_7_gram1_run0 :=
  box18175_7_gram1_run0_eq

def box18175_7_gram1 : Tree 12 := .close 20 0xa152a231a3b7ba73b352b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5
private theorem box18175_7_gram1_checked : box18175_7_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_7_gram1_run (by decide +kernel)

private def box18175_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram0_right.bind (run row18175Orientation.signs 17 0x50212130321021532130421032102153213032102153213032102153ba7121303210))).map Grid.toRows)
private def box18175_7_gram2_run0 : Option (Grid 12) := box18175_7_gram2_run0Rows.map Grid.ofRows
private theorem box18175_7_gram2_run0_eq : (box18175_7_gram0_right.bind (run row18175Orientation.signs 17 0x50212130321021532130421032102153213032102153213032102153ba7121303210)) = box18175_7_gram2_run0 := by decide +kernel

private theorem box18175_7_gram2_run : box18175_7_gram0_right.bind (run row18175Orientation.signs 17 0x50212130321021532130421032102153213032102153213032102153ba7121303210) = box18175_7_gram2_run0 :=
  box18175_7_gram2_run0_eq

private def box18175_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram2_run0 0 0 3 10 (-69309102965920) false).map Grid.toRows)
private def box18175_7_gram2_left : Option (Grid 12) := box18175_7_gram2_leftRows.map Grid.ofRows
private theorem box18175_7_gram2_left_eq : splitChild? row18175Orientation.signs box18175_7_gram2_run0 0 0 3 10 (-69309102965920) false = box18175_7_gram2_left := by decide +kernel

private def box18175_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram2_run0 0 0 3 10 (-69309102965920) true).map Grid.toRows)
private def box18175_7_gram2_right : Option (Grid 12) := box18175_7_gram2_rightRows.map Grid.ofRows
private theorem box18175_7_gram2_right_eq : splitChild? row18175Orientation.signs box18175_7_gram2_run0 0 0 3 10 (-69309102965920) true = box18175_7_gram2_right := by decide +kernel

private def box18175_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram2_left.bind (run row18175Orientation.signs 6 0x3251213032b5b2a3a341b3a7))).map Grid.toRows)
private def box18175_7_gram3_run0 : Option (Grid 12) := box18175_7_gram3_run0Rows.map Grid.ofRows
private theorem box18175_7_gram3_run0_eq : (box18175_7_gram2_left.bind (run row18175Orientation.signs 6 0x3251213032b5b2a3a341b3a7)) = box18175_7_gram3_run0 := by decide +kernel

private theorem box18175_7_gram3_run : box18175_7_gram2_left.bind (run row18175Orientation.signs 6 0x3251213032b5b2a3a341b3a7) = box18175_7_gram3_run0 :=
  box18175_7_gram3_run0_eq

def box18175_7_gram3 : Tree 12 := .close 6 0x3251213032b5b2a3a341b3a7
private theorem box18175_7_gram3_checked : box18175_7_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_7_gram3_run (by decide +kernel)

private def box18175_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram2_right.bind (run row18175Orientation.signs 8 0x92a6a69292a6a69292a6a69292a692a3))).map Grid.toRows)
private def box18175_7_gram4_run0 : Option (Grid 12) := box18175_7_gram4_run0Rows.map Grid.ofRows
private theorem box18175_7_gram4_run0_eq : (box18175_7_gram2_right.bind (run row18175Orientation.signs 8 0x92a6a69292a6a69292a6a69292a692a3)) = box18175_7_gram4_run0 := by decide +kernel

private theorem box18175_7_gram4_run : box18175_7_gram2_right.bind (run row18175Orientation.signs 8 0x92a6a69292a6a69292a6a69292a692a3) = box18175_7_gram4_run0 :=
  box18175_7_gram4_run0_eq

private def box18175_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram4_run0 0 0 1 10 (167382720376325) false).map Grid.toRows)
private def box18175_7_gram4_left : Option (Grid 12) := box18175_7_gram4_leftRows.map Grid.ofRows
private theorem box18175_7_gram4_left_eq : splitChild? row18175Orientation.signs box18175_7_gram4_run0 0 0 1 10 (167382720376325) false = box18175_7_gram4_left := by decide +kernel

private def box18175_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram4_run0 0 0 1 10 (167382720376325) true).map Grid.toRows)
private def box18175_7_gram4_right : Option (Grid 12) := box18175_7_gram4_rightRows.map Grid.ofRows
private theorem box18175_7_gram4_right_eq : splitChild? row18175Orientation.signs box18175_7_gram4_run0 0 0 1 10 (167382720376325) true = box18175_7_gram4_right := by decide +kernel

private def box18175_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram4_left.bind (run row18175Orientation.signs 5 0x87b175b1b1a5a051ba21))).map Grid.toRows)
private def box18175_7_gram5_run0 : Option (Grid 12) := box18175_7_gram5_run0Rows.map Grid.ofRows
private theorem box18175_7_gram5_run0_eq : (box18175_7_gram4_left.bind (run row18175Orientation.signs 5 0x87b175b1b1a5a051ba21)) = box18175_7_gram5_run0 := by decide +kernel

private theorem box18175_7_gram5_run : box18175_7_gram4_left.bind (run row18175Orientation.signs 5 0x87b175b1b1a5a051ba21) = box18175_7_gram5_run0 :=
  box18175_7_gram5_run0_eq

private def box18175_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram5_run0 0 0 3 10 (-45227852219350) false).map Grid.toRows)
private def box18175_7_gram5_left : Option (Grid 12) := box18175_7_gram5_leftRows.map Grid.ofRows
private theorem box18175_7_gram5_left_eq : splitChild? row18175Orientation.signs box18175_7_gram5_run0 0 0 3 10 (-45227852219350) false = box18175_7_gram5_left := by decide +kernel

private def box18175_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram5_run0 0 0 3 10 (-45227852219350) true).map Grid.toRows)
private def box18175_7_gram5_right : Option (Grid 12) := box18175_7_gram5_rightRows.map Grid.ofRows
private theorem box18175_7_gram5_right_eq : splitChild? row18175Orientation.signs box18175_7_gram5_run0 0 0 3 10 (-45227852219350) true = box18175_7_gram5_right := by decide +kernel

private def box18175_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram5_left.bind (run row18175Orientation.signs 26 0x928672b5759372939532913282969286987191329286b05282b182718296b2a37293a873987172a0b3a797a395a392a391a370a3))).map Grid.toRows)
private def box18175_7_gram6_run0 : Option (Grid 12) := box18175_7_gram6_run0Rows.map Grid.ofRows
private theorem box18175_7_gram6_run0_eq : (box18175_7_gram5_left.bind (run row18175Orientation.signs 26 0x928672b5759372939532913282969286987191329286b05282b182718296b2a37293a873987172a0b3a797a395a392a391a370a3)) = box18175_7_gram6_run0 := by decide +kernel

private theorem box18175_7_gram6_run : box18175_7_gram5_left.bind (run row18175Orientation.signs 26 0x928672b5759372939532913282969286987191329286b05282b182718296b2a37293a873987172a0b3a797a395a392a391a370a3) = box18175_7_gram6_run0 :=
  box18175_7_gram6_run0_eq

private def box18175_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram6_run0 0 0 1 10 (147702395367500) false).map Grid.toRows)
private def box18175_7_gram6_left : Option (Grid 12) := box18175_7_gram6_leftRows.map Grid.ofRows
private theorem box18175_7_gram6_left_eq : splitChild? row18175Orientation.signs box18175_7_gram6_run0 0 0 1 10 (147702395367500) false = box18175_7_gram6_left := by decide +kernel

private def box18175_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram6_run0 0 0 1 10 (147702395367500) true).map Grid.toRows)
private def box18175_7_gram6_right : Option (Grid 12) := box18175_7_gram6_rightRows.map Grid.ofRows
private theorem box18175_7_gram6_right_eq : splitChild? row18175Orientation.signs box18175_7_gram6_run0 0 0 1 10 (147702395367500) true = box18175_7_gram6_right := by decide +kernel

private def box18175_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram6_left.bind (run row18175Orientation.signs 16 0x72b1b2817281b2313210b3a78296b1a592a3ba73b352b2a1ba212130321021a5))).map Grid.toRows)
private def box18175_7_gram7_run0 : Option (Grid 12) := box18175_7_gram7_run0Rows.map Grid.ofRows
private theorem box18175_7_gram7_run0_eq : (box18175_7_gram6_left.bind (run row18175Orientation.signs 16 0x72b1b2817281b2313210b3a78296b1a592a3ba73b352b2a1ba212130321021a5)) = box18175_7_gram7_run0 := by decide +kernel

private theorem box18175_7_gram7_run : box18175_7_gram6_left.bind (run row18175Orientation.signs 16 0x72b1b2817281b2313210b3a78296b1a592a3ba73b352b2a1ba212130321021a5) = box18175_7_gram7_run0 :=
  box18175_7_gram7_run0_eq

def box18175_7_gram7 : Tree 12 := .close 16 0x72b1b2817281b2313210b3a78296b1a592a3ba73b352b2a1ba212130321021a5
private theorem box18175_7_gram7_checked : box18175_7_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box18175_7_gram7_run (by decide +kernel)

private def box18175_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram6_right.bind (run row18175Orientation.signs 27 0xb08480a2b052805285b180b1b431b231b03132a0b310b3a7b0a78296b4a5b1a5a89470a3986254a1ba7198718271a451a051a041a431))).map Grid.toRows)
private def box18175_7_gram8_run0 : Option (Grid 12) := box18175_7_gram8_run0Rows.map Grid.ofRows
private theorem box18175_7_gram8_run0_eq : (box18175_7_gram6_right.bind (run row18175Orientation.signs 27 0xb08480a2b052805285b180b1b431b231b03132a0b310b3a7b0a78296b4a5b1a5a89470a3986254a1ba7198718271a451a051a041a431)) = box18175_7_gram8_run0 := by decide +kernel

private theorem box18175_7_gram8_run : box18175_7_gram6_right.bind (run row18175Orientation.signs 27 0xb08480a2b052805285b180b1b431b231b03132a0b310b3a7b0a78296b4a5b1a5a89470a3986254a1ba7198718271a451a051a041a431) = box18175_7_gram8_run0 :=
  box18175_7_gram8_run0_eq

def box18175_7_gram8 : Tree 12 := .close 27 0xb08480a2b052805285b180b1b431b231b03132a0b310b3a7b0a78296b4a5b1a5a89470a3986254a1ba7198718271a451a051a041a431
private theorem box18175_7_gram8_checked : box18175_7_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box18175_7_gram8_run (by decide +kernel)

def box18175_7_gram6 : Tree 12 := .split 26 0x928672b5759372939532913282969286987191329286b05282b182718296b2a37293a873987172a0b3a797a395a392a391a370a3 1 10 (147702395367500) box18175_7_gram7 box18175_7_gram8
private theorem box18175_7_gram6_checked : box18175_7_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box18175_7_gram6_run box18175_7_gram6_left_eq box18175_7_gram6_right_eq box18175_7_gram7_checked box18175_7_gram8_checked

private def box18175_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram5_right.bind (run row18175Orientation.signs 32 0x4210429692a332402140213042106498429692a3a253214398628271324021304210649892a6429692a3a2532153a69298623240649892a64296a6929862649892a6a69298628271829692a372a3a253))).map Grid.toRows)
private def box18175_7_gram9_run0 : Option (Grid 12) := box18175_7_gram9_run0Rows.map Grid.ofRows
private theorem box18175_7_gram9_run0_eq : (box18175_7_gram5_right.bind (run row18175Orientation.signs 32 0x4210429692a332402140213042106498429692a3a253214398628271324021304210649892a6429692a3a2532153a69298623240649892a64296a6929862649892a6a69298628271829692a372a3a253)) = box18175_7_gram9_run0 := by decide +kernel

private def box18175_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram9_run0.bind (run row18175Orientation.signs 8 0x4210429692a332402140213042106498))).map Grid.toRows)
private def box18175_7_gram9_run32 : Option (Grid 12) := box18175_7_gram9_run32Rows.map Grid.ofRows
private theorem box18175_7_gram9_run32_eq : (box18175_7_gram9_run0.bind (run row18175Orientation.signs 8 0x4210429692a332402140213042106498)) = box18175_7_gram9_run32 := by decide +kernel

private theorem box18175_7_gram9_run : box18175_7_gram5_right.bind (run row18175Orientation.signs 40 0x4210429692a332402140213042106498429692a3a253214398628271324021304210649892a6429692a3a2532153a69298623240649892a64296a6929862649892a6a69298628271829692a372a3a253) = box18175_7_gram9_run32 :=
  run_from_eq row18175Orientation.signs 32 8 0x4210429692a332402140213042106498429692a3a253214398628271324021304210649892a6429692a3a2532153a69298623240649892a64296a6929862649892a6a69298628271829692a372a3a253 box18175_7_gram9_run0_eq (box18175_7_gram9_run32_eq)

def box18175_7_gram9 : Tree 12 := .close 40 0x4210429692a332402140213042106498429692a3a253214398628271324021304210649892a6429692a3a2532153a69298623240649892a64296a6929862649892a6a69298628271829692a372a3a253
private theorem box18175_7_gram9_checked : box18175_7_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box18175_7_gram9_run (by decide +kernel)

def box18175_7_gram5 : Tree 12 := .split 5 0x87b175b1b1a5a051ba21 3 10 (-45227852219350) box18175_7_gram6 box18175_7_gram9
private theorem box18175_7_gram5_checked : box18175_7_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box18175_7_gram5_run box18175_7_gram5_left_eq box18175_7_gram5_right_eq box18175_7_gram6_checked box18175_7_gram9_checked

private def box18175_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram4_right.bind (run row18175Orientation.signs 13 0x807171a370a387b1a34171a390a3a043ba71a451a351a041a431))).map Grid.toRows)
private def box18175_7_gram10_run0 : Option (Grid 12) := box18175_7_gram10_run0Rows.map Grid.ofRows
private theorem box18175_7_gram10_run0_eq : (box18175_7_gram4_right.bind (run row18175Orientation.signs 13 0x807171a370a387b1a34171a390a3a043ba71a451a351a041a431)) = box18175_7_gram10_run0 := by decide +kernel

private theorem box18175_7_gram10_run : box18175_7_gram4_right.bind (run row18175Orientation.signs 13 0x807171a370a387b1a34171a390a3a043ba71a451a351a041a431) = box18175_7_gram10_run0 :=
  box18175_7_gram10_run0_eq

private def box18175_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram10_run0 0 0 1 10 (187063045385150) false).map Grid.toRows)
private def box18175_7_gram10_left : Option (Grid 12) := box18175_7_gram10_leftRows.map Grid.ofRows
private theorem box18175_7_gram10_left_eq : splitChild? row18175Orientation.signs box18175_7_gram10_run0 0 0 1 10 (187063045385150) false = box18175_7_gram10_left := by decide +kernel

private def box18175_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_7_gram10_run0 0 0 1 10 (187063045385150) true).map Grid.toRows)
private def box18175_7_gram10_right : Option (Grid 12) := box18175_7_gram10_rightRows.map Grid.ofRows
private theorem box18175_7_gram10_right_eq : splitChild? row18175Orientation.signs box18175_7_gram10_run0 0 0 1 10 (187063045385150) true = box18175_7_gram10_right := by decide +kernel

private def box18175_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram10_left.bind (run row18175Orientation.signs 30 0xa821a820a8b78296809492a3a253986287b1a87182718071a34132a09840b1a59354905495a392a372a371a370a3a25354a1a451a051a341a041a431))).map Grid.toRows)
private def box18175_7_gram11_run0 : Option (Grid 12) := box18175_7_gram11_run0Rows.map Grid.ofRows
private theorem box18175_7_gram11_run0_eq : (box18175_7_gram10_left.bind (run row18175Orientation.signs 30 0xa821a820a8b78296809492a3a253986287b1a87182718071a34132a09840b1a59354905495a392a372a371a370a3a25354a1a451a051a341a041a431)) = box18175_7_gram11_run0 := by decide +kernel

private theorem box18175_7_gram11_run : box18175_7_gram10_left.bind (run row18175Orientation.signs 30 0xa821a820a8b78296809492a3a253986287b1a87182718071a34132a09840b1a59354905495a392a372a371a370a3a25354a1a451a051a341a041a431) = box18175_7_gram11_run0 :=
  box18175_7_gram11_run0_eq

def box18175_7_gram11 : Tree 12 := .close 30 0xa821a820a8b78296809492a3a253986287b1a87182718071a34132a09840b1a59354905495a392a372a371a370a3a25354a1a451a051a341a041a431
private theorem box18175_7_gram11_checked : box18175_7_gram11.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box18175_7_gram11_run (by decide +kernel)

private def box18175_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_7_gram10_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_7_gram12_run0 : Option (Grid 12) := box18175_7_gram12_run0Rows.map Grid.ofRows
private theorem box18175_7_gram12_run0_eq : (box18175_7_gram10_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_7_gram12_run0 := by decide +kernel

private theorem box18175_7_gram12_run : box18175_7_gram10_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_7_gram12_run0 :=
  box18175_7_gram12_run0_eq

def box18175_7_gram12 : Tree 12 := .close 1 0xa031
private theorem box18175_7_gram12_checked : box18175_7_gram12.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box18175_7_gram12_run (by decide +kernel)

def box18175_7_gram10 : Tree 12 := .split 13 0x807171a370a387b1a34171a390a3a043ba71a451a351a041a431 1 10 (187063045385150) box18175_7_gram11 box18175_7_gram12
private theorem box18175_7_gram10_checked : box18175_7_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box18175_7_gram10_run box18175_7_gram10_left_eq box18175_7_gram10_right_eq box18175_7_gram11_checked box18175_7_gram12_checked

def box18175_7_gram4 : Tree 12 := .split 8 0x92a6a69292a6a69292a6a69292a692a3 1 10 (167382720376325) box18175_7_gram5 box18175_7_gram10
private theorem box18175_7_gram4_checked : box18175_7_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_7_gram4_run box18175_7_gram4_left_eq box18175_7_gram4_right_eq box18175_7_gram5_checked box18175_7_gram10_checked

def box18175_7_gram2 : Tree 12 := .split 17 0x50212130321021532130421032102153213032102153213032102153ba7121303210 3 10 (-69309102965920) box18175_7_gram3 box18175_7_gram4
private theorem box18175_7_gram2_checked : box18175_7_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_7_gram2_run box18175_7_gram2_left_eq box18175_7_gram2_right_eq box18175_7_gram3_checked box18175_7_gram4_checked

def box18175_7_gram0 : Tree 12 := .split 19 0x2130321021532130321021533210215342312130321021534230213032102153804121303210 1 10 (128022070358675) box18175_7_gram1 box18175_7_gram2
private theorem box18175_7_gram0_checked : box18175_7_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_7_start = true :=
  Tree.checkToFrom_split_eq box18175_7_gram0_run box18175_7_gram0_left_eq box18175_7_gram0_right_eq box18175_7_gram1_checked box18175_7_gram2_checked

def box18175_7 : CoherenceTree 12 := .box box18175_7_gram0

theorem box18175_7_checked : box18175_7.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18175_7_gram0)
    box18175_7_start_eq box18175_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
