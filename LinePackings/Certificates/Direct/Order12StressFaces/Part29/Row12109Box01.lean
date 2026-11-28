module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12109_1_start : Option (Grid 12) := box12109_1_startRows.map Grid.ofRows
private theorem box12109_1_start_eq : (some (angleStart row12109Pattern row12109Cuts (204157319045446, 204526754952379))) = box12109_1_start := by decide +kernel

private def box12109_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_start.bind (run row12109Orientation.signs 3 0x321075b89174))).map Grid.toRows)
private def box12109_1_gram0_run0 : Option (Grid 12) := box12109_1_gram0_run0Rows.map Grid.ofRows
private theorem box12109_1_gram0_run0_eq : (box12109_1_start.bind (run row12109Orientation.signs 3 0x321075b89174)) = box12109_1_gram0_run0 := by decide +kernel

private theorem box12109_1_gram0_run : box12109_1_start.bind (run row12109Orientation.signs 3 0x321075b89174) = box12109_1_gram0_run0 :=
  box12109_1_gram0_run0_eq

private def box12109_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram0_run0 0 0 2 8 (-109603744591010) false).map Grid.toRows)
private def box12109_1_gram0_left : Option (Grid 12) := box12109_1_gram0_leftRows.map Grid.ofRows
private theorem box12109_1_gram0_left_eq : splitChild? row12109Orientation.signs box12109_1_gram0_run0 0 0 2 8 (-109603744591010) false = box12109_1_gram0_left := by decide +kernel

private def box12109_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram0_run0 0 0 2 8 (-109603744591010) true).map Grid.toRows)
private def box12109_1_gram0_right : Option (Grid 12) := box12109_1_gram0_rightRows.map Grid.ofRows
private theorem box12109_1_gram0_right_eq : splitChild? row12109Orientation.signs box12109_1_gram0_run0 0 0 2 8 (-109603744591010) true = box12109_1_gram0_right := by decide +kernel

private def box12109_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram0_left.bind (run row12109Orientation.signs 4 0x92b672b6b2853280))).map Grid.toRows)
private def box12109_1_gram1_run0 : Option (Grid 12) := box12109_1_gram1_run0Rows.map Grid.ofRows
private theorem box12109_1_gram1_run0_eq : (box12109_1_gram0_left.bind (run row12109Orientation.signs 4 0x92b672b6b2853280)) = box12109_1_gram1_run0 := by decide +kernel

private theorem box12109_1_gram1_run : box12109_1_gram0_left.bind (run row12109Orientation.signs 4 0x92b672b6b2853280) = box12109_1_gram1_run0 :=
  box12109_1_gram1_run0_eq

private def box12109_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram1_run0 0 0 2 3 (77666886971907) false).map Grid.toRows)
private def box12109_1_gram1_left : Option (Grid 12) := box12109_1_gram1_leftRows.map Grid.ofRows
private theorem box12109_1_gram1_left_eq : splitChild? row12109Orientation.signs box12109_1_gram1_run0 0 0 2 3 (77666886971907) false = box12109_1_gram1_left := by decide +kernel

private def box12109_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram1_run0 0 0 2 3 (77666886971907) true).map Grid.toRows)
private def box12109_1_gram1_right : Option (Grid 12) := box12109_1_gram1_rightRows.map Grid.ofRows
private theorem box12109_1_gram1_right_eq : splitChild? row12109Orientation.signs box12109_1_gram1_run0 0 0 2 3 (77666886971907) true = box12109_1_gram1_right := by decide +kernel

private def box12109_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram1_left.bind (run row12109Orientation.signs 4 0xb296927172832130))).map Grid.toRows)
private def box12109_1_gram2_run0 : Option (Grid 12) := box12109_1_gram2_run0Rows.map Grid.ofRows
private theorem box12109_1_gram2_run0_eq : (box12109_1_gram1_left.bind (run row12109Orientation.signs 4 0xb296927172832130)) = box12109_1_gram2_run0 := by decide +kernel

private theorem box12109_1_gram2_run : box12109_1_gram1_left.bind (run row12109Orientation.signs 4 0xb296927172832130) = box12109_1_gram2_run0 :=
  box12109_1_gram2_run0_eq

private def box12109_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram2_run0 0 0 2 8 (-157065249771695) false).map Grid.toRows)
private def box12109_1_gram2_left : Option (Grid 12) := box12109_1_gram2_leftRows.map Grid.ofRows
private theorem box12109_1_gram2_left_eq : splitChild? row12109Orientation.signs box12109_1_gram2_run0 0 0 2 8 (-157065249771695) false = box12109_1_gram2_left := by decide +kernel

private def box12109_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram2_run0 0 0 2 8 (-157065249771695) true).map Grid.toRows)
private def box12109_1_gram2_right : Option (Grid 12) := box12109_1_gram2_rightRows.map Grid.ofRows
private theorem box12109_1_gram2_right_eq : splitChild? row12109Orientation.signs box12109_1_gram2_run0 0 0 2 8 (-157065249771695) true = box12109_1_gram2_right := by decide +kernel

private def box12109_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram2_left.bind (run row12109Orientation.signs 32 0x81b991b781b7b197b1a491a4a194b4a29172b962a132927142712130b12032102197b296728591a4a13292712130321075b995b8a9b7429721977283a253b9629271213032102197b2967283927121303210219772839582b082b962))).map Grid.toRows)
private def box12109_1_gram3_run0 : Option (Grid 12) := box12109_1_gram3_run0Rows.map Grid.ofRows
private theorem box12109_1_gram3_run0_eq : (box12109_1_gram2_left.bind (run row12109Orientation.signs 32 0x81b991b781b7b197b1a491a4a194b4a29172b962a132927142712130b12032102197b296728591a4a13292712130321075b995b8a9b7429721977283a253b9629271213032102197b2967283927121303210219772839582b082b962)) = box12109_1_gram3_run0 := by decide +kernel

private def box12109_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram3_run0.bind (run row12109Orientation.signs 14 0x81b991b781b7b197b1a491a4a194b4a29172b962a132927142712130))).map Grid.toRows)
private def box12109_1_gram3_run32 : Option (Grid 12) := box12109_1_gram3_run32Rows.map Grid.ofRows
private theorem box12109_1_gram3_run32_eq : (box12109_1_gram3_run0.bind (run row12109Orientation.signs 14 0x81b991b781b7b197b1a491a4a194b4a29172b962a132927142712130)) = box12109_1_gram3_run32 := by decide +kernel

private theorem box12109_1_gram3_run : box12109_1_gram2_left.bind (run row12109Orientation.signs 46 0x81b991b781b7b197b1a491a4a194b4a29172b962a132927142712130b12032102197b296728591a4a13292712130321075b995b8a9b7429721977283a253b9629271213032102197b2967283927121303210219772839582b082b962) = box12109_1_gram3_run32 :=
  run_from_eq row12109Orientation.signs 32 14 0x81b991b781b7b197b1a491a4a194b4a29172b962a132927142712130b12032102197b296728591a4a13292712130321075b995b8a9b7429721977283a253b9629271213032102197b2967283927121303210219772839582b082b962 box12109_1_gram3_run0_eq (box12109_1_gram3_run32_eq)

def box12109_1_gram3 : Tree 12 := .close 46 0x81b991b781b7b197b1a491a4a194b4a29172b962a132927142712130b12032102197b296728591a4a13292712130321075b995b8a9b7429721977283a253b9629271213032102197b2967283927121303210219772839582b082b962
private theorem box12109_1_gram3_checked : box12109_1_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box12109_1_gram3_run (by decide +kernel)

private def box12109_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_1_gram4_run0 : Option (Grid 12) := box12109_1_gram4_run0Rows.map Grid.ofRows
private theorem box12109_1_gram4_run0_eq : (box12109_1_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_1_gram4_run0 := by decide +kernel

private theorem box12109_1_gram4_run : box12109_1_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_1_gram4_run0 :=
  box12109_1_gram4_run0_eq

private def box12109_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram4_run0 0 0 2 3 (46173810600773) false).map Grid.toRows)
private def box12109_1_gram4_left : Option (Grid 12) := box12109_1_gram4_leftRows.map Grid.ofRows
private theorem box12109_1_gram4_left_eq : splitChild? row12109Orientation.signs box12109_1_gram4_run0 0 0 2 3 (46173810600773) false = box12109_1_gram4_left := by decide +kernel

private def box12109_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram4_run0 0 0 2 3 (46173810600773) true).map Grid.toRows)
private def box12109_1_gram4_right : Option (Grid 12) := box12109_1_gram4_rightRows.map Grid.ofRows
private theorem box12109_1_gram4_right_eq : splitChild? row12109Orientation.signs box12109_1_gram4_run0 0 0 2 3 (46173810600773) true = box12109_1_gram4_right := by decide +kernel

private def box12109_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram4_left.bind (run row12109Orientation.signs 13 0xb296b9a4b4a292714271a9b7429721977283b962729192712130))).map Grid.toRows)
private def box12109_1_gram5_run0 : Option (Grid 12) := box12109_1_gram5_run0Rows.map Grid.ofRows
private theorem box12109_1_gram5_run0_eq : (box12109_1_gram4_left.bind (run row12109Orientation.signs 13 0xb296b9a4b4a292714271a9b7429721977283b962729192712130)) = box12109_1_gram5_run0 := by decide +kernel

private theorem box12109_1_gram5_run : box12109_1_gram4_left.bind (run row12109Orientation.signs 13 0xb296b9a4b4a292714271a9b7429721977283b962729192712130) = box12109_1_gram5_run0 :=
  box12109_1_gram5_run0_eq

def box12109_1_gram5 : Tree 12 := .close 13 0xb296b9a4b4a292714271a9b7429721977283b962729192712130
private theorem box12109_1_gram5_checked : box12109_1_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box12109_1_gram5_run (by decide +kernel)

private def box12109_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram4_right.bind (run row12109Orientation.signs 3 0x807272912130))).map Grid.toRows)
private def box12109_1_gram6_run0 : Option (Grid 12) := box12109_1_gram6_run0Rows.map Grid.ofRows
private theorem box12109_1_gram6_run0_eq : (box12109_1_gram4_right.bind (run row12109Orientation.signs 3 0x807272912130)) = box12109_1_gram6_run0 := by decide +kernel

private theorem box12109_1_gram6_run : box12109_1_gram4_right.bind (run row12109Orientation.signs 3 0x807272912130) = box12109_1_gram6_run0 :=
  box12109_1_gram6_run0_eq

def box12109_1_gram6 : Tree 12 := .close 3 0x807272912130
private theorem box12109_1_gram6_checked : box12109_1_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box12109_1_gram6_run (by decide +kernel)

def box12109_1_gram4 : Tree 12 := .split 3 0x92b672b6b285 2 3 (46173810600773) box12109_1_gram5 box12109_1_gram6
private theorem box12109_1_gram4_checked : box12109_1_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_1_gram4_run box12109_1_gram4_left_eq box12109_1_gram4_right_eq box12109_1_gram5_checked box12109_1_gram6_checked

def box12109_1_gram2 : Tree 12 := .split 4 0xb296927172832130 2 8 (-157065249771695) box12109_1_gram3 box12109_1_gram4
private theorem box12109_1_gram2_checked : box12109_1_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_1_gram2_run box12109_1_gram2_left_eq box12109_1_gram2_right_eq box12109_1_gram3_checked box12109_1_gram4_checked

private def box12109_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram1_right.bind (run row12109Orientation.signs 3 0x738272912130))).map Grid.toRows)
private def box12109_1_gram7_run0 : Option (Grid 12) := box12109_1_gram7_run0Rows.map Grid.ofRows
private theorem box12109_1_gram7_run0_eq : (box12109_1_gram1_right.bind (run row12109Orientation.signs 3 0x738272912130)) = box12109_1_gram7_run0 := by decide +kernel

private theorem box12109_1_gram7_run : box12109_1_gram1_right.bind (run row12109Orientation.signs 3 0x738272912130) = box12109_1_gram7_run0 :=
  box12109_1_gram7_run0_eq

def box12109_1_gram7 : Tree 12 := .close 3 0x738272912130
private theorem box12109_1_gram7_checked : box12109_1_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_1_gram7_run (by decide +kernel)

def box12109_1_gram1 : Tree 12 := .split 4 0x92b672b6b2853280 2 3 (77666886971907) box12109_1_gram2 box12109_1_gram7
private theorem box12109_1_gram1_checked : box12109_1_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_1_gram1_run box12109_1_gram1_left_eq box12109_1_gram1_right_eq box12109_1_gram2_checked box12109_1_gram7_checked

private theorem box12109_1_gram8_run : box12109_1_gram0_right.bind (run row12109Orientation.signs 0 0x0) = box12109_1_gram0_right :=
  run_from_zero row12109Orientation.signs 0 box12109_1_gram0_right

private def box12109_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram0_right 0 0 2 3 (81845624984238) false).map Grid.toRows)
private def box12109_1_gram8_left : Option (Grid 12) := box12109_1_gram8_leftRows.map Grid.ofRows
private theorem box12109_1_gram8_left_eq : splitChild? row12109Orientation.signs box12109_1_gram0_right 0 0 2 3 (81845624984238) false = box12109_1_gram8_left := by decide +kernel

private def box12109_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram0_right 0 0 2 3 (81845624984238) true).map Grid.toRows)
private def box12109_1_gram8_right : Option (Grid 12) := box12109_1_gram8_rightRows.map Grid.ofRows
private theorem box12109_1_gram8_right_eq : splitChild? row12109Orientation.signs box12109_1_gram0_right 0 0 2 3 (81845624984238) true = box12109_1_gram8_right := by decide +kernel

private def box12109_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram8_left.bind (run row12109Orientation.signs 5 0x927172a572a3a2532130))).map Grid.toRows)
private def box12109_1_gram9_run0 : Option (Grid 12) := box12109_1_gram9_run0Rows.map Grid.ofRows
private theorem box12109_1_gram9_run0_eq : (box12109_1_gram8_left.bind (run row12109Orientation.signs 5 0x927172a572a3a2532130)) = box12109_1_gram9_run0 := by decide +kernel

private theorem box12109_1_gram9_run : box12109_1_gram8_left.bind (run row12109Orientation.signs 5 0x927172a572a3a2532130) = box12109_1_gram9_run0 :=
  box12109_1_gram9_run0_eq

private def box12109_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram9_run0 0 0 2 8 (-62142239410325) false).map Grid.toRows)
private def box12109_1_gram9_left : Option (Grid 12) := box12109_1_gram9_leftRows.map Grid.ofRows
private theorem box12109_1_gram9_left_eq : splitChild? row12109Orientation.signs box12109_1_gram9_run0 0 0 2 8 (-62142239410325) false = box12109_1_gram9_left := by decide +kernel

private def box12109_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram9_run0 0 0 2 8 (-62142239410325) true).map Grid.toRows)
private def box12109_1_gram9_right : Option (Grid 12) := box12109_1_gram9_rightRows.map Grid.ofRows
private theorem box12109_1_gram9_right_eq : splitChild? row12109Orientation.signs box12109_1_gram9_run0 0 0 2 8 (-62142239410325) true = box12109_1_gram9_right := by decide +kernel

private def box12109_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram9_left.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_1_gram10_run0 : Option (Grid 12) := box12109_1_gram10_run0Rows.map Grid.ofRows
private theorem box12109_1_gram10_run0_eq : (box12109_1_gram9_left.bind (run row12109Orientation.signs 1 0x7285)) = box12109_1_gram10_run0 := by decide +kernel

private theorem box12109_1_gram10_run : box12109_1_gram9_left.bind (run row12109Orientation.signs 1 0x7285) = box12109_1_gram10_run0 :=
  box12109_1_gram10_run0_eq

private def box12109_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram10_run0 0 0 2 3 (48263179606939) false).map Grid.toRows)
private def box12109_1_gram10_left : Option (Grid 12) := box12109_1_gram10_leftRows.map Grid.ofRows
private theorem box12109_1_gram10_left_eq : splitChild? row12109Orientation.signs box12109_1_gram10_run0 0 0 2 3 (48263179606939) false = box12109_1_gram10_left := by decide +kernel

private def box12109_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_1_gram10_run0 0 0 2 3 (48263179606939) true).map Grid.toRows)
private def box12109_1_gram10_right : Option (Grid 12) := box12109_1_gram10_rightRows.map Grid.ofRows
private theorem box12109_1_gram10_right_eq : splitChild? row12109Orientation.signs box12109_1_gram10_run0 0 0 2 3 (48263179606939) true = box12109_1_gram10_right := by decide +kernel

private def box12109_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram10_left.bind (run row12109Orientation.signs 13 0x312032b7219792b6b296b2859271b9a7a98772a37283a8322130))).map Grid.toRows)
private def box12109_1_gram11_run0 : Option (Grid 12) := box12109_1_gram11_run0Rows.map Grid.ofRows
private theorem box12109_1_gram11_run0_eq : (box12109_1_gram10_left.bind (run row12109Orientation.signs 13 0x312032b7219792b6b296b2859271b9a7a98772a37283a8322130)) = box12109_1_gram11_run0 := by decide +kernel

private theorem box12109_1_gram11_run : box12109_1_gram10_left.bind (run row12109Orientation.signs 13 0x312032b7219792b6b296b2859271b9a7a98772a37283a8322130) = box12109_1_gram11_run0 :=
  box12109_1_gram11_run0_eq

def box12109_1_gram11 : Tree 12 := .close 13 0x312032b7219792b6b296b2859271b9a7a98772a37283a8322130
private theorem box12109_1_gram11_checked : box12109_1_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box12109_1_gram11_run (by decide +kernel)

private def box12109_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram10_right.bind (run row12109Orientation.signs 7 0x4271724142a74297729192712130))).map Grid.toRows)
private def box12109_1_gram12_run0 : Option (Grid 12) := box12109_1_gram12_run0Rows.map Grid.ofRows
private theorem box12109_1_gram12_run0_eq : (box12109_1_gram10_right.bind (run row12109Orientation.signs 7 0x4271724142a74297729192712130)) = box12109_1_gram12_run0 := by decide +kernel

private theorem box12109_1_gram12_run : box12109_1_gram10_right.bind (run row12109Orientation.signs 7 0x4271724142a74297729192712130) = box12109_1_gram12_run0 :=
  box12109_1_gram12_run0_eq

def box12109_1_gram12 : Tree 12 := .close 7 0x4271724142a74297729192712130
private theorem box12109_1_gram12_checked : box12109_1_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box12109_1_gram12_run (by decide +kernel)

def box12109_1_gram10 : Tree 12 := .split 1 0x7285 2 3 (48263179606939) box12109_1_gram11 box12109_1_gram12
private theorem box12109_1_gram10_checked : box12109_1_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box12109_1_gram10_run box12109_1_gram10_left_eq box12109_1_gram10_right_eq box12109_1_gram11_checked box12109_1_gram12_checked

private def box12109_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram9_right.bind (run row12109Orientation.signs 12 0xb3a8a8b7b387b8a3b382a832b8a7a387b296b9859582a832))).map Grid.toRows)
private def box12109_1_gram13_run0 : Option (Grid 12) := box12109_1_gram13_run0Rows.map Grid.ofRows
private theorem box12109_1_gram13_run0_eq : (box12109_1_gram9_right.bind (run row12109Orientation.signs 12 0xb3a8a8b7b387b8a3b382a832b8a7a387b296b9859582a832)) = box12109_1_gram13_run0 := by decide +kernel

private theorem box12109_1_gram13_run : box12109_1_gram9_right.bind (run row12109Orientation.signs 12 0xb3a8a8b7b387b8a3b382a832b8a7a387b296b9859582a832) = box12109_1_gram13_run0 :=
  box12109_1_gram13_run0_eq

def box12109_1_gram13 : Tree 12 := .close 12 0xb3a8a8b7b387b8a3b382a832b8a7a387b296b9859582a832
private theorem box12109_1_gram13_checked : box12109_1_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box12109_1_gram13_run (by decide +kernel)

def box12109_1_gram9 : Tree 12 := .split 5 0x927172a572a3a2532130 2 8 (-62142239410325) box12109_1_gram10 box12109_1_gram13
private theorem box12109_1_gram9_checked : box12109_1_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box12109_1_gram9_run box12109_1_gram9_left_eq box12109_1_gram9_right_eq box12109_1_gram10_checked box12109_1_gram13_checked

private def box12109_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_1_gram8_right.bind (run row12109Orientation.signs 18 0x403242714031432140212130321042a772a372412130321042a742977291927172302130))).map Grid.toRows)
private def box12109_1_gram14_run0 : Option (Grid 12) := box12109_1_gram14_run0Rows.map Grid.ofRows
private theorem box12109_1_gram14_run0_eq : (box12109_1_gram8_right.bind (run row12109Orientation.signs 18 0x403242714031432140212130321042a772a372412130321042a742977291927172302130)) = box12109_1_gram14_run0 := by decide +kernel

private theorem box12109_1_gram14_run : box12109_1_gram8_right.bind (run row12109Orientation.signs 18 0x403242714031432140212130321042a772a372412130321042a742977291927172302130) = box12109_1_gram14_run0 :=
  box12109_1_gram14_run0_eq

def box12109_1_gram14 : Tree 12 := .close 18 0x403242714031432140212130321042a772a372412130321042a742977291927172302130
private theorem box12109_1_gram14_checked : box12109_1_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box12109_1_gram14_run (by decide +kernel)

def box12109_1_gram8 : Tree 12 := .split 0 0x0 2 3 (81845624984238) box12109_1_gram9 box12109_1_gram14
private theorem box12109_1_gram8_checked : box12109_1_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_1_gram8_run box12109_1_gram8_left_eq box12109_1_gram8_right_eq box12109_1_gram9_checked box12109_1_gram14_checked

def box12109_1_gram0 : Tree 12 := .split 3 0x321075b89174 2 8 (-109603744591010) box12109_1_gram1 box12109_1_gram8
private theorem box12109_1_gram0_checked : box12109_1_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_1_start = true :=
  Tree.checkToFrom_split_eq box12109_1_gram0_run box12109_1_gram0_left_eq box12109_1_gram0_right_eq box12109_1_gram1_checked box12109_1_gram8_checked

def box12109_1 : CoherenceTree 12 := .box box12109_1_gram0

theorem box12109_1_checked : box12109_1.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12109_1_gram0)
    box12109_1_start_eq box12109_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
