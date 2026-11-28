module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box21513_7_start : Option (Grid 12) := box21513_7_startRows.map Grid.ofRows
private theorem box21513_7_start_eq : (some (angleStart row21513Pattern row21513Cuts (206373934487043, 206743370393976))) = box21513_7_start := by decide +kernel

private def box21513_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_start.bind (run row21513Orientation.signs 17 0x21532130321054324231213032102153423021303210215373829541853121303210))).map Grid.toRows)
private def box21513_7_gram0_run0 : Option (Grid 12) := box21513_7_gram0_run0Rows.map Grid.ofRows
private theorem box21513_7_gram0_run0_eq : (box21513_7_start.bind (run row21513Orientation.signs 17 0x21532130321054324231213032102153423021303210215373829541853121303210)) = box21513_7_gram0_run0 := by decide +kernel

private theorem box21513_7_gram0_run : box21513_7_start.bind (run row21513Orientation.signs 17 0x21532130321054324231213032102153423021303210215373829541853121303210) = box21513_7_gram0_run0 :=
  box21513_7_gram0_run0_eq

private def box21513_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram0_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box21513_7_gram0_left : Option (Grid 12) := box21513_7_gram0_leftRows.map Grid.ofRows
private theorem box21513_7_gram0_left_eq : splitChild? row21513Orientation.signs box21513_7_gram0_run0 0 0 4 7 (-113944985933378) false = box21513_7_gram0_left := by decide +kernel

private def box21513_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram0_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box21513_7_gram0_right : Option (Grid 12) := box21513_7_gram0_rightRows.map Grid.ofRows
private theorem box21513_7_gram0_right_eq : splitChild? row21513Orientation.signs box21513_7_gram0_run0 0 0 4 7 (-113944985933378) true = box21513_7_gram0_right := by decide +kernel

private def box21513_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram0_left.bind (run row21513Orientation.signs 18 0x541042105021213032102153213032102153213032102153213032107194215321303210))).map Grid.toRows)
private def box21513_7_gram1_run0 : Option (Grid 12) := box21513_7_gram1_run0Rows.map Grid.ofRows
private theorem box21513_7_gram1_run0_eq : (box21513_7_gram0_left.bind (run row21513Orientation.signs 18 0x541042105021213032102153213032102153213032102153213032107194215321303210)) = box21513_7_gram1_run0 := by decide +kernel

private theorem box21513_7_gram1_run : box21513_7_gram0_left.bind (run row21513Orientation.signs 18 0x541042105021213032102153213032102153213032102153213032107194215321303210) = box21513_7_gram1_run0 :=
  box21513_7_gram1_run0_eq

private def box21513_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram1_run0 0 0 0 7 (116139792878994) false).map Grid.toRows)
private def box21513_7_gram1_left : Option (Grid 12) := box21513_7_gram1_leftRows.map Grid.ofRows
private theorem box21513_7_gram1_left_eq : splitChild? row21513Orientation.signs box21513_7_gram1_run0 0 0 0 7 (116139792878994) false = box21513_7_gram1_left := by decide +kernel

private def box21513_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram1_run0 0 0 0 7 (116139792878994) true).map Grid.toRows)
private def box21513_7_gram1_right : Option (Grid 12) := box21513_7_gram1_rightRows.map Grid.ofRows
private theorem box21513_7_gram1_right_eq : splitChild? row21513Orientation.signs box21513_7_gram1_run0 0 0 0 7 (116139792878994) true = box21513_7_gram1_right := by decide +kernel

private theorem box21513_7_gram2_run : box21513_7_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_7_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_7_gram1_left

private def box21513_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram1_left 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box21513_7_gram2_left : Option (Grid 12) := box21513_7_gram2_leftRows.map Grid.ofRows
private theorem box21513_7_gram2_left_eq : splitChild? row21513Orientation.signs box21513_7_gram1_left 0 0 4 7 (-160344178163677) false = box21513_7_gram2_left := by decide +kernel

private def box21513_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram1_left 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box21513_7_gram2_right : Option (Grid 12) := box21513_7_gram2_rightRows.map Grid.ofRows
private theorem box21513_7_gram2_right_eq : splitChild? row21513Orientation.signs box21513_7_gram1_left 0 0 4 7 (-160344178163677) true = box21513_7_gram2_right := by decide +kernel

private theorem box21513_7_gram3_run : box21513_7_gram2_left.bind (run row21513Orientation.signs 0 0x0) = box21513_7_gram2_left :=
  run_from_zero row21513Orientation.signs 0 box21513_7_gram2_left

private def box21513_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram2_left 0 0 0 7 (70838004121503) false).map Grid.toRows)
private def box21513_7_gram3_left : Option (Grid 12) := box21513_7_gram3_leftRows.map Grid.ofRows
private theorem box21513_7_gram3_left_eq : splitChild? row21513Orientation.signs box21513_7_gram2_left 0 0 0 7 (70838004121503) false = box21513_7_gram3_left := by decide +kernel

private def box21513_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram2_left 0 0 0 7 (70838004121503) true).map Grid.toRows)
private def box21513_7_gram3_right : Option (Grid 12) := box21513_7_gram3_rightRows.map Grid.ofRows
private theorem box21513_7_gram3_right_eq : splitChild? row21513Orientation.signs box21513_7_gram2_left 0 0 0 7 (70838004121503) true = box21513_7_gram3_right := by decide +kernel

private def box21513_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram3_left.bind (run row21513Orientation.signs 4 0x7541547071307320))).map Grid.toRows)
private def box21513_7_gram4_run0 : Option (Grid 12) := box21513_7_gram4_run0Rows.map Grid.ofRows
private theorem box21513_7_gram4_run0_eq : (box21513_7_gram3_left.bind (run row21513Orientation.signs 4 0x7541547071307320)) = box21513_7_gram4_run0 := by decide +kernel

private theorem box21513_7_gram4_run : box21513_7_gram3_left.bind (run row21513Orientation.signs 4 0x7541547071307320) = box21513_7_gram4_run0 :=
  box21513_7_gram4_run0_eq

def box21513_7_gram4 : Tree 12 := .close 4 0x7541547071307320
private theorem box21513_7_gram4_checked : box21513_7_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_7_gram4_run (by decide +kernel)

private theorem box21513_7_gram5_run : box21513_7_gram3_right.bind (run row21513Orientation.signs 0 0x0) = box21513_7_gram3_right :=
  run_from_zero row21513Orientation.signs 0 box21513_7_gram3_right

private def box21513_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram3_right 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box21513_7_gram5_left : Option (Grid 12) := box21513_7_gram5_leftRows.map Grid.ofRows
private theorem box21513_7_gram5_left_eq : splitChild? row21513Orientation.signs box21513_7_gram3_right 0 0 4 7 (-183543774278827) false = box21513_7_gram5_left := by decide +kernel

private def box21513_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram3_right 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box21513_7_gram5_right : Option (Grid 12) := box21513_7_gram5_rightRows.map Grid.ofRows
private theorem box21513_7_gram5_right_eq : splitChild? row21513Orientation.signs box21513_7_gram3_right 0 0 4 7 (-183543774278827) true = box21513_7_gram5_right := by decide +kernel

private def box21513_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram5_left.bind (run row21513Orientation.signs 7 0x4021214042979281917471407194))).map Grid.toRows)
private def box21513_7_gram6_run0 : Option (Grid 12) := box21513_7_gram6_run0Rows.map Grid.ofRows
private theorem box21513_7_gram6_run0_eq : (box21513_7_gram5_left.bind (run row21513Orientation.signs 7 0x4021214042979281917471407194)) = box21513_7_gram6_run0 := by decide +kernel

private theorem box21513_7_gram6_run : box21513_7_gram5_left.bind (run row21513Orientation.signs 7 0x4021214042979281917471407194) = box21513_7_gram6_run0 :=
  box21513_7_gram6_run0_eq

def box21513_7_gram6 : Tree 12 := .close 7 0x4021214042979281917471407194
private theorem box21513_7_gram6_checked : box21513_7_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21513_7_gram6_run (by decide +kernel)

private def box21513_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram5_right.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_7_gram7_run0 : Option (Grid 12) := box21513_7_gram7_run0Rows.map Grid.ofRows
private theorem box21513_7_gram7_run0_eq : (box21513_7_gram5_right.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_7_gram7_run0 := by decide +kernel

private theorem box21513_7_gram7_run : box21513_7_gram5_right.bind (run row21513Orientation.signs 2 0x50415470) = box21513_7_gram7_run0 :=
  box21513_7_gram7_run0_eq

def box21513_7_gram7 : Tree 12 := .close 2 0x50415470
private theorem box21513_7_gram7_checked : box21513_7_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box21513_7_gram7_run (by decide +kernel)

def box21513_7_gram5 : Tree 12 := .split 0 0x0 4 7 (-183543774278827) box21513_7_gram6 box21513_7_gram7
private theorem box21513_7_gram5_checked : box21513_7_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box21513_7_gram5_run box21513_7_gram5_left_eq box21513_7_gram5_right_eq box21513_7_gram6_checked box21513_7_gram7_checked

def box21513_7_gram3 : Tree 12 := .split 0 0x0 0 7 (70838004121503) box21513_7_gram4 box21513_7_gram5
private theorem box21513_7_gram3_checked : box21513_7_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_7_gram3_run box21513_7_gram3_left_eq box21513_7_gram3_right_eq box21513_7_gram4_checked box21513_7_gram5_checked

private def box21513_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram2_right.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_7_gram8_run0 : Option (Grid 12) := box21513_7_gram8_run0Rows.map Grid.ofRows
private theorem box21513_7_gram8_run0_eq : (box21513_7_gram2_right.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_7_gram8_run0 := by decide +kernel

private theorem box21513_7_gram8_run : box21513_7_gram2_right.bind (run row21513Orientation.signs 2 0x50415470) = box21513_7_gram8_run0 :=
  box21513_7_gram8_run0_eq

def box21513_7_gram8 : Tree 12 := .close 2 0x50415470
private theorem box21513_7_gram8_checked : box21513_7_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_7_gram8_run (by decide +kernel)

def box21513_7_gram2 : Tree 12 := .split 0 0x0 4 7 (-160344178163677) box21513_7_gram3 box21513_7_gram8
private theorem box21513_7_gram2_checked : box21513_7_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_7_gram2_run box21513_7_gram2_left_eq box21513_7_gram2_right_eq box21513_7_gram3_checked box21513_7_gram8_checked

private def box21513_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram1_right.bind (run row21513Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21513_7_gram9_run0 : Option (Grid 12) := box21513_7_gram9_run0Rows.map Grid.ofRows
private theorem box21513_7_gram9_run0_eq : (box21513_7_gram1_right.bind (run row21513Orientation.signs 1 0x7320)) = box21513_7_gram9_run0 := by decide +kernel

private theorem box21513_7_gram9_run : box21513_7_gram1_right.bind (run row21513Orientation.signs 1 0x7320) = box21513_7_gram9_run0 :=
  box21513_7_gram9_run0_eq

private def box21513_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram9_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box21513_7_gram9_left : Option (Grid 12) := box21513_7_gram9_leftRows.map Grid.ofRows
private theorem box21513_7_gram9_left_eq : splitChild? row21513Orientation.signs box21513_7_gram9_run0 0 0 4 7 (-160344178163677) false = box21513_7_gram9_left := by decide +kernel

private def box21513_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram9_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box21513_7_gram9_right : Option (Grid 12) := box21513_7_gram9_rightRows.map Grid.ofRows
private theorem box21513_7_gram9_right_eq : splitChild? row21513Orientation.signs box21513_7_gram9_run0 0 0 4 7 (-160344178163677) true = box21513_7_gram9_right := by decide +kernel

private def box21513_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram9_left.bind (run row21513Orientation.signs 3 0x719491747140))).map Grid.toRows)
private def box21513_7_gram10_run0 : Option (Grid 12) := box21513_7_gram10_run0Rows.map Grid.ofRows
private theorem box21513_7_gram10_run0_eq : (box21513_7_gram9_left.bind (run row21513Orientation.signs 3 0x719491747140)) = box21513_7_gram10_run0 := by decide +kernel

private theorem box21513_7_gram10_run : box21513_7_gram9_left.bind (run row21513Orientation.signs 3 0x719491747140) = box21513_7_gram10_run0 :=
  box21513_7_gram10_run0_eq

private def box21513_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram10_run0 0 0 0 7 (161126230708091) false).map Grid.toRows)
private def box21513_7_gram10_left : Option (Grid 12) := box21513_7_gram10_leftRows.map Grid.ofRows
private theorem box21513_7_gram10_left_eq : splitChild? row21513Orientation.signs box21513_7_gram10_run0 0 0 0 7 (161126230708091) false = box21513_7_gram10_left := by decide +kernel

private def box21513_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram10_run0 0 0 0 7 (161126230708091) true).map Grid.toRows)
private def box21513_7_gram10_right : Option (Grid 12) := box21513_7_gram10_rightRows.map Grid.ofRows
private theorem box21513_7_gram10_right_eq : splitChild? row21513Orientation.signs box21513_7_gram10_run0 0 0 0 7 (161126230708091) true = box21513_7_gram10_right := by decide +kernel

private def box21513_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram10_left.bind (run row21513Orientation.signs 3 0x917475327340))).map Grid.toRows)
private def box21513_7_gram11_run0 : Option (Grid 12) := box21513_7_gram11_run0Rows.map Grid.ofRows
private theorem box21513_7_gram11_run0_eq : (box21513_7_gram10_left.bind (run row21513Orientation.signs 3 0x917475327340)) = box21513_7_gram11_run0 := by decide +kernel

private theorem box21513_7_gram11_run : box21513_7_gram10_left.bind (run row21513Orientation.signs 3 0x917475327340) = box21513_7_gram11_run0 :=
  box21513_7_gram11_run0_eq

private def box21513_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram11_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box21513_7_gram11_left : Option (Grid 12) := box21513_7_gram11_leftRows.map Grid.ofRows
private theorem box21513_7_gram11_left_eq : splitChild? row21513Orientation.signs box21513_7_gram11_run0 0 0 4 7 (-183543774278827) false = box21513_7_gram11_left := by decide +kernel

private def box21513_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram11_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box21513_7_gram11_right : Option (Grid 12) := box21513_7_gram11_rightRows.map Grid.ofRows
private theorem box21513_7_gram11_right_eq : splitChild? row21513Orientation.signs box21513_7_gram11_run0 0 0 4 7 (-183543774278827) true = box21513_7_gram11_right := by decide +kernel

private def box21513_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram11_left.bind (run row21513Orientation.signs 16 0x9130914390439372907292819071934132404297917492817194917473407140))).map Grid.toRows)
private def box21513_7_gram12_run0 : Option (Grid 12) := box21513_7_gram12_run0Rows.map Grid.ofRows
private theorem box21513_7_gram12_run0_eq : (box21513_7_gram11_left.bind (run row21513Orientation.signs 16 0x9130914390439372907292819071934132404297917492817194917473407140)) = box21513_7_gram12_run0 := by decide +kernel

private theorem box21513_7_gram12_run : box21513_7_gram11_left.bind (run row21513Orientation.signs 16 0x9130914390439372907292819071934132404297917492817194917473407140) = box21513_7_gram12_run0 :=
  box21513_7_gram12_run0_eq

def box21513_7_gram12 : Tree 12 := .close 16 0x9130914390439372907292819071934132404297917492817194917473407140
private theorem box21513_7_gram12_checked : box21513_7_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box21513_7_gram12_run (by decide +kernel)

private def box21513_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram11_right.bind (run row21513Orientation.signs 11 0x42104297214392813240429792759574917495717140))).map Grid.toRows)
private def box21513_7_gram13_run0 : Option (Grid 12) := box21513_7_gram13_run0Rows.map Grid.ofRows
private theorem box21513_7_gram13_run0_eq : (box21513_7_gram11_right.bind (run row21513Orientation.signs 11 0x42104297214392813240429792759574917495717140)) = box21513_7_gram13_run0 := by decide +kernel

private theorem box21513_7_gram13_run : box21513_7_gram11_right.bind (run row21513Orientation.signs 11 0x42104297214392813240429792759574917495717140) = box21513_7_gram13_run0 :=
  box21513_7_gram13_run0_eq

def box21513_7_gram13 : Tree 12 := .close 11 0x42104297214392813240429792759574917495717140
private theorem box21513_7_gram13_checked : box21513_7_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box21513_7_gram13_run (by decide +kernel)

def box21513_7_gram11 : Tree 12 := .split 3 0x917475327340 4 7 (-183543774278827) box21513_7_gram12 box21513_7_gram13
private theorem box21513_7_gram11_checked : box21513_7_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box21513_7_gram11_run box21513_7_gram11_left_eq box21513_7_gram11_right_eq box21513_7_gram12_checked box21513_7_gram13_checked

private def box21513_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram10_right.bind (run row21513Orientation.signs 12 0x214042972197927595749174745375329571734171407320))).map Grid.toRows)
private def box21513_7_gram14_run0 : Option (Grid 12) := box21513_7_gram14_run0Rows.map Grid.ofRows
private theorem box21513_7_gram14_run0_eq : (box21513_7_gram10_right.bind (run row21513Orientation.signs 12 0x214042972197927595749174745375329571734171407320)) = box21513_7_gram14_run0 := by decide +kernel

private theorem box21513_7_gram14_run : box21513_7_gram10_right.bind (run row21513Orientation.signs 12 0x214042972197927595749174745375329571734171407320) = box21513_7_gram14_run0 :=
  box21513_7_gram14_run0_eq

def box21513_7_gram14 : Tree 12 := .close 12 0x214042972197927595749174745375329571734171407320
private theorem box21513_7_gram14_checked : box21513_7_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box21513_7_gram14_run (by decide +kernel)

def box21513_7_gram10 : Tree 12 := .split 3 0x719491747140 0 7 (161126230708091) box21513_7_gram11 box21513_7_gram14
private theorem box21513_7_gram10_checked : box21513_7_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box21513_7_gram10_run box21513_7_gram10_left_eq box21513_7_gram10_right_eq box21513_7_gram11_checked box21513_7_gram14_checked

private theorem box21513_7_gram15_run : box21513_7_gram9_right.bind (run row21513Orientation.signs 0 0x0) = box21513_7_gram9_right :=
  run_from_zero row21513Orientation.signs 0 box21513_7_gram9_right

private def box21513_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram9_right 0 0 0 7 (161441581636485) false).map Grid.toRows)
private def box21513_7_gram15_left : Option (Grid 12) := box21513_7_gram15_leftRows.map Grid.ofRows
private theorem box21513_7_gram15_left_eq : splitChild? row21513Orientation.signs box21513_7_gram9_right 0 0 0 7 (161441581636485) false = box21513_7_gram15_left := by decide +kernel

private def box21513_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram9_right 0 0 0 7 (161441581636485) true).map Grid.toRows)
private def box21513_7_gram15_right : Option (Grid 12) := box21513_7_gram15_rightRows.map Grid.ofRows
private theorem box21513_7_gram15_right_eq : splitChild? row21513Orientation.signs box21513_7_gram9_right 0 0 0 7 (161441581636485) true = box21513_7_gram15_right := by decide +kernel

private def box21513_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram15_left.bind (run row21513Orientation.signs 32 0x42104297927595742143956275329281957173403240714021307420541042979174658270428532928142315021324071402130742071208510421042979174215370428032423132407140742042979281917471407120))).map Grid.toRows)
private def box21513_7_gram16_run0 : Option (Grid 12) := box21513_7_gram16_run0Rows.map Grid.ofRows
private theorem box21513_7_gram16_run0_eq : (box21513_7_gram15_left.bind (run row21513Orientation.signs 32 0x42104297927595742143956275329281957173403240714021307420541042979174658270428532928142315021324071402130742071208510421042979174215370428032423132407140742042979281917471407120)) = box21513_7_gram16_run0 := by decide +kernel

private def box21513_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram16_run0.bind (run row21513Orientation.signs 12 0x421042979275957421439562753292819571734032407140))).map Grid.toRows)
private def box21513_7_gram16_run32 : Option (Grid 12) := box21513_7_gram16_run32Rows.map Grid.ofRows
private theorem box21513_7_gram16_run32_eq : (box21513_7_gram16_run0.bind (run row21513Orientation.signs 12 0x421042979275957421439562753292819571734032407140)) = box21513_7_gram16_run32 := by decide +kernel

private theorem box21513_7_gram16_run : box21513_7_gram15_left.bind (run row21513Orientation.signs 44 0x42104297927595742143956275329281957173403240714021307420541042979174658270428532928142315021324071402130742071208510421042979174215370428032423132407140742042979281917471407120) = box21513_7_gram16_run32 :=
  run_from_eq row21513Orientation.signs 32 12 0x42104297927595742143956275329281957173403240714021307420541042979174658270428532928142315021324071402130742071208510421042979174215370428032423132407140742042979281917471407120 box21513_7_gram16_run0_eq (box21513_7_gram16_run32_eq)

def box21513_7_gram16 : Tree 12 := .close 44 0x42104297927595742143956275329281957173403240714021307420541042979174658270428532928142315021324071402130742071208510421042979174215370428032423132407140742042979281917471407120
private theorem box21513_7_gram16_checked : box21513_7_gram16.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box21513_7_gram16_run (by decide +kernel)

private def box21513_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram15_right.bind (run row21513Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21513_7_gram17_run0 : Option (Grid 12) := box21513_7_gram17_run0Rows.map Grid.ofRows
private theorem box21513_7_gram17_run0_eq : (box21513_7_gram15_right.bind (run row21513Orientation.signs 1 0x7320)) = box21513_7_gram17_run0 := by decide +kernel

private theorem box21513_7_gram17_run : box21513_7_gram15_right.bind (run row21513Orientation.signs 1 0x7320) = box21513_7_gram17_run0 :=
  box21513_7_gram17_run0_eq

private def box21513_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram17_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box21513_7_gram17_left : Option (Grid 12) := box21513_7_gram17_leftRows.map Grid.ofRows
private theorem box21513_7_gram17_left_eq : splitChild? row21513Orientation.signs box21513_7_gram17_run0 0 0 4 7 (-137144582048528) false = box21513_7_gram17_left := by decide +kernel

private def box21513_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram17_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box21513_7_gram17_right : Option (Grid 12) := box21513_7_gram17_rightRows.map Grid.ofRows
private theorem box21513_7_gram17_right_eq : splitChild? row21513Orientation.signs box21513_7_gram17_run0 0 0 4 7 (-137144582048528) true = box21513_7_gram17_right := by decide +kernel

private def box21513_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram17_left.bind (run row21513Orientation.signs 12 0x402121404297927595747532957154717194917473407140))).map Grid.toRows)
private def box21513_7_gram18_run0 : Option (Grid 12) := box21513_7_gram18_run0Rows.map Grid.ofRows
private theorem box21513_7_gram18_run0_eq : (box21513_7_gram17_left.bind (run row21513Orientation.signs 12 0x402121404297927595747532957154717194917473407140)) = box21513_7_gram18_run0 := by decide +kernel

private theorem box21513_7_gram18_run : box21513_7_gram17_left.bind (run row21513Orientation.signs 12 0x402121404297927595747532957154717194917473407140) = box21513_7_gram18_run0 :=
  box21513_7_gram18_run0_eq

def box21513_7_gram18 : Tree 12 := .close 12 0x402121404297927595747532957154717194917473407140
private theorem box21513_7_gram18_checked : box21513_7_gram18.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box21513_7_gram18_run (by decide +kernel)

private def box21513_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram17_right.bind (run row21513Orientation.signs 4 0x4297928191747140))).map Grid.toRows)
private def box21513_7_gram19_run0 : Option (Grid 12) := box21513_7_gram19_run0Rows.map Grid.ofRows
private theorem box21513_7_gram19_run0_eq : (box21513_7_gram17_right.bind (run row21513Orientation.signs 4 0x4297928191747140)) = box21513_7_gram19_run0 := by decide +kernel

private theorem box21513_7_gram19_run : box21513_7_gram17_right.bind (run row21513Orientation.signs 4 0x4297928191747140) = box21513_7_gram19_run0 :=
  box21513_7_gram19_run0_eq

def box21513_7_gram19 : Tree 12 := .close 4 0x4297928191747140
private theorem box21513_7_gram19_checked : box21513_7_gram19.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box21513_7_gram19_run (by decide +kernel)

def box21513_7_gram17 : Tree 12 := .split 1 0x7320 4 7 (-137144582048528) box21513_7_gram18 box21513_7_gram19
private theorem box21513_7_gram17_checked : box21513_7_gram17.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box21513_7_gram17_run box21513_7_gram17_left_eq box21513_7_gram17_right_eq box21513_7_gram18_checked box21513_7_gram19_checked

def box21513_7_gram15 : Tree 12 := .split 0 0x0 0 7 (161441581636485) box21513_7_gram16 box21513_7_gram17
private theorem box21513_7_gram15_checked : box21513_7_gram15.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box21513_7_gram15_run box21513_7_gram15_left_eq box21513_7_gram15_right_eq box21513_7_gram16_checked box21513_7_gram17_checked

def box21513_7_gram9 : Tree 12 := .split 1 0x7320 4 7 (-160344178163677) box21513_7_gram10 box21513_7_gram15
private theorem box21513_7_gram9_checked : box21513_7_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_7_gram9_run box21513_7_gram9_left_eq box21513_7_gram9_right_eq box21513_7_gram10_checked box21513_7_gram15_checked

def box21513_7_gram1 : Tree 12 := .split 18 0x541042105021213032102153213032102153213032102153213032107194215321303210 0 7 (116139792878994) box21513_7_gram2 box21513_7_gram9
private theorem box21513_7_gram1_checked : box21513_7_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_7_gram1_run box21513_7_gram1_left_eq box21513_7_gram1_right_eq box21513_7_gram2_checked box21513_7_gram9_checked

private def box21513_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram0_right.bind (run row21513Orientation.signs 7 0x7054541042102153502121303210))).map Grid.toRows)
private def box21513_7_gram20_run0 : Option (Grid 12) := box21513_7_gram20_run0Rows.map Grid.ofRows
private theorem box21513_7_gram20_run0_eq : (box21513_7_gram0_right.bind (run row21513Orientation.signs 7 0x7054541042102153502121303210)) = box21513_7_gram20_run0 := by decide +kernel

private theorem box21513_7_gram20_run : box21513_7_gram0_right.bind (run row21513Orientation.signs 7 0x7054541042102153502121303210) = box21513_7_gram20_run0 :=
  box21513_7_gram20_run0_eq

private def box21513_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram20_run0 0 0 0 7 (156920384825612) false).map Grid.toRows)
private def box21513_7_gram20_left : Option (Grid 12) := box21513_7_gram20_leftRows.map Grid.ofRows
private theorem box21513_7_gram20_left_eq : splitChild? row21513Orientation.signs box21513_7_gram20_run0 0 0 0 7 (156920384825612) false = box21513_7_gram20_left := by decide +kernel

private def box21513_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram20_run0 0 0 0 7 (156920384825612) true).map Grid.toRows)
private def box21513_7_gram20_right : Option (Grid 12) := box21513_7_gram20_rightRows.map Grid.ofRows
private theorem box21513_7_gram20_right_eq : splitChild? row21513Orientation.signs box21513_7_gram20_run0 0 0 0 7 (156920384825612) true = box21513_7_gram20_right := by decide +kernel

private def box21513_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram20_left.bind (run row21513Orientation.signs 2 0x54707540))).map Grid.toRows)
private def box21513_7_gram21_run0 : Option (Grid 12) := box21513_7_gram21_run0Rows.map Grid.ofRows
private theorem box21513_7_gram21_run0_eq : (box21513_7_gram20_left.bind (run row21513Orientation.signs 2 0x54707540)) = box21513_7_gram21_run0 := by decide +kernel

private theorem box21513_7_gram21_run : box21513_7_gram20_left.bind (run row21513Orientation.signs 2 0x54707540) = box21513_7_gram21_run0 :=
  box21513_7_gram21_run0_eq

def box21513_7_gram21 : Tree 12 := .close 2 0x54707540
private theorem box21513_7_gram21_checked : box21513_7_gram21.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box21513_7_gram21_run (by decide +kernel)

private def box21513_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram20_right.bind (run row21513Orientation.signs 1 0x7120))).map Grid.toRows)
private def box21513_7_gram22_run0 : Option (Grid 12) := box21513_7_gram22_run0Rows.map Grid.ofRows
private theorem box21513_7_gram22_run0_eq : (box21513_7_gram20_right.bind (run row21513Orientation.signs 1 0x7120)) = box21513_7_gram22_run0 := by decide +kernel

private theorem box21513_7_gram22_run : box21513_7_gram20_right.bind (run row21513Orientation.signs 1 0x7120) = box21513_7_gram22_run0 :=
  box21513_7_gram22_run0_eq

private def box21513_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram22_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box21513_7_gram22_left : Option (Grid 12) := box21513_7_gram22_leftRows.map Grid.ofRows
private theorem box21513_7_gram22_left_eq : splitChild? row21513Orientation.signs box21513_7_gram22_run0 0 0 4 7 (-67545793703079) false = box21513_7_gram22_left := by decide +kernel

private def box21513_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram22_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box21513_7_gram22_right : Option (Grid 12) := box21513_7_gram22_rightRows.map Grid.ofRows
private theorem box21513_7_gram22_right_eq : splitChild? row21513Orientation.signs box21513_7_gram22_run0 0 0 4 7 (-67545793703079) true = box21513_7_gram22_right := by decide +kernel

private def box21513_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram22_left.bind (run row21513Orientation.signs 10 0x7420421042972143324074204297928191747140))).map Grid.toRows)
private def box21513_7_gram23_run0 : Option (Grid 12) := box21513_7_gram23_run0Rows.map Grid.ofRows
private theorem box21513_7_gram23_run0_eq : (box21513_7_gram22_left.bind (run row21513Orientation.signs 10 0x7420421042972143324074204297928191747140)) = box21513_7_gram23_run0 := by decide +kernel

private theorem box21513_7_gram23_run : box21513_7_gram22_left.bind (run row21513Orientation.signs 10 0x7420421042972143324074204297928191747140) = box21513_7_gram23_run0 :=
  box21513_7_gram23_run0_eq

def box21513_7_gram23 : Tree 12 := .close 10 0x7420421042972143324074204297928191747140
private theorem box21513_7_gram23_checked : box21513_7_gram23.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box21513_7_gram23_run (by decide +kernel)

private def box21513_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram22_right.bind (run row21513Orientation.signs 2 0x54717140))).map Grid.toRows)
private def box21513_7_gram24_run0 : Option (Grid 12) := box21513_7_gram24_run0Rows.map Grid.ofRows
private theorem box21513_7_gram24_run0_eq : (box21513_7_gram22_right.bind (run row21513Orientation.signs 2 0x54717140)) = box21513_7_gram24_run0 := by decide +kernel

private theorem box21513_7_gram24_run : box21513_7_gram22_right.bind (run row21513Orientation.signs 2 0x54717140) = box21513_7_gram24_run0 :=
  box21513_7_gram24_run0_eq

private def box21513_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram24_run0 0 0 0 7 (181831877609794) false).map Grid.toRows)
private def box21513_7_gram24_left : Option (Grid 12) := box21513_7_gram24_leftRows.map Grid.ofRows
private theorem box21513_7_gram24_left_eq : splitChild? row21513Orientation.signs box21513_7_gram24_run0 0 0 0 7 (181831877609794) false = box21513_7_gram24_left := by decide +kernel

private def box21513_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram24_run0 0 0 0 7 (181831877609794) true).map Grid.toRows)
private def box21513_7_gram24_right : Option (Grid 12) := box21513_7_gram24_rightRows.map Grid.ofRows
private theorem box21513_7_gram24_right_eq : splitChild? row21513Orientation.signs box21513_7_gram24_run0 0 0 0 7 (181831877609794) true = box21513_7_gram24_right := by decide +kernel

private def box21513_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram24_left.bind (run row21513Orientation.signs 4 0x7052504154707540))).map Grid.toRows)
private def box21513_7_gram25_run0 : Option (Grid 12) := box21513_7_gram25_run0Rows.map Grid.ofRows
private theorem box21513_7_gram25_run0_eq : (box21513_7_gram24_left.bind (run row21513Orientation.signs 4 0x7052504154707540)) = box21513_7_gram25_run0 := by decide +kernel

private theorem box21513_7_gram25_run : box21513_7_gram24_left.bind (run row21513Orientation.signs 4 0x7052504154707540) = box21513_7_gram25_run0 :=
  box21513_7_gram25_run0_eq

def box21513_7_gram25 : Tree 12 := .close 4 0x7052504154707540
private theorem box21513_7_gram25_checked : box21513_7_gram25.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box21513_7_gram25_run (by decide +kernel)

private theorem box21513_7_gram26_run : box21513_7_gram24_right.bind (run row21513Orientation.signs 0 0x0) = box21513_7_gram24_right :=
  run_from_zero row21513Orientation.signs 0 box21513_7_gram24_right

private def box21513_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram24_right 0 0 4 7 (-44346197587930) false).map Grid.toRows)
private def box21513_7_gram26_left : Option (Grid 12) := box21513_7_gram26_leftRows.map Grid.ofRows
private theorem box21513_7_gram26_left_eq : splitChild? row21513Orientation.signs box21513_7_gram24_right 0 0 4 7 (-44346197587930) false = box21513_7_gram26_left := by decide +kernel

private def box21513_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_7_gram24_right 0 0 4 7 (-44346197587930) true).map Grid.toRows)
private def box21513_7_gram26_right : Option (Grid 12) := box21513_7_gram26_rightRows.map Grid.ofRows
private theorem box21513_7_gram26_right_eq : splitChild? row21513Orientation.signs box21513_7_gram24_right 0 0 4 7 (-44346197587930) true = box21513_7_gram26_right := by decide +kernel

private def box21513_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram26_left.bind (run row21513Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box21513_7_gram27_run0 : Option (Grid 12) := box21513_7_gram27_run0Rows.map Grid.ofRows
private theorem box21513_7_gram27_run0_eq : (box21513_7_gram26_left.bind (run row21513Orientation.signs 3 0x429792744270)) = box21513_7_gram27_run0 := by decide +kernel

private theorem box21513_7_gram27_run : box21513_7_gram26_left.bind (run row21513Orientation.signs 3 0x429792744270) = box21513_7_gram27_run0 :=
  box21513_7_gram27_run0_eq

def box21513_7_gram27 : Tree 12 := .close 3 0x429792744270
private theorem box21513_7_gram27_checked : box21513_7_gram27.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box21513_7_gram27_run (by decide +kernel)

private def box21513_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_7_gram26_right.bind (run row21513Orientation.signs 3 0x742042757540))).map Grid.toRows)
private def box21513_7_gram28_run0 : Option (Grid 12) := box21513_7_gram28_run0Rows.map Grid.ofRows
private theorem box21513_7_gram28_run0_eq : (box21513_7_gram26_right.bind (run row21513Orientation.signs 3 0x742042757540)) = box21513_7_gram28_run0 := by decide +kernel

private theorem box21513_7_gram28_run : box21513_7_gram26_right.bind (run row21513Orientation.signs 3 0x742042757540) = box21513_7_gram28_run0 :=
  box21513_7_gram28_run0_eq

def box21513_7_gram28 : Tree 12 := .close 3 0x742042757540
private theorem box21513_7_gram28_checked : box21513_7_gram28.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box21513_7_gram28_run (by decide +kernel)

def box21513_7_gram26 : Tree 12 := .split 0 0x0 4 7 (-44346197587930) box21513_7_gram27 box21513_7_gram28
private theorem box21513_7_gram26_checked : box21513_7_gram26.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box21513_7_gram26_run box21513_7_gram26_left_eq box21513_7_gram26_right_eq box21513_7_gram27_checked box21513_7_gram28_checked

def box21513_7_gram24 : Tree 12 := .split 2 0x54717140 0 7 (181831877609794) box21513_7_gram25 box21513_7_gram26
private theorem box21513_7_gram24_checked : box21513_7_gram24.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box21513_7_gram24_run box21513_7_gram24_left_eq box21513_7_gram24_right_eq box21513_7_gram25_checked box21513_7_gram26_checked

def box21513_7_gram22 : Tree 12 := .split 1 0x7120 4 7 (-67545793703079) box21513_7_gram23 box21513_7_gram24
private theorem box21513_7_gram22_checked : box21513_7_gram22.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box21513_7_gram22_run box21513_7_gram22_left_eq box21513_7_gram22_right_eq box21513_7_gram23_checked box21513_7_gram24_checked

def box21513_7_gram20 : Tree 12 := .split 7 0x7054541042102153502121303210 0 7 (156920384825612) box21513_7_gram21 box21513_7_gram22
private theorem box21513_7_gram20_checked : box21513_7_gram20.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_7_gram20_run box21513_7_gram20_left_eq box21513_7_gram20_right_eq box21513_7_gram21_checked box21513_7_gram22_checked

def box21513_7_gram0 : Tree 12 := .split 17 0x21532130321054324231213032102153423021303210215373829541853121303210 4 7 (-113944985933378) box21513_7_gram1 box21513_7_gram20
private theorem box21513_7_gram0_checked : box21513_7_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_7_start = true :=
  Tree.checkToFrom_split_eq box21513_7_gram0_run box21513_7_gram0_left_eq box21513_7_gram0_right_eq box21513_7_gram1_checked box21513_7_gram20_checked

def box21513_7 : CoherenceTree 12 := .box box21513_7_gram0

theorem box21513_7_checked : box21513_7.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21513_7_gram0)
    box21513_7_start_eq box21513_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
