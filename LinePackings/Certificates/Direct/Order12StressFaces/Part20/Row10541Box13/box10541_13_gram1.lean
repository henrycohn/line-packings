module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box13.Bounds

/-! # Gram checks for row 10541 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram0_left.bind (run row10541Orientation.signs 9 0x403143104031438040314380431040314380))).map Grid.toRows)
private def box10541_13_gram1_run0 : Option (Grid 12) := box10541_13_gram1_run0Rows.map Grid.ofRows
private theorem box10541_13_gram1_run0_eq : (box10541_13_gram0_left.bind (run row10541Orientation.signs 9 0x403143104031438040314380431040314380)) = box10541_13_gram1_run0 := by decide +kernel

private theorem box10541_13_gram1_run : box10541_13_gram0_left.bind (run row10541Orientation.signs 9 0x403143104031438040314380431040314380) = box10541_13_gram1_run0 :=
  box10541_13_gram1_run0_eq

private def box10541_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram1_run0 0 0 4 6 (-118321138968951) false).map Grid.toRows)
private def box10541_13_gram1_left : Option (Grid 12) := box10541_13_gram1_leftRows.map Grid.ofRows
private theorem box10541_13_gram1_left_eq : splitChild? row10541Orientation.signs box10541_13_gram1_run0 0 0 4 6 (-118321138968951) false = box10541_13_gram1_left := by decide +kernel

private def box10541_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram1_run0 0 0 4 6 (-118321138968951) true).map Grid.toRows)
private def box10541_13_gram1_right : Option (Grid 12) := box10541_13_gram1_rightRows.map Grid.ofRows
private theorem box10541_13_gram1_right_eq : splitChild? row10541Orientation.signs box10541_13_gram1_run0 0 0 4 6 (-118321138968951) true = box10541_13_gram1_right := by decide +kernel

private theorem box10541_13_gram2_run : box10541_13_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_13_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_13_gram1_left

private def box10541_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram1_left 0 0 3 4 (99131384662645) false).map Grid.toRows)
private def box10541_13_gram2_left : Option (Grid 12) := box10541_13_gram2_leftRows.map Grid.ofRows
private theorem box10541_13_gram2_left_eq : splitChild? row10541Orientation.signs box10541_13_gram1_left 0 0 3 4 (99131384662645) false = box10541_13_gram2_left := by decide +kernel

private def box10541_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram1_left 0 0 3 4 (99131384662645) true).map Grid.toRows)
private def box10541_13_gram2_right : Option (Grid 12) := box10541_13_gram2_rightRows.map Grid.ofRows
private theorem box10541_13_gram2_right_eq : splitChild? row10541Orientation.signs box10541_13_gram1_left 0 0 3 4 (99131384662645) true = box10541_13_gram2_right := by decide +kernel

private def box10541_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram2_left.bind (run row10541Orientation.signs 7 0x4380403143804031438090414031))).map Grid.toRows)
private def box10541_13_gram3_run0 : Option (Grid 12) := box10541_13_gram3_run0Rows.map Grid.ofRows
private theorem box10541_13_gram3_run0_eq : (box10541_13_gram2_left.bind (run row10541Orientation.signs 7 0x4380403143804031438090414031)) = box10541_13_gram3_run0 := by decide +kernel

private theorem box10541_13_gram3_run : box10541_13_gram2_left.bind (run row10541Orientation.signs 7 0x4380403143804031438090414031) = box10541_13_gram3_run0 :=
  box10541_13_gram3_run0_eq

private def box10541_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram3_run0 0 0 3 6 (73001715535639) false).map Grid.toRows)
private def box10541_13_gram3_left : Option (Grid 12) := box10541_13_gram3_leftRows.map Grid.ofRows
private theorem box10541_13_gram3_left_eq : splitChild? row10541Orientation.signs box10541_13_gram3_run0 0 0 3 6 (73001715535639) false = box10541_13_gram3_left := by decide +kernel

private def box10541_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram3_run0 0 0 3 6 (73001715535639) true).map Grid.toRows)
private def box10541_13_gram3_right : Option (Grid 12) := box10541_13_gram3_rightRows.map Grid.ofRows
private theorem box10541_13_gram3_right_eq : splitChild? row10541Orientation.signs box10541_13_gram3_run0 0 0 3 6 (73001715535639) true = box10541_13_gram3_right := by decide +kernel

private def box10541_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram3_left.bind (run row10541Orientation.signs 2 0x86736173))).map Grid.toRows)
private def box10541_13_gram4_run0 : Option (Grid 12) := box10541_13_gram4_run0Rows.map Grid.ofRows
private theorem box10541_13_gram4_run0_eq : (box10541_13_gram3_left.bind (run row10541Orientation.signs 2 0x86736173)) = box10541_13_gram4_run0 := by decide +kernel

private theorem box10541_13_gram4_run : box10541_13_gram3_left.bind (run row10541Orientation.signs 2 0x86736173) = box10541_13_gram4_run0 :=
  box10541_13_gram4_run0_eq

private def box10541_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram4_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box10541_13_gram4_left : Option (Grid 12) := box10541_13_gram4_leftRows.map Grid.ofRows
private theorem box10541_13_gram4_left_eq : splitChild? row10541Orientation.signs box10541_13_gram4_run0 0 0 4 6 (-163640562402262) false = box10541_13_gram4_left := by decide +kernel

private def box10541_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram4_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box10541_13_gram4_right : Option (Grid 12) := box10541_13_gram4_rightRows.map Grid.ofRows
private theorem box10541_13_gram4_right_eq : splitChild? row10541Orientation.signs box10541_13_gram4_run0 0 0 4 6 (-163640562402262) true = box10541_13_gram4_right := by decide +kernel

private def box10541_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram4_left.bind (run row10541Orientation.signs 3 0x98a4a964a694))).map Grid.toRows)
private def box10541_13_gram5_run0 : Option (Grid 12) := box10541_13_gram5_run0Rows.map Grid.ofRows
private theorem box10541_13_gram5_run0_eq : (box10541_13_gram4_left.bind (run row10541Orientation.signs 3 0x98a4a964a694)) = box10541_13_gram5_run0 := by decide +kernel

private theorem box10541_13_gram5_run : box10541_13_gram4_left.bind (run row10541Orientation.signs 3 0x98a4a964a694) = box10541_13_gram5_run0 :=
  box10541_13_gram5_run0_eq

private def box10541_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram5_run0 0 0 3 4 (75475711318732) false).map Grid.toRows)
private def box10541_13_gram5_left : Option (Grid 12) := box10541_13_gram5_leftRows.map Grid.ofRows
private theorem box10541_13_gram5_left_eq : splitChild? row10541Orientation.signs box10541_13_gram5_run0 0 0 3 4 (75475711318732) false = box10541_13_gram5_left := by decide +kernel

private def box10541_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram5_run0 0 0 3 4 (75475711318732) true).map Grid.toRows)
private def box10541_13_gram5_right : Option (Grid 12) := box10541_13_gram5_rightRows.map Grid.ofRows
private theorem box10541_13_gram5_right_eq : splitChild? row10541Orientation.signs box10541_13_gram5_run0 0 0 3 4 (75475711318732) true = box10541_13_gram5_right := by decide +kernel

private def box10541_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram5_left.bind (run row10541Orientation.signs 16 0x93a797a693a6a3969376a6949764a94343807430936440837063804360439341))).map Grid.toRows)
private def box10541_13_gram6_run0 : Option (Grid 12) := box10541_13_gram6_run0Rows.map Grid.ofRows
private theorem box10541_13_gram6_run0_eq : (box10541_13_gram5_left.bind (run row10541Orientation.signs 16 0x93a797a693a6a3969376a6949764a94343807430936440837063804360439341)) = box10541_13_gram6_run0 := by decide +kernel

private theorem box10541_13_gram6_run : box10541_13_gram5_left.bind (run row10541Orientation.signs 16 0x93a797a693a6a3969376a6949764a94343807430936440837063804360439341) = box10541_13_gram6_run0 :=
  box10541_13_gram6_run0_eq

def box10541_13_gram6 : Tree 12 := .close 16 0x93a797a693a6a3969376a6949764a94343807430936440837063804360439341
private theorem box10541_13_gram6_checked : box10541_13_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram6_run (by decide +kernel)

private def box10541_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram5_right.bind (run row10541Orientation.signs 3 0x743081434031))).map Grid.toRows)
private def box10541_13_gram7_run0 : Option (Grid 12) := box10541_13_gram7_run0Rows.map Grid.ofRows
private theorem box10541_13_gram7_run0_eq : (box10541_13_gram5_right.bind (run row10541Orientation.signs 3 0x743081434031)) = box10541_13_gram7_run0 := by decide +kernel

private theorem box10541_13_gram7_run : box10541_13_gram5_right.bind (run row10541Orientation.signs 3 0x743081434031) = box10541_13_gram7_run0 :=
  box10541_13_gram7_run0_eq

private def box10541_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram7_run0 0 0 3 6 (50342003818983) false).map Grid.toRows)
private def box10541_13_gram7_left : Option (Grid 12) := box10541_13_gram7_leftRows.map Grid.ofRows
private theorem box10541_13_gram7_left_eq : splitChild? row10541Orientation.signs box10541_13_gram7_run0 0 0 3 6 (50342003818983) false = box10541_13_gram7_left := by decide +kernel

private def box10541_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram7_run0 0 0 3 6 (50342003818983) true).map Grid.toRows)
private def box10541_13_gram7_right : Option (Grid 12) := box10541_13_gram7_rightRows.map Grid.ofRows
private theorem box10541_13_gram7_right_eq : splitChild? row10541Orientation.signs box10541_13_gram7_run0 0 0 3 6 (50342003818983) true = box10541_13_gram7_right := by decide +kernel

private def box10541_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram7_left.bind (run row10541Orientation.signs 18 0x926392439362923142313240213093769384426342769764726332607430706360436032))).map Grid.toRows)
private def box10541_13_gram8_run0 : Option (Grid 12) := box10541_13_gram8_run0Rows.map Grid.ofRows
private theorem box10541_13_gram8_run0_eq : (box10541_13_gram7_left.bind (run row10541Orientation.signs 18 0x926392439362923142313240213093769384426342769764726332607430706360436032)) = box10541_13_gram8_run0 := by decide +kernel

private theorem box10541_13_gram8_run : box10541_13_gram7_left.bind (run row10541Orientation.signs 18 0x926392439362923142313240213093769384426342769764726332607430706360436032) = box10541_13_gram8_run0 :=
  box10541_13_gram8_run0_eq

def box10541_13_gram8 : Tree 12 := .close 18 0x926392439362923142313240213093769384426342769764726332607430706360436032
private theorem box10541_13_gram8_checked : box10541_13_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram8_run (by decide +kernel)

private theorem box10541_13_gram9_run : box10541_13_gram7_right.bind (run row10541Orientation.signs 0 0x0) = box10541_13_gram7_right :=
  run_from_zero row10541Orientation.signs 0 box10541_13_gram7_right

private def box10541_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram7_right 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box10541_13_gram9_left : Option (Grid 12) := box10541_13_gram9_leftRows.map Grid.ofRows
private theorem box10541_13_gram9_left_eq : splitChild? row10541Orientation.signs box10541_13_gram7_right 0 0 4 6 (-186300274118918) false = box10541_13_gram9_left := by decide +kernel

private def box10541_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram7_right 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box10541_13_gram9_right : Option (Grid 12) := box10541_13_gram9_rightRows.map Grid.ofRows
private theorem box10541_13_gram9_right_eq : splitChild? row10541Orientation.signs box10541_13_gram7_right 0 0 4 6 (-186300274118918) true = box10541_13_gram9_right := by decide +kernel

private def box10541_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram9_left.bind (run row10541Orientation.signs 19 0x816386438143439661a4869463949384a69398319376a1949384a9649764749698a4a694a964))).map Grid.toRows)
private def box10541_13_gram10_run0 : Option (Grid 12) := box10541_13_gram10_run0Rows.map Grid.ofRows
private theorem box10541_13_gram10_run0_eq : (box10541_13_gram9_left.bind (run row10541Orientation.signs 19 0x816386438143439661a4869463949384a69398319376a1949384a9649764749698a4a694a964)) = box10541_13_gram10_run0 := by decide +kernel

private theorem box10541_13_gram10_run : box10541_13_gram9_left.bind (run row10541Orientation.signs 19 0x816386438143439661a4869463949384a69398319376a1949384a9649764749698a4a694a964) = box10541_13_gram10_run0 :=
  box10541_13_gram10_run0_eq

def box10541_13_gram10 : Tree 12 := .close 19 0x816386438143439661a4869463949384a69398319376a1949384a9649764749698a4a694a964
private theorem box10541_13_gram10_checked : box10541_13_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram10_run (by decide +kernel)

private def box10541_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram9_right.bind (run row10541Orientation.signs 24 0x904393629062604192314031326021304396937693849764618374636032863132606140743098a48694a96470636043))).map Grid.toRows)
private def box10541_13_gram11_run0 : Option (Grid 12) := box10541_13_gram11_run0Rows.map Grid.ofRows
private theorem box10541_13_gram11_run0_eq : (box10541_13_gram9_right.bind (run row10541Orientation.signs 24 0x904393629062604192314031326021304396937693849764618374636032863132606140743098a48694a96470636043)) = box10541_13_gram11_run0 := by decide +kernel

private theorem box10541_13_gram11_run : box10541_13_gram9_right.bind (run row10541Orientation.signs 24 0x904393629062604192314031326021304396937693849764618374636032863132606140743098a48694a96470636043) = box10541_13_gram11_run0 :=
  box10541_13_gram11_run0_eq

def box10541_13_gram11 : Tree 12 := .close 24 0x904393629062604192314031326021304396937693849764618374636032863132606140743098a48694a96470636043
private theorem box10541_13_gram11_checked : box10541_13_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram11_run (by decide +kernel)

def box10541_13_gram9 : Tree 12 := .split 0 0x0 4 6 (-186300274118918) box10541_13_gram10 box10541_13_gram11
private theorem box10541_13_gram9_checked : box10541_13_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram9_run box10541_13_gram9_left_eq box10541_13_gram9_right_eq box10541_13_gram10_checked box10541_13_gram11_checked

def box10541_13_gram7 : Tree 12 := .split 3 0x743081434031 3 6 (50342003818983) box10541_13_gram8 box10541_13_gram9
private theorem box10541_13_gram7_checked : box10541_13_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram7_run box10541_13_gram7_left_eq box10541_13_gram7_right_eq box10541_13_gram8_checked box10541_13_gram9_checked

def box10541_13_gram5 : Tree 12 := .split 3 0x98a4a964a694 3 4 (75475711318732) box10541_13_gram6 box10541_13_gram7
private theorem box10541_13_gram5_checked : box10541_13_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram5_run box10541_13_gram5_left_eq box10541_13_gram5_right_eq box10541_13_gram6_checked box10541_13_gram7_checked

private def box10541_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram4_right.bind (run row10541Orientation.signs 5 0x72636032869470636043))).map Grid.toRows)
private def box10541_13_gram12_run0 : Option (Grid 12) := box10541_13_gram12_run0Rows.map Grid.ofRows
private theorem box10541_13_gram12_run0_eq : (box10541_13_gram4_right.bind (run row10541Orientation.signs 5 0x72636032869470636043)) = box10541_13_gram12_run0 := by decide +kernel

private theorem box10541_13_gram12_run : box10541_13_gram4_right.bind (run row10541Orientation.signs 5 0x72636032869470636043) = box10541_13_gram12_run0 :=
  box10541_13_gram12_run0_eq

private def box10541_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram12_run0 0 0 3 4 (75475711318732) false).map Grid.toRows)
private def box10541_13_gram12_left : Option (Grid 12) := box10541_13_gram12_leftRows.map Grid.ofRows
private theorem box10541_13_gram12_left_eq : splitChild? row10541Orientation.signs box10541_13_gram12_run0 0 0 3 4 (75475711318732) false = box10541_13_gram12_left := by decide +kernel

private def box10541_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram12_run0 0 0 3 4 (75475711318732) true).map Grid.toRows)
private def box10541_13_gram12_right : Option (Grid 12) := box10541_13_gram12_rightRows.map Grid.ofRows
private theorem box10541_13_gram12_right_eq : splitChild? row10541Orientation.signs box10541_13_gram12_run0 0 0 3 4 (75475711318732) true = box10541_13_gram12_right := by decide +kernel

private def box10541_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram12_left.bind (run row10541Orientation.signs 19 0x9073976370636043936290626032927197613240614042769764936440836043934140317430))).map Grid.toRows)
private def box10541_13_gram13_run0 : Option (Grid 12) := box10541_13_gram13_run0Rows.map Grid.ofRows
private theorem box10541_13_gram13_run0_eq : (box10541_13_gram12_left.bind (run row10541Orientation.signs 19 0x9073976370636043936290626032927197613240614042769764936440836043934140317430)) = box10541_13_gram13_run0 := by decide +kernel

private theorem box10541_13_gram13_run : box10541_13_gram12_left.bind (run row10541Orientation.signs 19 0x9073976370636043936290626032927197613240614042769764936440836043934140317430) = box10541_13_gram13_run0 :=
  box10541_13_gram13_run0_eq

def box10541_13_gram13 : Tree 12 := .close 19 0x9073976370636043936290626032927197613240614042769764936440836043934140317430
private theorem box10541_13_gram13_checked : box10541_13_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram13_run (by decide +kernel)

private def box10541_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram12_right.bind (run row10541Orientation.signs 13 0x4396937693849871976161849764863161408143604340317430))).map Grid.toRows)
private def box10541_13_gram14_run0 : Option (Grid 12) := box10541_13_gram14_run0Rows.map Grid.ofRows
private theorem box10541_13_gram14_run0_eq : (box10541_13_gram12_right.bind (run row10541Orientation.signs 13 0x4396937693849871976161849764863161408143604340317430)) = box10541_13_gram14_run0 := by decide +kernel

private theorem box10541_13_gram14_run : box10541_13_gram12_right.bind (run row10541Orientation.signs 13 0x4396937693849871976161849764863161408143604340317430) = box10541_13_gram14_run0 :=
  box10541_13_gram14_run0_eq

def box10541_13_gram14 : Tree 12 := .close 13 0x4396937693849871976161849764863161408143604340317430
private theorem box10541_13_gram14_checked : box10541_13_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram14_run (by decide +kernel)

def box10541_13_gram12 : Tree 12 := .split 5 0x72636032869470636043 3 4 (75475711318732) box10541_13_gram13 box10541_13_gram14
private theorem box10541_13_gram12_checked : box10541_13_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram12_run box10541_13_gram12_left_eq box10541_13_gram12_right_eq box10541_13_gram13_checked box10541_13_gram14_checked

def box10541_13_gram4 : Tree 12 := .split 2 0x86736173 4 6 (-163640562402262) box10541_13_gram5 box10541_13_gram12
private theorem box10541_13_gram4_checked : box10541_13_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram4_run box10541_13_gram4_left_eq box10541_13_gram4_right_eq box10541_13_gram5_checked box10541_13_gram12_checked

private theorem box10541_13_gram15_run : box10541_13_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_13_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_13_gram3_right

private def box10541_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram3_right 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box10541_13_gram15_left : Option (Grid 12) := box10541_13_gram15_leftRows.map Grid.ofRows
private theorem box10541_13_gram15_left_eq : splitChild? row10541Orientation.signs box10541_13_gram3_right 0 0 4 6 (-163640562402262) false = box10541_13_gram15_left := by decide +kernel

private def box10541_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram3_right 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box10541_13_gram15_right : Option (Grid 12) := box10541_13_gram15_rightRows.map Grid.ofRows
private theorem box10541_13_gram15_right_eq : splitChild? row10541Orientation.signs box10541_13_gram3_right 0 0 4 6 (-163640562402262) true = box10541_13_gram15_right := by decide +kernel

private def box10541_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694))).map Grid.toRows)
private def box10541_13_gram16_run0 : Option (Grid 12) := box10541_13_gram16_run0Rows.map Grid.ofRows
private theorem box10541_13_gram16_run0_eq : (box10541_13_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694)) = box10541_13_gram16_run0 := by decide +kernel

private theorem box10541_13_gram16_run : box10541_13_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694) = box10541_13_gram16_run0 :=
  box10541_13_gram16_run0_eq

private def box10541_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram16_run0 0 0 3 4 (75475711318732) false).map Grid.toRows)
private def box10541_13_gram16_left : Option (Grid 12) := box10541_13_gram16_leftRows.map Grid.ofRows
private theorem box10541_13_gram16_left_eq : splitChild? row10541Orientation.signs box10541_13_gram16_run0 0 0 3 4 (75475711318732) false = box10541_13_gram16_left := by decide +kernel

private def box10541_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram16_run0 0 0 3 4 (75475711318732) true).map Grid.toRows)
private def box10541_13_gram16_right : Option (Grid 12) := box10541_13_gram16_rightRows.map Grid.ofRows
private theorem box10541_13_gram16_right_eq : splitChild? row10541Orientation.signs box10541_13_gram16_run0 0 0 3 4 (75475711318732) true = box10541_13_gram16_right := by decide +kernel

private def box10541_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram16_left.bind (run row10541Orientation.signs 3 0x408381439341))).map Grid.toRows)
private def box10541_13_gram17_run0 : Option (Grid 12) := box10541_13_gram17_run0Rows.map Grid.ofRows
private theorem box10541_13_gram17_run0_eq : (box10541_13_gram16_left.bind (run row10541Orientation.signs 3 0x408381439341)) = box10541_13_gram17_run0 := by decide +kernel

private theorem box10541_13_gram17_run : box10541_13_gram16_left.bind (run row10541Orientation.signs 3 0x408381439341) = box10541_13_gram17_run0 :=
  box10541_13_gram17_run0_eq

private def box10541_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram17_run0 0 0 3 6 (95661427252294) false).map Grid.toRows)
private def box10541_13_gram17_left : Option (Grid 12) := box10541_13_gram17_leftRows.map Grid.ofRows
private theorem box10541_13_gram17_left_eq : splitChild? row10541Orientation.signs box10541_13_gram17_run0 0 0 3 6 (95661427252294) false = box10541_13_gram17_left := by decide +kernel

private def box10541_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram17_run0 0 0 3 6 (95661427252294) true).map Grid.toRows)
private def box10541_13_gram17_right : Option (Grid 12) := box10541_13_gram17_rightRows.map Grid.ofRows
private theorem box10541_13_gram17_right_eq : splitChild? row10541Orientation.signs box10541_13_gram17_run0 0 0 3 6 (95661427252294) true = box10541_13_gram17_right := by decide +kernel

private def box10541_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram17_left.bind (run row10541Orientation.signs 3 0x438074308031))).map Grid.toRows)
private def box10541_13_gram18_run0 : Option (Grid 12) := box10541_13_gram18_run0Rows.map Grid.ofRows
private theorem box10541_13_gram18_run0_eq : (box10541_13_gram17_left.bind (run row10541Orientation.signs 3 0x438074308031)) = box10541_13_gram18_run0 := by decide +kernel

private theorem box10541_13_gram18_run : box10541_13_gram17_left.bind (run row10541Orientation.signs 3 0x438074308031) = box10541_13_gram18_run0 :=
  box10541_13_gram18_run0_eq

private def box10541_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram18_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box10541_13_gram18_left : Option (Grid 12) := box10541_13_gram18_leftRows.map Grid.ofRows
private theorem box10541_13_gram18_left_eq : splitChild? row10541Orientation.signs box10541_13_gram18_run0 0 0 4 6 (-186300274118918) false = box10541_13_gram18_left := by decide +kernel

private def box10541_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram18_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box10541_13_gram18_right : Option (Grid 12) := box10541_13_gram18_rightRows.map Grid.ofRows
private theorem box10541_13_gram18_right_eq : splitChild? row10541Orientation.signs box10541_13_gram18_run0 0 0 4 6 (-186300274118918) true = box10541_13_gram18_right := by decide +kernel

private def box10541_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram18_left.bind (run row10541Orientation.signs 7 0xa963a943a64393a4a394a9649364))).map Grid.toRows)
private def box10541_13_gram19_run0 : Option (Grid 12) := box10541_13_gram19_run0Rows.map Grid.ofRows
private theorem box10541_13_gram19_run0_eq : (box10541_13_gram18_left.bind (run row10541Orientation.signs 7 0xa963a943a64393a4a394a9649364)) = box10541_13_gram19_run0 := by decide +kernel

private theorem box10541_13_gram19_run : box10541_13_gram18_left.bind (run row10541Orientation.signs 7 0xa963a943a64393a4a394a9649364) = box10541_13_gram19_run0 :=
  box10541_13_gram19_run0_eq

def box10541_13_gram19 : Tree 12 := .close 7 0xa963a943a64393a4a394a9649364
private theorem box10541_13_gram19_checked : box10541_13_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram19_run (by decide +kernel)

private def box10541_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram18_right.bind (run row10541Orientation.signs 4 0x4396937697649364))).map Grid.toRows)
private def box10541_13_gram20_run0 : Option (Grid 12) := box10541_13_gram20_run0Rows.map Grid.ofRows
private theorem box10541_13_gram20_run0_eq : (box10541_13_gram18_right.bind (run row10541Orientation.signs 4 0x4396937697649364)) = box10541_13_gram20_run0 := by decide +kernel

private theorem box10541_13_gram20_run : box10541_13_gram18_right.bind (run row10541Orientation.signs 4 0x4396937697649364) = box10541_13_gram20_run0 :=
  box10541_13_gram20_run0_eq

def box10541_13_gram20 : Tree 12 := .close 4 0x4396937697649364
private theorem box10541_13_gram20_checked : box10541_13_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram20_run (by decide +kernel)

def box10541_13_gram18 : Tree 12 := .split 3 0x438074308031 4 6 (-186300274118918) box10541_13_gram19 box10541_13_gram20
private theorem box10541_13_gram18_checked : box10541_13_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram18_run box10541_13_gram18_left_eq box10541_13_gram18_right_eq box10541_13_gram19_checked box10541_13_gram20_checked

private def box10541_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram17_right.bind (run row10541Orientation.signs 4 0x7430438072638031))).map Grid.toRows)
private def box10541_13_gram21_run0 : Option (Grid 12) := box10541_13_gram21_run0Rows.map Grid.ofRows
private theorem box10541_13_gram21_run0_eq : (box10541_13_gram17_right.bind (run row10541Orientation.signs 4 0x7430438072638031)) = box10541_13_gram21_run0 := by decide +kernel

private theorem box10541_13_gram21_run : box10541_13_gram17_right.bind (run row10541Orientation.signs 4 0x7430438072638031) = box10541_13_gram21_run0 :=
  box10541_13_gram21_run0_eq

private def box10541_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram21_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box10541_13_gram21_left : Option (Grid 12) := box10541_13_gram21_leftRows.map Grid.ofRows
private theorem box10541_13_gram21_left_eq : splitChild? row10541Orientation.signs box10541_13_gram21_run0 0 0 4 6 (-186300274118918) false = box10541_13_gram21_left := by decide +kernel

private def box10541_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram21_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box10541_13_gram21_right : Option (Grid 12) := box10541_13_gram21_rightRows.map Grid.ofRows
private theorem box10541_13_gram21_right_eq : splitChild? row10541Orientation.signs box10541_13_gram21_run0 0 0 4 6 (-186300274118918) true = box10541_13_gram21_right := by decide +kernel

private def box10541_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram21_left.bind (run row10541Orientation.signs 21 0x9062603292719761213032967263924393626132324042969084927198a4a96497647496a69442636143))).map Grid.toRows)
private def box10541_13_gram22_run0 : Option (Grid 12) := box10541_13_gram22_run0Rows.map Grid.ofRows
private theorem box10541_13_gram22_run0_eq : (box10541_13_gram21_left.bind (run row10541Orientation.signs 21 0x9062603292719761213032967263924393626132324042969084927198a4a96497647496a69442636143)) = box10541_13_gram22_run0 := by decide +kernel

private theorem box10541_13_gram22_run : box10541_13_gram21_left.bind (run row10541Orientation.signs 21 0x9062603292719761213032967263924393626132324042969084927198a4a96497647496a69442636143) = box10541_13_gram22_run0 :=
  box10541_13_gram22_run0_eq

def box10541_13_gram22 : Tree 12 := .close 21 0x9062603292719761213032967263924393626132324042969084927198a4a96497647496a69442636143
private theorem box10541_13_gram22_checked : box10541_13_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram22_run (by decide +kernel)

private def box10541_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram21_right.bind (run row10541Orientation.signs 5 0x63949364937697647463))).map Grid.toRows)
private def box10541_13_gram23_run0 : Option (Grid 12) := box10541_13_gram23_run0Rows.map Grid.ofRows
private theorem box10541_13_gram23_run0_eq : (box10541_13_gram21_right.bind (run row10541Orientation.signs 5 0x63949364937697647463)) = box10541_13_gram23_run0 := by decide +kernel

private theorem box10541_13_gram23_run : box10541_13_gram21_right.bind (run row10541Orientation.signs 5 0x63949364937697647463) = box10541_13_gram23_run0 :=
  box10541_13_gram23_run0_eq

def box10541_13_gram23 : Tree 12 := .close 5 0x63949364937697647463
private theorem box10541_13_gram23_checked : box10541_13_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram23_run (by decide +kernel)

def box10541_13_gram21 : Tree 12 := .split 4 0x7430438072638031 4 6 (-186300274118918) box10541_13_gram22 box10541_13_gram23
private theorem box10541_13_gram21_checked : box10541_13_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram21_run box10541_13_gram21_left_eq box10541_13_gram21_right_eq box10541_13_gram22_checked box10541_13_gram23_checked

def box10541_13_gram17 : Tree 12 := .split 3 0x408381439341 3 6 (95661427252294) box10541_13_gram18 box10541_13_gram21
private theorem box10541_13_gram17_checked : box10541_13_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram17_run box10541_13_gram17_left_eq box10541_13_gram17_right_eq box10541_13_gram18_checked box10541_13_gram21_checked

private def box10541_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram16_right.bind (run row10541Orientation.signs 4 0x74308143a0434031))).map Grid.toRows)
private def box10541_13_gram24_run0 : Option (Grid 12) := box10541_13_gram24_run0Rows.map Grid.ofRows
private theorem box10541_13_gram24_run0_eq : (box10541_13_gram16_right.bind (run row10541Orientation.signs 4 0x74308143a0434031)) = box10541_13_gram24_run0 := by decide +kernel

private theorem box10541_13_gram24_run : box10541_13_gram16_right.bind (run row10541Orientation.signs 4 0x74308143a0434031) = box10541_13_gram24_run0 :=
  box10541_13_gram24_run0_eq

private def box10541_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram24_run0 0 0 3 6 (95661427252294) false).map Grid.toRows)
private def box10541_13_gram24_left : Option (Grid 12) := box10541_13_gram24_leftRows.map Grid.ofRows
private theorem box10541_13_gram24_left_eq : splitChild? row10541Orientation.signs box10541_13_gram24_run0 0 0 3 6 (95661427252294) false = box10541_13_gram24_left := by decide +kernel

private def box10541_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram24_run0 0 0 3 6 (95661427252294) true).map Grid.toRows)
private def box10541_13_gram24_right : Option (Grid 12) := box10541_13_gram24_rightRows.map Grid.ofRows
private theorem box10541_13_gram24_right_eq : splitChild? row10541Orientation.signs box10541_13_gram24_run0 0 0 3 6 (95661427252294) true = box10541_13_gram24_right := by decide +kernel

private def box10541_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram24_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_13_gram25_run0 : Option (Grid 12) := box10541_13_gram25_run0Rows.map Grid.ofRows
private theorem box10541_13_gram25_run0_eq : (box10541_13_gram24_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_13_gram25_run0 := by decide +kernel

private theorem box10541_13_gram25_run : box10541_13_gram24_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_13_gram25_run0 :=
  box10541_13_gram25_run0_eq

private def box10541_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram25_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box10541_13_gram25_left : Option (Grid 12) := box10541_13_gram25_leftRows.map Grid.ofRows
private theorem box10541_13_gram25_left_eq : splitChild? row10541Orientation.signs box10541_13_gram25_run0 0 0 4 6 (-186300274118918) false = box10541_13_gram25_left := by decide +kernel

private def box10541_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram25_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box10541_13_gram25_right : Option (Grid 12) := box10541_13_gram25_rightRows.map Grid.ofRows
private theorem box10541_13_gram25_right_eq : splitChild? row10541Orientation.signs box10541_13_gram25_run0 0 0 4 6 (-186300274118918) true = box10541_13_gram25_right := by decide +kernel

private def box10541_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram25_left.bind (run row10541Orientation.signs 17 0x62939263936292713240213072634263324042969384927198a4a96497647496a694))).map Grid.toRows)
private def box10541_13_gram26_run0 : Option (Grid 12) := box10541_13_gram26_run0Rows.map Grid.ofRows
private theorem box10541_13_gram26_run0_eq : (box10541_13_gram25_left.bind (run row10541Orientation.signs 17 0x62939263936292713240213072634263324042969384927198a4a96497647496a694)) = box10541_13_gram26_run0 := by decide +kernel

private theorem box10541_13_gram26_run : box10541_13_gram25_left.bind (run row10541Orientation.signs 17 0x62939263936292713240213072634263324042969384927198a4a96497647496a694) = box10541_13_gram26_run0 :=
  box10541_13_gram26_run0_eq

def box10541_13_gram26 : Tree 12 := .close 17 0x62939263936292713240213072634263324042969384927198a4a96497647496a694
private theorem box10541_13_gram26_checked : box10541_13_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram26_run (by decide +kernel)

private def box10541_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram25_right.bind (run row10541Orientation.signs 25 0x9384936464939362983192313240213042969376938492719761326061306183604360a88694a04198a4a194a96497646143))).map Grid.toRows)
private def box10541_13_gram27_run0 : Option (Grid 12) := box10541_13_gram27_run0Rows.map Grid.ofRows
private theorem box10541_13_gram27_run0_eq : (box10541_13_gram25_right.bind (run row10541Orientation.signs 25 0x9384936464939362983192313240213042969376938492719761326061306183604360a88694a04198a4a194a96497646143)) = box10541_13_gram27_run0 := by decide +kernel

private theorem box10541_13_gram27_run : box10541_13_gram25_right.bind (run row10541Orientation.signs 25 0x9384936464939362983192313240213042969376938492719761326061306183604360a88694a04198a4a194a96497646143) = box10541_13_gram27_run0 :=
  box10541_13_gram27_run0_eq

def box10541_13_gram27 : Tree 12 := .close 25 0x9384936464939362983192313240213042969376938492719761326061306183604360a88694a04198a4a194a96497646143
private theorem box10541_13_gram27_checked : box10541_13_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram27_run (by decide +kernel)

def box10541_13_gram25 : Tree 12 := .split 2 0x86737263 4 6 (-186300274118918) box10541_13_gram26 box10541_13_gram27
private theorem box10541_13_gram25_checked : box10541_13_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram25_run box10541_13_gram25_left_eq box10541_13_gram25_right_eq box10541_13_gram26_checked box10541_13_gram27_checked

private def box10541_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram24_right.bind (run row10541Orientation.signs 4 0x4276743072637063))).map Grid.toRows)
private def box10541_13_gram28_run0 : Option (Grid 12) := box10541_13_gram28_run0Rows.map Grid.ofRows
private theorem box10541_13_gram28_run0_eq : (box10541_13_gram24_right.bind (run row10541Orientation.signs 4 0x4276743072637063)) = box10541_13_gram28_run0 := by decide +kernel

private theorem box10541_13_gram28_run : box10541_13_gram24_right.bind (run row10541Orientation.signs 4 0x4276743072637063) = box10541_13_gram28_run0 :=
  box10541_13_gram28_run0_eq

private def box10541_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram28_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box10541_13_gram28_left : Option (Grid 12) := box10541_13_gram28_leftRows.map Grid.ofRows
private theorem box10541_13_gram28_left_eq : splitChild? row10541Orientation.signs box10541_13_gram28_run0 0 0 4 6 (-186300274118918) false = box10541_13_gram28_left := by decide +kernel

private def box10541_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram28_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box10541_13_gram28_right : Option (Grid 12) := box10541_13_gram28_rightRows.map Grid.ofRows
private theorem box10541_13_gram28_right_eq : splitChild? row10541Orientation.signs box10541_13_gram28_run0 0 0 4 6 (-186300274118918) true = box10541_13_gram28_right := by decide +kernel

private def box10541_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram28_left.bind (run row10541Orientation.signs 20 0x908490626032927198a03240213072634263906260323240429692719764a0417496a194a964a643))).map Grid.toRows)
private def box10541_13_gram29_run0 : Option (Grid 12) := box10541_13_gram29_run0Rows.map Grid.ofRows
private theorem box10541_13_gram29_run0_eq : (box10541_13_gram28_left.bind (run row10541Orientation.signs 20 0x908490626032927198a03240213072634263906260323240429692719764a0417496a194a964a643)) = box10541_13_gram29_run0 := by decide +kernel

private theorem box10541_13_gram29_run : box10541_13_gram28_left.bind (run row10541Orientation.signs 20 0x908490626032927198a03240213072634263906260323240429692719764a0417496a194a964a643) = box10541_13_gram29_run0 :=
  box10541_13_gram29_run0_eq

def box10541_13_gram29 : Tree 12 := .close 20 0x908490626032927198a03240213072634263906260323240429692719764a0417496a194a964a643
private theorem box10541_13_gram29_checked : box10541_13_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram29_run (by decide +kernel)

private def box10541_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram28_right.bind (run row10541Orientation.signs 19 0x319093109362906292719761613021307263604360323240429693849084927198a4a9649764))).map Grid.toRows)
private def box10541_13_gram30_run0 : Option (Grid 12) := box10541_13_gram30_run0Rows.map Grid.ofRows
private theorem box10541_13_gram30_run0_eq : (box10541_13_gram28_right.bind (run row10541Orientation.signs 19 0x319093109362906292719761613021307263604360323240429693849084927198a4a9649764)) = box10541_13_gram30_run0 := by decide +kernel

private theorem box10541_13_gram30_run : box10541_13_gram28_right.bind (run row10541Orientation.signs 19 0x319093109362906292719761613021307263604360323240429693849084927198a4a9649764) = box10541_13_gram30_run0 :=
  box10541_13_gram30_run0_eq

def box10541_13_gram30 : Tree 12 := .close 19 0x319093109362906292719761613021307263604360323240429693849084927198a4a9649764
private theorem box10541_13_gram30_checked : box10541_13_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram30_run (by decide +kernel)

def box10541_13_gram28 : Tree 12 := .split 4 0x4276743072637063 4 6 (-186300274118918) box10541_13_gram29 box10541_13_gram30
private theorem box10541_13_gram28_checked : box10541_13_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram28_run box10541_13_gram28_left_eq box10541_13_gram28_right_eq box10541_13_gram29_checked box10541_13_gram30_checked

def box10541_13_gram24 : Tree 12 := .split 4 0x74308143a0434031 3 6 (95661427252294) box10541_13_gram25 box10541_13_gram28
private theorem box10541_13_gram24_checked : box10541_13_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram24_run box10541_13_gram24_left_eq box10541_13_gram24_right_eq box10541_13_gram25_checked box10541_13_gram28_checked

def box10541_13_gram16 : Tree 12 := .split 2 0x7496a694 3 4 (75475711318732) box10541_13_gram17 box10541_13_gram24
private theorem box10541_13_gram16_checked : box10541_13_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram16_run box10541_13_gram16_left_eq box10541_13_gram16_right_eq box10541_13_gram17_checked box10541_13_gram24_checked

private theorem box10541_13_gram31_run : box10541_13_gram15_right.bind (run row10541Orientation.signs 0 0x0) = box10541_13_gram15_right :=
  run_from_zero row10541Orientation.signs 0 box10541_13_gram15_right

private def box10541_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram15_right 0 0 3 4 (75475711318732) false).map Grid.toRows)
private def box10541_13_gram31_left : Option (Grid 12) := box10541_13_gram31_leftRows.map Grid.ofRows
private theorem box10541_13_gram31_left_eq : splitChild? row10541Orientation.signs box10541_13_gram15_right 0 0 3 4 (75475711318732) false = box10541_13_gram31_left := by decide +kernel

private def box10541_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram15_right 0 0 3 4 (75475711318732) true).map Grid.toRows)
private def box10541_13_gram31_right : Option (Grid 12) := box10541_13_gram31_rightRows.map Grid.ofRows
private theorem box10541_13_gram31_right_eq : splitChild? row10541Orientation.signs box10541_13_gram15_right 0 0 3 4 (75475711318732) true = box10541_13_gram31_right := by decide +kernel

private def box10541_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram31_left.bind (run row10541Orientation.signs 31 0x9263936292319340324021304210429693766394936290629271976132606140613021309764726360439041438032607430408370638043604393414031))).map Grid.toRows)
private def box10541_13_gram32_run0 : Option (Grid 12) := box10541_13_gram32_run0Rows.map Grid.ofRows
private theorem box10541_13_gram32_run0_eq : (box10541_13_gram31_left.bind (run row10541Orientation.signs 31 0x9263936292319340324021304210429693766394936290629271976132606140613021309764726360439041438032607430408370638043604393414031)) = box10541_13_gram32_run0 := by decide +kernel

private theorem box10541_13_gram32_run : box10541_13_gram31_left.bind (run row10541Orientation.signs 31 0x9263936292319340324021304210429693766394936290629271976132606140613021309764726360439041438032607430408370638043604393414031) = box10541_13_gram32_run0 :=
  box10541_13_gram32_run0_eq

def box10541_13_gram32 : Tree 12 := .close 31 0x9263936292319340324021304210429693766394936290629271976132606140613021309764726360439041438032607430408370638043604393414031
private theorem box10541_13_gram32_checked : box10541_13_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram32_run (by decide +kernel)

private def box10541_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram31_right.bind (run row10541Orientation.signs 3 0x814340317430))).map Grid.toRows)
private def box10541_13_gram33_run0 : Option (Grid 12) := box10541_13_gram33_run0Rows.map Grid.ofRows
private theorem box10541_13_gram33_run0_eq : (box10541_13_gram31_right.bind (run row10541Orientation.signs 3 0x814340317430)) = box10541_13_gram33_run0 := by decide +kernel

private theorem box10541_13_gram33_run : box10541_13_gram31_right.bind (run row10541Orientation.signs 3 0x814340317430) = box10541_13_gram33_run0 :=
  box10541_13_gram33_run0_eq

private def box10541_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram33_run0 0 0 3 6 (95661427252294) false).map Grid.toRows)
private def box10541_13_gram33_left : Option (Grid 12) := box10541_13_gram33_leftRows.map Grid.ofRows
private theorem box10541_13_gram33_left_eq : splitChild? row10541Orientation.signs box10541_13_gram33_run0 0 0 3 6 (95661427252294) false = box10541_13_gram33_left := by decide +kernel

private def box10541_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram33_run0 0 0 3 6 (95661427252294) true).map Grid.toRows)
private def box10541_13_gram33_right : Option (Grid 12) := box10541_13_gram33_rightRows.map Grid.ofRows
private theorem box10541_13_gram33_right_eq : splitChild? row10541Orientation.signs box10541_13_gram33_run0 0 0 3 6 (95661427252294) true = box10541_13_gram33_right := by decide +kernel

private def box10541_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram33_left.bind (run row10541Orientation.signs 13 0x6493936292712130938472639871976132606130976474636043))).map Grid.toRows)
private def box10541_13_gram34_run0 : Option (Grid 12) := box10541_13_gram34_run0Rows.map Grid.ofRows
private theorem box10541_13_gram34_run0_eq : (box10541_13_gram33_left.bind (run row10541Orientation.signs 13 0x6493936292712130938472639871976132606130976474636043)) = box10541_13_gram34_run0 := by decide +kernel

private theorem box10541_13_gram34_run : box10541_13_gram33_left.bind (run row10541Orientation.signs 13 0x6493936292712130938472639871976132606130976474636043) = box10541_13_gram34_run0 :=
  box10541_13_gram34_run0_eq

def box10541_13_gram34 : Tree 12 := .close 13 0x6493936292712130938472639871976132606130976474636043
private theorem box10541_13_gram34_checked : box10541_13_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram34_run (by decide +kernel)

private def box10541_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram33_right.bind (run row10541Orientation.signs 24 0x908490629831923193403240213042969376938490849062987192719761324061304296604392719764607374637263))).map Grid.toRows)
private def box10541_13_gram35_run0 : Option (Grid 12) := box10541_13_gram35_run0Rows.map Grid.ofRows
private theorem box10541_13_gram35_run0_eq : (box10541_13_gram33_right.bind (run row10541Orientation.signs 24 0x908490629831923193403240213042969376938490849062987192719761324061304296604392719764607374637263)) = box10541_13_gram35_run0 := by decide +kernel

private theorem box10541_13_gram35_run : box10541_13_gram33_right.bind (run row10541Orientation.signs 24 0x908490629831923193403240213042969376938490849062987192719761324061304296604392719764607374637263) = box10541_13_gram35_run0 :=
  box10541_13_gram35_run0_eq

def box10541_13_gram35 : Tree 12 := .close 24 0x908490629831923193403240213042969376938490849062987192719761324061304296604392719764607374637263
private theorem box10541_13_gram35_checked : box10541_13_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram35_run (by decide +kernel)

def box10541_13_gram33 : Tree 12 := .split 3 0x814340317430 3 6 (95661427252294) box10541_13_gram34 box10541_13_gram35
private theorem box10541_13_gram33_checked : box10541_13_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram33_run box10541_13_gram33_left_eq box10541_13_gram33_right_eq box10541_13_gram34_checked box10541_13_gram35_checked

def box10541_13_gram31 : Tree 12 := .split 0 0x0 3 4 (75475711318732) box10541_13_gram32 box10541_13_gram33
private theorem box10541_13_gram31_checked : box10541_13_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram31_run box10541_13_gram31_left_eq box10541_13_gram31_right_eq box10541_13_gram32_checked box10541_13_gram33_checked

def box10541_13_gram15 : Tree 12 := .split 0 0x0 4 6 (-163640562402262) box10541_13_gram16 box10541_13_gram31
private theorem box10541_13_gram15_checked : box10541_13_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram15_run box10541_13_gram15_left_eq box10541_13_gram15_right_eq box10541_13_gram16_checked box10541_13_gram31_checked

def box10541_13_gram3 : Tree 12 := .split 7 0x4380403143804031438090414031 3 6 (73001715535639) box10541_13_gram4 box10541_13_gram15
private theorem box10541_13_gram3_checked : box10541_13_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram3_run box10541_13_gram3_left_eq box10541_13_gram3_right_eq box10541_13_gram4_checked box10541_13_gram15_checked

private def box10541_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031))).map Grid.toRows)
private def box10541_13_gram36_run0 : Option (Grid 12) := box10541_13_gram36_run0Rows.map Grid.ofRows
private theorem box10541_13_gram36_run0_eq : (box10541_13_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031)) = box10541_13_gram36_run0 := by decide +kernel

private theorem box10541_13_gram36_run : box10541_13_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031) = box10541_13_gram36_run0 :=
  box10541_13_gram36_run0_eq

private def box10541_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram36_run0 0 0 3 6 (73001715535639) false).map Grid.toRows)
private def box10541_13_gram36_left : Option (Grid 12) := box10541_13_gram36_leftRows.map Grid.ofRows
private theorem box10541_13_gram36_left_eq : splitChild? row10541Orientation.signs box10541_13_gram36_run0 0 0 3 6 (73001715535639) false = box10541_13_gram36_left := by decide +kernel

private def box10541_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram36_run0 0 0 3 6 (73001715535639) true).map Grid.toRows)
private def box10541_13_gram36_right : Option (Grid 12) := box10541_13_gram36_rightRows.map Grid.ofRows
private theorem box10541_13_gram36_right_eq : splitChild? row10541Orientation.signs box10541_13_gram36_run0 0 0 3 6 (73001715535639) true = box10541_13_gram36_right := by decide +kernel

private def box10541_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram36_left.bind (run row10541Orientation.signs 8 0x43104210938486736173814340314310))).map Grid.toRows)
private def box10541_13_gram37_run0 : Option (Grid 12) := box10541_13_gram37_run0Rows.map Grid.ofRows
private theorem box10541_13_gram37_run0_eq : (box10541_13_gram36_left.bind (run row10541Orientation.signs 8 0x43104210938486736173814340314310)) = box10541_13_gram37_run0 := by decide +kernel

private theorem box10541_13_gram37_run : box10541_13_gram36_left.bind (run row10541Orientation.signs 8 0x43104210938486736173814340314310) = box10541_13_gram37_run0 :=
  box10541_13_gram37_run0_eq

private def box10541_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram37_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box10541_13_gram37_left : Option (Grid 12) := box10541_13_gram37_leftRows.map Grid.ofRows
private theorem box10541_13_gram37_left_eq : splitChild? row10541Orientation.signs box10541_13_gram37_run0 0 0 4 6 (-163640562402262) false = box10541_13_gram37_left := by decide +kernel

private def box10541_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram37_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box10541_13_gram37_right : Option (Grid 12) := box10541_13_gram37_rightRows.map Grid.ofRows
private theorem box10541_13_gram37_right_eq : splitChild? row10541Orientation.signs box10541_13_gram37_run0 0 0 4 6 (-163640562402262) true = box10541_13_gram37_right := by decide +kernel

private def box10541_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram37_left.bind (run row10541Orientation.signs 29 0x9263924393629231324021309384426393629831923142313240213093a4a96442a3a67342313240a3949384a96442a3a67398a4a394a964a694))).map Grid.toRows)
private def box10541_13_gram38_run0 : Option (Grid 12) := box10541_13_gram38_run0Rows.map Grid.ofRows
private theorem box10541_13_gram38_run0_eq : (box10541_13_gram37_left.bind (run row10541Orientation.signs 29 0x9263924393629231324021309384426393629831923142313240213093a4a96442a3a67342313240a3949384a96442a3a67398a4a394a964a694)) = box10541_13_gram38_run0 := by decide +kernel

private theorem box10541_13_gram38_run : box10541_13_gram37_left.bind (run row10541Orientation.signs 29 0x9263924393629231324021309384426393629831923142313240213093a4a96442a3a67342313240a3949384a96442a3a67398a4a394a964a694) = box10541_13_gram38_run0 :=
  box10541_13_gram38_run0_eq

def box10541_13_gram38 : Tree 12 := .close 29 0x9263924393629231324021309384426393629831923142313240213093a4a96442a3a67342313240a3949384a96442a3a67398a4a394a964a694
private theorem box10541_13_gram38_checked : box10541_13_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram38_run (by decide +kernel)

private def box10541_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram37_right.bind (run row10541Orientation.signs 5 0x81636143614086946043))).map Grid.toRows)
private def box10541_13_gram39_run0 : Option (Grid 12) := box10541_13_gram39_run0Rows.map Grid.ofRows
private theorem box10541_13_gram39_run0_eq : (box10541_13_gram37_right.bind (run row10541Orientation.signs 5 0x81636143614086946043)) = box10541_13_gram39_run0 := by decide +kernel

private theorem box10541_13_gram39_run : box10541_13_gram37_right.bind (run row10541Orientation.signs 5 0x81636143614086946043) = box10541_13_gram39_run0 :=
  box10541_13_gram39_run0_eq

def box10541_13_gram39 : Tree 12 := .close 5 0x81636143614086946043
private theorem box10541_13_gram39_checked : box10541_13_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram39_run (by decide +kernel)

def box10541_13_gram37 : Tree 12 := .split 8 0x43104210938486736173814340314310 4 6 (-163640562402262) box10541_13_gram38 box10541_13_gram39
private theorem box10541_13_gram37_checked : box10541_13_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram37_run box10541_13_gram37_left_eq box10541_13_gram37_right_eq box10541_13_gram38_checked box10541_13_gram39_checked

private def box10541_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram36_right.bind (run row10541Orientation.signs 13 0x8143a04380439041403174304310421093844031431040314310))).map Grid.toRows)
private def box10541_13_gram40_run0 : Option (Grid 12) := box10541_13_gram40_run0Rows.map Grid.ofRows
private theorem box10541_13_gram40_run0_eq : (box10541_13_gram36_right.bind (run row10541Orientation.signs 13 0x8143a04380439041403174304310421093844031431040314310)) = box10541_13_gram40_run0 := by decide +kernel

private theorem box10541_13_gram40_run : box10541_13_gram36_right.bind (run row10541Orientation.signs 13 0x8143a04380439041403174304310421093844031431040314310) = box10541_13_gram40_run0 :=
  box10541_13_gram40_run0_eq

private def box10541_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram40_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box10541_13_gram40_left : Option (Grid 12) := box10541_13_gram40_leftRows.map Grid.ofRows
private theorem box10541_13_gram40_left_eq : splitChild? row10541Orientation.signs box10541_13_gram40_run0 0 0 4 6 (-163640562402262) false = box10541_13_gram40_left := by decide +kernel

private def box10541_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram40_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box10541_13_gram40_right : Option (Grid 12) := box10541_13_gram40_rightRows.map Grid.ofRows
private theorem box10541_13_gram40_right_eq : splitChild? row10541Orientation.signs box10541_13_gram40_run0 0 0 4 6 (-163640562402262) true = box10541_13_gram40_right := by decide +kernel

private def box10541_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram40_left.bind (run row10541Orientation.signs 32 0x90849062603298a032404296924393629062a0426032927142313240213042969764726374a292714231324021309764726374a2423132407430213042a37083a94342313240a394938487a342a3983193a4a394a964a643))).map Grid.toRows)
private def box10541_13_gram41_run0 : Option (Grid 12) := box10541_13_gram41_run0Rows.map Grid.ofRows
private theorem box10541_13_gram41_run0_eq : (box10541_13_gram40_left.bind (run row10541Orientation.signs 32 0x90849062603298a032404296924393629062a0426032927142313240213042969764726374a292714231324021309764726374a2423132407430213042a37083a94342313240a394938487a342a3983193a4a394a964a643)) = box10541_13_gram41_run0 := by decide +kernel

private def box10541_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram41_run0.bind (run row10541Orientation.signs 12 0x90849062603298a032404296924393629062a04260329271))).map Grid.toRows)
private def box10541_13_gram41_run32 : Option (Grid 12) := box10541_13_gram41_run32Rows.map Grid.ofRows
private theorem box10541_13_gram41_run32_eq : (box10541_13_gram41_run0.bind (run row10541Orientation.signs 12 0x90849062603298a032404296924393629062a04260329271)) = box10541_13_gram41_run32 := by decide +kernel

private theorem box10541_13_gram41_run : box10541_13_gram40_left.bind (run row10541Orientation.signs 44 0x90849062603298a032404296924393629062a0426032927142313240213042969764726374a292714231324021309764726374a2423132407430213042a37083a94342313240a394938487a342a3983193a4a394a964a643) = box10541_13_gram41_run32 :=
  run_from_eq row10541Orientation.signs 32 12 0x90849062603298a032404296924393629062a0426032927142313240213042969764726374a292714231324021309764726374a2423132407430213042a37083a94342313240a394938487a342a3983193a4a394a964a643 box10541_13_gram41_run0_eq (box10541_13_gram41_run32_eq)

def box10541_13_gram41 : Tree 12 := .close 44 0x90849062603298a032404296924393629062a0426032927142313240213042969764726374a292714231324021309764726374a2423132407430213042a37083a94342313240a394938487a342a3983193a4a394a964a643
private theorem box10541_13_gram41_checked : box10541_13_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram41_run (by decide +kernel)

private def box10541_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram40_right.bind (run row10541Orientation.signs 3 0x938498719764))).map Grid.toRows)
private def box10541_13_gram42_run0 : Option (Grid 12) := box10541_13_gram42_run0Rows.map Grid.ofRows
private theorem box10541_13_gram42_run0_eq : (box10541_13_gram40_right.bind (run row10541Orientation.signs 3 0x938498719764)) = box10541_13_gram42_run0 := by decide +kernel

private theorem box10541_13_gram42_run : box10541_13_gram40_right.bind (run row10541Orientation.signs 3 0x938498719764) = box10541_13_gram42_run0 :=
  box10541_13_gram42_run0_eq

private def box10541_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram42_run0 0 0 3 6 (95661427252294) false).map Grid.toRows)
private def box10541_13_gram42_left : Option (Grid 12) := box10541_13_gram42_leftRows.map Grid.ofRows
private theorem box10541_13_gram42_left_eq : splitChild? row10541Orientation.signs box10541_13_gram42_run0 0 0 3 6 (95661427252294) false = box10541_13_gram42_left := by decide +kernel

private def box10541_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram42_run0 0 0 3 6 (95661427252294) true).map Grid.toRows)
private def box10541_13_gram42_right : Option (Grid 12) := box10541_13_gram42_rightRows.map Grid.ofRows
private theorem box10541_13_gram42_right_eq : splitChild? row10541Orientation.signs box10541_13_gram42_run0 0 0 3 6 (95661427252294) true = box10541_13_gram42_right := by decide +kernel

private def box10541_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram42_left.bind (run row10541Orientation.signs 10 0x9364649393629271976172603260613070636043))).map Grid.toRows)
private def box10541_13_gram43_run0 : Option (Grid 12) := box10541_13_gram43_run0Rows.map Grid.ofRows
private theorem box10541_13_gram43_run0_eq : (box10541_13_gram42_left.bind (run row10541Orientation.signs 10 0x9364649393629271976172603260613070636043)) = box10541_13_gram43_run0 := by decide +kernel

private theorem box10541_13_gram43_run : box10541_13_gram42_left.bind (run row10541Orientation.signs 10 0x9364649393629271976172603260613070636043) = box10541_13_gram43_run0 :=
  box10541_13_gram43_run0_eq

def box10541_13_gram43 : Tree 12 := .close 10 0x9364649393629271976172603260613070636043
private theorem box10541_13_gram43_checked : box10541_13_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram43_run (by decide +kernel)

private def box10541_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram42_right.bind (run row10541Orientation.signs 10 0x9084906298719271976161406130604360737263))).map Grid.toRows)
private def box10541_13_gram44_run0 : Option (Grid 12) := box10541_13_gram44_run0Rows.map Grid.ofRows
private theorem box10541_13_gram44_run0_eq : (box10541_13_gram42_right.bind (run row10541Orientation.signs 10 0x9084906298719271976161406130604360737263)) = box10541_13_gram44_run0 := by decide +kernel

private theorem box10541_13_gram44_run : box10541_13_gram42_right.bind (run row10541Orientation.signs 10 0x9084906298719271976161406130604360737263) = box10541_13_gram44_run0 :=
  box10541_13_gram44_run0_eq

def box10541_13_gram44 : Tree 12 := .close 10 0x9084906298719271976161406130604360737263
private theorem box10541_13_gram44_checked : box10541_13_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram44_run (by decide +kernel)

def box10541_13_gram42 : Tree 12 := .split 3 0x938498719764 3 6 (95661427252294) box10541_13_gram43 box10541_13_gram44
private theorem box10541_13_gram42_checked : box10541_13_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram42_run box10541_13_gram42_left_eq box10541_13_gram42_right_eq box10541_13_gram43_checked box10541_13_gram44_checked

def box10541_13_gram40 : Tree 12 := .split 13 0x8143a04380439041403174304310421093844031431040314310 4 6 (-163640562402262) box10541_13_gram41 box10541_13_gram42
private theorem box10541_13_gram40_checked : box10541_13_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram40_run box10541_13_gram40_left_eq box10541_13_gram40_right_eq box10541_13_gram41_checked box10541_13_gram42_checked

def box10541_13_gram36 : Tree 12 := .split 7 0x4031431040314310403143104031 3 6 (73001715535639) box10541_13_gram37 box10541_13_gram40
private theorem box10541_13_gram36_checked : box10541_13_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram36_run box10541_13_gram36_left_eq box10541_13_gram36_right_eq box10541_13_gram37_checked box10541_13_gram40_checked

def box10541_13_gram2 : Tree 12 := .split 0 0x0 3 4 (99131384662645) box10541_13_gram3 box10541_13_gram36
private theorem box10541_13_gram2_checked : box10541_13_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram2_run box10541_13_gram2_left_eq box10541_13_gram2_right_eq box10541_13_gram3_checked box10541_13_gram36_checked

private def box10541_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram1_right.bind (run row10541Orientation.signs 10 0x4310403143804310403143106194403143804310))).map Grid.toRows)
private def box10541_13_gram45_run0 : Option (Grid 12) := box10541_13_gram45_run0Rows.map Grid.ofRows
private theorem box10541_13_gram45_run0_eq : (box10541_13_gram1_right.bind (run row10541Orientation.signs 10 0x4310403143804310403143106194403143804310)) = box10541_13_gram45_run0 := by decide +kernel

private theorem box10541_13_gram45_run : box10541_13_gram1_right.bind (run row10541Orientation.signs 10 0x4310403143804310403143106194403143804310) = box10541_13_gram45_run0 :=
  box10541_13_gram45_run0_eq

private def box10541_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram45_run0 0 0 3 4 (99131384662645) false).map Grid.toRows)
private def box10541_13_gram45_left : Option (Grid 12) := box10541_13_gram45_leftRows.map Grid.ofRows
private theorem box10541_13_gram45_left_eq : splitChild? row10541Orientation.signs box10541_13_gram45_run0 0 0 3 4 (99131384662645) false = box10541_13_gram45_left := by decide +kernel

private def box10541_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram45_run0 0 0 3 4 (99131384662645) true).map Grid.toRows)
private def box10541_13_gram45_right : Option (Grid 12) := box10541_13_gram45_rightRows.map Grid.ofRows
private theorem box10541_13_gram45_right_eq : splitChild? row10541Orientation.signs box10541_13_gram45_run0 0 0 3 4 (99131384662645) true = box10541_13_gram45_right := by decide +kernel

private def box10541_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram45_left.bind (run row10541Orientation.signs 7 0x4031438081436043403143804031))).map Grid.toRows)
private def box10541_13_gram46_run0 : Option (Grid 12) := box10541_13_gram46_run0Rows.map Grid.ofRows
private theorem box10541_13_gram46_run0_eq : (box10541_13_gram45_left.bind (run row10541Orientation.signs 7 0x4031438081436043403143804031)) = box10541_13_gram46_run0 := by decide +kernel

private theorem box10541_13_gram46_run : box10541_13_gram45_left.bind (run row10541Orientation.signs 7 0x4031438081436043403143804031) = box10541_13_gram46_run0 :=
  box10541_13_gram46_run0_eq

private def box10541_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram46_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box10541_13_gram46_left : Option (Grid 12) := box10541_13_gram46_leftRows.map Grid.ofRows
private theorem box10541_13_gram46_left_eq : splitChild? row10541Orientation.signs box10541_13_gram46_run0 0 0 4 6 (-73001715535640) false = box10541_13_gram46_left := by decide +kernel

private def box10541_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram46_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box10541_13_gram46_right : Option (Grid 12) := box10541_13_gram46_rightRows.map Grid.ofRows
private theorem box10541_13_gram46_right_eq : splitChild? row10541Orientation.signs box10541_13_gram46_run0 0 0 4 6 (-73001715535640) true = box10541_13_gram46_right := by decide +kernel

private def box10541_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram46_left.bind (run row10541Orientation.signs 1 0x8694))).map Grid.toRows)
private def box10541_13_gram47_run0 : Option (Grid 12) := box10541_13_gram47_run0Rows.map Grid.ofRows
private theorem box10541_13_gram47_run0_eq : (box10541_13_gram46_left.bind (run row10541Orientation.signs 1 0x8694)) = box10541_13_gram47_run0 := by decide +kernel

private theorem box10541_13_gram47_run : box10541_13_gram46_left.bind (run row10541Orientation.signs 1 0x8694) = box10541_13_gram47_run0 :=
  box10541_13_gram47_run0_eq

private def box10541_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram47_run0 0 0 3 6 (73001715535639) false).map Grid.toRows)
private def box10541_13_gram47_left : Option (Grid 12) := box10541_13_gram47_leftRows.map Grid.ofRows
private theorem box10541_13_gram47_left_eq : splitChild? row10541Orientation.signs box10541_13_gram47_run0 0 0 3 6 (73001715535639) false = box10541_13_gram47_left := by decide +kernel

private def box10541_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram47_run0 0 0 3 6 (73001715535639) true).map Grid.toRows)
private def box10541_13_gram47_right : Option (Grid 12) := box10541_13_gram47_rightRows.map Grid.ofRows
private theorem box10541_13_gram47_right_eq : splitChild? row10541Orientation.signs box10541_13_gram47_run0 0 0 3 6 (73001715535639) true = box10541_13_gram47_right := by decide +kernel

private def box10541_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram47_left.bind (run row10541Orientation.signs 5 0x86418631618486736173))).map Grid.toRows)
private def box10541_13_gram48_run0 : Option (Grid 12) := box10541_13_gram48_run0Rows.map Grid.ofRows
private theorem box10541_13_gram48_run0_eq : (box10541_13_gram47_left.bind (run row10541Orientation.signs 5 0x86418631618486736173)) = box10541_13_gram48_run0 := by decide +kernel

private theorem box10541_13_gram48_run : box10541_13_gram47_left.bind (run row10541Orientation.signs 5 0x86418631618486736173) = box10541_13_gram48_run0 :=
  box10541_13_gram48_run0_eq

def box10541_13_gram48 : Tree 12 := .close 5 0x86418631618486736173
private theorem box10541_13_gram48_checked : box10541_13_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram48_run (by decide +kernel)

private def box10541_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram47_right.bind (run row10541Orientation.signs 32 0x91639362916261329271976172613261934143216340213061204210321061846084426321638631321042966184216392717261863161848631213086946184726332606430613086736043))).map Grid.toRows)
private def box10541_13_gram49_run0 : Option (Grid 12) := box10541_13_gram49_run0Rows.map Grid.ofRows
private theorem box10541_13_gram49_run0_eq : (box10541_13_gram47_right.bind (run row10541Orientation.signs 32 0x91639362916261329271976172613261934143216340213061204210321061846084426321638631321042966184216392717261863161848631213086946184726332606430613086736043)) = box10541_13_gram49_run0 := by decide +kernel

private def box10541_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram49_run0.bind (run row10541Orientation.signs 6 0x916393629162613292719761))).map Grid.toRows)
private def box10541_13_gram49_run32 : Option (Grid 12) := box10541_13_gram49_run32Rows.map Grid.ofRows
private theorem box10541_13_gram49_run32_eq : (box10541_13_gram49_run0.bind (run row10541Orientation.signs 6 0x916393629162613292719761)) = box10541_13_gram49_run32 := by decide +kernel

private theorem box10541_13_gram49_run : box10541_13_gram47_right.bind (run row10541Orientation.signs 38 0x91639362916261329271976172613261934143216340213061204210321061846084426321638631321042966184216392717261863161848631213086946184726332606430613086736043) = box10541_13_gram49_run32 :=
  run_from_eq row10541Orientation.signs 32 6 0x91639362916261329271976172613261934143216340213061204210321061846084426321638631321042966184216392717261863161848631213086946184726332606430613086736043 box10541_13_gram49_run0_eq (box10541_13_gram49_run32_eq)

def box10541_13_gram49 : Tree 12 := .close 38 0x91639362916261329271976172613261934143216340213061204210321061846084426321638631321042966184216392717261863161848631213086946184726332606430613086736043
private theorem box10541_13_gram49_checked : box10541_13_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram49_run (by decide +kernel)

def box10541_13_gram47 : Tree 12 := .split 1 0x8694 3 6 (73001715535639) box10541_13_gram48 box10541_13_gram49
private theorem box10541_13_gram47_checked : box10541_13_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram47_run box10541_13_gram47_left_eq box10541_13_gram47_right_eq box10541_13_gram48_checked box10541_13_gram49_checked

private def box10541_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram46_right.bind (run row10541Orientation.signs 5 0x63416431619461736340))).map Grid.toRows)
private def box10541_13_gram50_run0 : Option (Grid 12) := box10541_13_gram50_run0Rows.map Grid.ofRows
private theorem box10541_13_gram50_run0_eq : (box10541_13_gram46_right.bind (run row10541Orientation.signs 5 0x63416431619461736340)) = box10541_13_gram50_run0 := by decide +kernel

private theorem box10541_13_gram50_run : box10541_13_gram46_right.bind (run row10541Orientation.signs 5 0x63416431619461736340) = box10541_13_gram50_run0 :=
  box10541_13_gram50_run0_eq

def box10541_13_gram50 : Tree 12 := .close 5 0x63416431619461736340
private theorem box10541_13_gram50_checked : box10541_13_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram50_run (by decide +kernel)

def box10541_13_gram46 : Tree 12 := .split 7 0x4031438081436043403143804031 4 6 (-73001715535640) box10541_13_gram47 box10541_13_gram50
private theorem box10541_13_gram46_checked : box10541_13_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram46_run box10541_13_gram46_left_eq box10541_13_gram46_right_eq box10541_13_gram47_checked box10541_13_gram50_checked

private def box10541_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram45_right.bind (run row10541Orientation.signs 21 0x436063406420632043104210427672636043603240313260634074304310604340314310403143104031))).map Grid.toRows)
private def box10541_13_gram51_run0 : Option (Grid 12) := box10541_13_gram51_run0Rows.map Grid.ofRows
private theorem box10541_13_gram51_run0_eq : (box10541_13_gram45_right.bind (run row10541Orientation.signs 21 0x436063406420632043104210427672636043603240313260634074304310604340314310403143104031)) = box10541_13_gram51_run0 := by decide +kernel

private theorem box10541_13_gram51_run : box10541_13_gram45_right.bind (run row10541Orientation.signs 21 0x436063406420632043104210427672636043603240313260634074304310604340314310403143104031) = box10541_13_gram51_run0 :=
  box10541_13_gram51_run0_eq

def box10541_13_gram51 : Tree 12 := .close 21 0x436063406420632043104210427672636043603240313260634074304310604340314310403143104031
private theorem box10541_13_gram51_checked : box10541_13_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram51_run (by decide +kernel)

def box10541_13_gram45 : Tree 12 := .split 10 0x4310403143804310403143106194403143804310 3 4 (99131384662645) box10541_13_gram46 box10541_13_gram51
private theorem box10541_13_gram45_checked : box10541_13_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram45_run box10541_13_gram45_left_eq box10541_13_gram45_right_eq box10541_13_gram46_checked box10541_13_gram51_checked

def box10541_13_gram1 : Tree 12 := .split 9 0x403143104031438040314380431040314380 4 6 (-118321138968951) box10541_13_gram2 box10541_13_gram45
theorem box10541_13_gram1_checked : box10541_13_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram1_run box10541_13_gram1_left_eq box10541_13_gram1_right_eq box10541_13_gram2_checked box10541_13_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
