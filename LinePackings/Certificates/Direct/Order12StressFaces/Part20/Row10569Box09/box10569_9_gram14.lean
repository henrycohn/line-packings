module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box09.Bounds

/-! # Gram checks for row 10569 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram0_right.bind (run row10569Orientation.signs 8 0x40314310403143804310403143804031))).map Grid.toRows)
private def box10569_9_gram14_run0 : Option (Grid 12) := box10569_9_gram14_run0Rows.map Grid.ofRows
private theorem box10569_9_gram14_run0_eq : (box10569_9_gram0_right.bind (run row10569Orientation.signs 8 0x40314310403143804310403143804031)) = box10569_9_gram14_run0 := by decide +kernel

private theorem box10569_9_gram14_run : box10569_9_gram0_right.bind (run row10569Orientation.signs 8 0x40314310403143804310403143804031) = box10569_9_gram14_run0 :=
  box10569_9_gram14_run0_eq

private def box10569_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram14_run0 0 0 7 8 (82039429401664) false).map Grid.toRows)
private def box10569_9_gram14_left : Option (Grid 12) := box10569_9_gram14_leftRows.map Grid.ofRows
private theorem box10569_9_gram14_left_eq : splitChild? row10569Orientation.signs box10569_9_gram14_run0 0 0 7 8 (82039429401664) false = box10569_9_gram14_left := by decide +kernel

private def box10569_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram14_run0 0 0 7 8 (82039429401664) true).map Grid.toRows)
private def box10569_9_gram14_right : Option (Grid 12) := box10569_9_gram14_rightRows.map Grid.ofRows
private theorem box10569_9_gram14_right_eq : splitChild? row10569Orientation.signs box10569_9_gram14_run0 0 0 7 8 (82039429401664) true = box10569_9_gram14_right := by decide +kernel

private def box10569_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram14_left.bind (run row10569Orientation.signs 14 0x431040a770a470834371804140314310718343814081803181748173))).map Grid.toRows)
private def box10569_9_gram15_run0 : Option (Grid 12) := box10569_9_gram15_run0Rows.map Grid.ofRows
private theorem box10569_9_gram15_run0_eq : (box10569_9_gram14_left.bind (run row10569Orientation.signs 14 0x431040a770a470834371804140314310718343814081803181748173)) = box10569_9_gram15_run0 := by decide +kernel

private theorem box10569_9_gram15_run : box10569_9_gram14_left.bind (run row10569Orientation.signs 14 0x431040a770a470834371804140314310718343814081803181748173) = box10569_9_gram15_run0 :=
  box10569_9_gram15_run0_eq

def box10569_9_gram15 : Tree 12 := .close 14 0x431040a770a470834371804140314310718343814081803181748173
private theorem box10569_9_gram15_checked : box10569_9_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram15_run (by decide +kernel)

private def box10569_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram14_right.bind (run row10569Orientation.signs 8 0x87a3431090a498748174403143804310))).map Grid.toRows)
private def box10569_9_gram16_run0 : Option (Grid 12) := box10569_9_gram16_run0Rows.map Grid.ofRows
private theorem box10569_9_gram16_run0_eq : (box10569_9_gram14_right.bind (run row10569Orientation.signs 8 0x87a3431090a498748174403143804310)) = box10569_9_gram16_run0 := by decide +kernel

private theorem box10569_9_gram16_run : box10569_9_gram14_right.bind (run row10569Orientation.signs 8 0x87a3431090a498748174403143804310) = box10569_9_gram16_run0 :=
  box10569_9_gram16_run0_eq

private def box10569_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram16_run0 0 0 4 11 (-69094882116934) false).map Grid.toRows)
private def box10569_9_gram16_left : Option (Grid 12) := box10569_9_gram16_leftRows.map Grid.ofRows
private theorem box10569_9_gram16_left_eq : splitChild? row10569Orientation.signs box10569_9_gram16_run0 0 0 4 11 (-69094882116934) false = box10569_9_gram16_left := by decide +kernel

private def box10569_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram16_run0 0 0 4 11 (-69094882116934) true).map Grid.toRows)
private def box10569_9_gram16_right : Option (Grid 12) := box10569_9_gram16_rightRows.map Grid.ofRows
private theorem box10569_9_gram16_right_eq : splitChild? row10569Orientation.signs box10569_9_gram16_run0 0 0 4 11 (-69094882116934) true = box10569_9_gram16_right := by decide +kernel

private theorem box10569_9_gram17_run : box10569_9_gram16_left.bind (run row10569Orientation.signs 0 0x0) = box10569_9_gram16_left :=
  run_from_zero row10569Orientation.signs 0 box10569_9_gram16_left

private def box10569_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram16_left 0 0 7 8 (108799125623558) false).map Grid.toRows)
private def box10569_9_gram17_left : Option (Grid 12) := box10569_9_gram17_leftRows.map Grid.ofRows
private theorem box10569_9_gram17_left_eq : splitChild? row10569Orientation.signs box10569_9_gram16_left 0 0 7 8 (108799125623558) false = box10569_9_gram17_left := by decide +kernel

private def box10569_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram16_left 0 0 7 8 (108799125623558) true).map Grid.toRows)
private def box10569_9_gram17_right : Option (Grid 12) := box10569_9_gram17_rightRows.map Grid.ofRows
private theorem box10569_9_gram17_right_eq : splitChild? row10569Orientation.signs box10569_9_gram16_left 0 0 7 8 (108799125623558) true = box10569_9_gram17_right := by decide +kernel

private def box10569_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram17_left.bind (run row10569Orientation.signs 17 0x60a8b073903186a0b7a8b3a893a893a7a387ba94a894b984987498a7a87481747083))).map Grid.toRows)
private def box10569_9_gram18_run0 : Option (Grid 12) := box10569_9_gram18_run0Rows.map Grid.ofRows
private theorem box10569_9_gram18_run0_eq : (box10569_9_gram17_left.bind (run row10569Orientation.signs 17 0x60a8b073903186a0b7a8b3a893a893a7a387ba94a894b984987498a7a87481747083)) = box10569_9_gram18_run0 := by decide +kernel

private theorem box10569_9_gram18_run : box10569_9_gram17_left.bind (run row10569Orientation.signs 17 0x60a8b073903186a0b7a8b3a893a893a7a387ba94a894b984987498a7a87481747083) = box10569_9_gram18_run0 :=
  box10569_9_gram18_run0_eq

private def box10569_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram18_run0 0 0 4 11 (-91983619744444) false).map Grid.toRows)
private def box10569_9_gram18_left : Option (Grid 12) := box10569_9_gram18_leftRows.map Grid.ofRows
private theorem box10569_9_gram18_left_eq : splitChild? row10569Orientation.signs box10569_9_gram18_run0 0 0 4 11 (-91983619744444) false = box10569_9_gram18_left := by decide +kernel

private def box10569_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram18_run0 0 0 4 11 (-91983619744444) true).map Grid.toRows)
private def box10569_9_gram18_right : Option (Grid 12) := box10569_9_gram18_rightRows.map Grid.ofRows
private theorem box10569_9_gram18_right_eq : splitChild? row10569Orientation.signs box10569_9_gram18_run0 0 0 4 11 (-91983619744444) true = box10569_9_gram18_right := by decide +kernel

private def box10569_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram18_left.bind (run row10569Orientation.signs 22 0x7430432040b842b6b09670b460b490a4b062b291403164b943b8b3a8b0a892b6b295ba94b984b784b184b174))).map Grid.toRows)
private def box10569_9_gram19_run0 : Option (Grid 12) := box10569_9_gram19_run0Rows.map Grid.ofRows
private theorem box10569_9_gram19_run0_eq : (box10569_9_gram18_left.bind (run row10569Orientation.signs 22 0x7430432040b842b6b09670b460b490a4b062b291403164b943b8b3a8b0a892b6b295ba94b984b784b184b174)) = box10569_9_gram19_run0 := by decide +kernel

private theorem box10569_9_gram19_run : box10569_9_gram18_left.bind (run row10569Orientation.signs 22 0x7430432040b842b6b09670b460b490a4b062b291403164b943b8b3a8b0a892b6b295ba94b984b784b184b174) = box10569_9_gram19_run0 :=
  box10569_9_gram19_run0_eq

def box10569_9_gram19 : Tree 12 := .close 22 0x7430432040b842b6b09670b460b490a4b062b291403164b943b8b3a8b0a892b6b295ba94b984b784b184b174
private theorem box10569_9_gram19_checked : box10569_9_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram19_run (by decide +kernel)

private theorem box10569_9_gram20_run : box10569_9_gram18_right.bind (run row10569Orientation.signs 0 0x0) = box10569_9_gram18_right :=
  run_from_zero row10569Orientation.signs 0 box10569_9_gram18_right

private def box10569_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram18_right 0 0 7 8 (95419277512611) false).map Grid.toRows)
private def box10569_9_gram20_left : Option (Grid 12) := box10569_9_gram20_leftRows.map Grid.ofRows
private theorem box10569_9_gram20_left_eq : splitChild? row10569Orientation.signs box10569_9_gram18_right 0 0 7 8 (95419277512611) false = box10569_9_gram20_left := by decide +kernel

private def box10569_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram18_right 0 0 7 8 (95419277512611) true).map Grid.toRows)
private def box10569_9_gram20_right : Option (Grid 12) := box10569_9_gram20_rightRows.map Grid.ofRows
private theorem box10569_9_gram20_right_eq : splitChild? row10569Orientation.signs box10569_9_gram18_right 0 0 7 8 (95419277512611) true = box10569_9_gram20_right := by decide +kernel

private def box10569_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram20_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_9_gram21_run0 : Option (Grid 12) := box10569_9_gram21_run0Rows.map Grid.ofRows
private theorem box10569_9_gram21_run0_eq : (box10569_9_gram20_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_9_gram21_run0 := by decide +kernel

private theorem box10569_9_gram21_run : box10569_9_gram20_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_9_gram21_run0 :=
  box10569_9_gram21_run0_eq

def box10569_9_gram21 : Tree 12 := .close 2 0x30414387
private theorem box10569_9_gram21_checked : box10569_9_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram21_run (by decide +kernel)

private def box10569_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram20_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_9_gram22_run0 : Option (Grid 12) := box10569_9_gram22_run0Rows.map Grid.ofRows
private theorem box10569_9_gram22_run0_eq : (box10569_9_gram20_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_9_gram22_run0 := by decide +kernel

private theorem box10569_9_gram22_run : box10569_9_gram20_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_9_gram22_run0 :=
  box10569_9_gram22_run0_eq

def box10569_9_gram22 : Tree 12 := .close 2 0x30414387
private theorem box10569_9_gram22_checked : box10569_9_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box10569_9_gram22_run (by decide +kernel)

def box10569_9_gram20 : Tree 12 := .split 0 0x0 7 8 (95419277512611) box10569_9_gram21 box10569_9_gram22
private theorem box10569_9_gram20_checked : box10569_9_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram20_run box10569_9_gram20_left_eq box10569_9_gram20_right_eq box10569_9_gram21_checked box10569_9_gram22_checked

def box10569_9_gram18 : Tree 12 := .split 17 0x60a8b073903186a0b7a8b3a893a893a7a387ba94a894b984987498a7a87481747083 4 11 (-91983619744444) box10569_9_gram19 box10569_9_gram20
private theorem box10569_9_gram18_checked : box10569_9_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box10569_9_gram18_run box10569_9_gram18_left_eq box10569_9_gram18_right_eq box10569_9_gram19_checked box10569_9_gram20_checked

private def box10569_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram17_right.bind (run row10569Orientation.signs 32 0x4397b0a691a4b184a174817487a380a37183a0414031431093a860a893a7a3974397a874a174817487a380a37183403186a0431093a893a7a397a874817487a3a041403193a893a7a397439793a893a7a39793a893a7a39793a870a893a7a387a17487a37183a041632060a8a387b7849874a17481747183a873))).map Grid.toRows)
private def box10569_9_gram23_run0 : Option (Grid 12) := box10569_9_gram23_run0Rows.map Grid.ofRows
private theorem box10569_9_gram23_run0_eq : (box10569_9_gram17_right.bind (run row10569Orientation.signs 32 0x4397b0a691a4b184a174817487a380a37183a0414031431093a860a893a7a3974397a874a174817487a380a37183403186a0431093a893a7a397a874817487a3a041403193a893a7a397439793a893a7a39793a893a7a39793a870a893a7a387a17487a37183a041632060a8a387b7849874a17481747183a873)) = box10569_9_gram23_run0 := by decide +kernel

private def box10569_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram23_run0.bind (run row10569Orientation.signs 29 0x4397b0a691a4b184a174817487a380a37183a0414031431093a860a893a7a3974397a874a174817487a380a37183403186a0431093a893a7a397))).map Grid.toRows)
private def box10569_9_gram23_run32 : Option (Grid 12) := box10569_9_gram23_run32Rows.map Grid.ofRows
private theorem box10569_9_gram23_run32_eq : (box10569_9_gram23_run0.bind (run row10569Orientation.signs 29 0x4397b0a691a4b184a174817487a380a37183a0414031431093a860a893a7a3974397a874a174817487a380a37183403186a0431093a893a7a397)) = box10569_9_gram23_run32 := by decide +kernel

private theorem box10569_9_gram23_run : box10569_9_gram17_right.bind (run row10569Orientation.signs 61 0x4397b0a691a4b184a174817487a380a37183a0414031431093a860a893a7a3974397a874a174817487a380a37183403186a0431093a893a7a397a874817487a3a041403193a893a7a397439793a893a7a39793a893a7a39793a870a893a7a387a17487a37183a041632060a8a387b7849874a17481747183a873) = box10569_9_gram23_run32 :=
  run_from_eq row10569Orientation.signs 32 29 0x4397b0a691a4b184a174817487a380a37183a0414031431093a860a893a7a3974397a874a174817487a380a37183403186a0431093a893a7a397a874817487a3a041403193a893a7a397439793a893a7a39793a893a7a39793a870a893a7a387a17487a37183a041632060a8a387b7849874a17481747183a873 box10569_9_gram23_run0_eq (box10569_9_gram23_run32_eq)

private def box10569_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram23_run32 0 0 4 11 (-91983619744444) false).map Grid.toRows)
private def box10569_9_gram23_left : Option (Grid 12) := box10569_9_gram23_leftRows.map Grid.ofRows
private theorem box10569_9_gram23_left_eq : splitChild? row10569Orientation.signs box10569_9_gram23_run32 0 0 4 11 (-91983619744444) false = box10569_9_gram23_left := by decide +kernel

private def box10569_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram23_run32 0 0 4 11 (-91983619744444) true).map Grid.toRows)
private def box10569_9_gram23_right : Option (Grid 12) := box10569_9_gram23_rightRows.map Grid.ofRows
private theorem box10569_9_gram23_right_eq : splitChild? row10569Orientation.signs box10569_9_gram23_run32 0 0 4 11 (-91983619744444) true = box10569_9_gram23_right := by decide +kernel

private theorem box10569_9_gram24_run : box10569_9_gram23_left.bind (run row10569Orientation.signs 0 0x0) = box10569_9_gram23_left :=
  run_from_zero row10569Orientation.signs 0 box10569_9_gram23_left

private def box10569_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram23_left 0 0 4 11 (-103427988558199) false).map Grid.toRows)
private def box10569_9_gram24_left : Option (Grid 12) := box10569_9_gram24_leftRows.map Grid.ofRows
private theorem box10569_9_gram24_left_eq : splitChild? row10569Orientation.signs box10569_9_gram23_left 0 0 4 11 (-103427988558199) false = box10569_9_gram24_left := by decide +kernel

private def box10569_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram23_left 0 0 4 11 (-103427988558199) true).map Grid.toRows)
private def box10569_9_gram24_right : Option (Grid 12) := box10569_9_gram24_rightRows.map Grid.ofRows
private theorem box10569_9_gram24_right_eq : splitChild? row10569Orientation.signs box10569_9_gram23_left 0 0 4 11 (-103427988558199) true = box10569_9_gram24_right := by decide +kernel

private def box10569_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram24_left.bind (run row10569Orientation.signs 4 0xa397903193a7a397))).map Grid.toRows)
private def box10569_9_gram25_run0 : Option (Grid 12) := box10569_9_gram25_run0Rows.map Grid.ofRows
private theorem box10569_9_gram25_run0_eq : (box10569_9_gram24_left.bind (run row10569Orientation.signs 4 0xa397903193a7a397)) = box10569_9_gram25_run0 := by decide +kernel

private theorem box10569_9_gram25_run : box10569_9_gram24_left.bind (run row10569Orientation.signs 4 0xa397903193a7a397) = box10569_9_gram25_run0 :=
  box10569_9_gram25_run0_eq

private def box10569_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram25_run0 0 0 7 8 (119031850342408) false).map Grid.toRows)
private def box10569_9_gram25_left : Option (Grid 12) := box10569_9_gram25_leftRows.map Grid.ofRows
private theorem box10569_9_gram25_left_eq : splitChild? row10569Orientation.signs box10569_9_gram25_run0 0 0 7 8 (119031850342408) false = box10569_9_gram25_left := by decide +kernel

private def box10569_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram25_run0 0 0 7 8 (119031850342408) true).map Grid.toRows)
private def box10569_9_gram25_right : Option (Grid 12) := box10569_9_gram25_rightRows.map Grid.ofRows
private theorem box10569_9_gram25_right_eq : splitChild? row10569Orientation.signs box10569_9_gram25_run0 0 0 7 8 (119031850342408) true = box10569_9_gram25_right := by decide +kernel

private def box10569_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram25_left.bind (run row10569Orientation.signs 15 0x321032b921b9b3a893a8a38792b6b296b295ba94b984a874987498a39230))).map Grid.toRows)
private def box10569_9_gram26_run0 : Option (Grid 12) := box10569_9_gram26_run0Rows.map Grid.ofRows
private theorem box10569_9_gram26_run0_eq : (box10569_9_gram25_left.bind (run row10569Orientation.signs 15 0x321032b921b9b3a893a8a38792b6b296b295ba94b984a874987498a39230)) = box10569_9_gram26_run0 := by decide +kernel

private theorem box10569_9_gram26_run : box10569_9_gram25_left.bind (run row10569Orientation.signs 15 0x321032b921b9b3a893a8a38792b6b296b295ba94b984a874987498a39230) = box10569_9_gram26_run0 :=
  box10569_9_gram26_run0_eq

def box10569_9_gram26 : Tree 12 := .close 15 0x321032b921b9b3a893a8a38792b6b296b295ba94b984a874987498a39230
private theorem box10569_9_gram26_checked : box10569_9_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram26_run (by decide +kernel)

private def box10569_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram25_right.bind (run row10569Orientation.signs 18 0x40b8b09690a4b984987487a3a0419031403143a993a893a7a3879874a17498a37183a873))).map Grid.toRows)
private def box10569_9_gram27_run0 : Option (Grid 12) := box10569_9_gram27_run0Rows.map Grid.ofRows
private theorem box10569_9_gram27_run0_eq : (box10569_9_gram25_right.bind (run row10569Orientation.signs 18 0x40b8b09690a4b984987487a3a0419031403143a993a893a7a3879874a17498a37183a873)) = box10569_9_gram27_run0 := by decide +kernel

private theorem box10569_9_gram27_run : box10569_9_gram25_right.bind (run row10569Orientation.signs 18 0x40b8b09690a4b984987487a3a0419031403143a993a893a7a3879874a17498a37183a873) = box10569_9_gram27_run0 :=
  box10569_9_gram27_run0_eq

def box10569_9_gram27 : Tree 12 := .close 18 0x40b8b09690a4b984987487a3a0419031403143a993a893a7a3879874a17498a37183a873
private theorem box10569_9_gram27_checked : box10569_9_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box10569_9_gram27_run (by decide +kernel)

def box10569_9_gram25 : Tree 12 := .split 4 0xa397903193a7a397 7 8 (119031850342408) box10569_9_gram26 box10569_9_gram27
private theorem box10569_9_gram25_checked : box10569_9_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box10569_9_gram25_run box10569_9_gram25_left_eq box10569_9_gram25_right_eq box10569_9_gram26_checked box10569_9_gram27_checked

private def box10569_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram24_right.bind (run row10569Orientation.signs 32 0x93a8a39790a4817487a3a04190314031431093a893a7a3974397a17471834031431093a893a7a397439791a4a874a174817487a3718393a893a7a397a874817487a3718393a893a7a397))).map Grid.toRows)
private def box10569_9_gram28_run0 : Option (Grid 12) := box10569_9_gram28_run0Rows.map Grid.ofRows
private theorem box10569_9_gram28_run0_eq : (box10569_9_gram24_right.bind (run row10569Orientation.signs 32 0x93a8a39790a4817487a3a04190314031431093a893a7a3974397a17471834031431093a893a7a397439791a4a874a174817487a3718393a893a7a397a874817487a3718393a893a7a397)) = box10569_9_gram28_run0 := by decide +kernel

private def box10569_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram28_run0.bind (run row10569Orientation.signs 5 0x93a8a39790a4817487a3))).map Grid.toRows)
private def box10569_9_gram28_run32 : Option (Grid 12) := box10569_9_gram28_run32Rows.map Grid.ofRows
private theorem box10569_9_gram28_run32_eq : (box10569_9_gram28_run0.bind (run row10569Orientation.signs 5 0x93a8a39790a4817487a3)) = box10569_9_gram28_run32 := by decide +kernel

private theorem box10569_9_gram28_run : box10569_9_gram24_right.bind (run row10569Orientation.signs 37 0x93a8a39790a4817487a3a04190314031431093a893a7a3974397a17471834031431093a893a7a397439791a4a874a174817487a3718393a893a7a397a874817487a3718393a893a7a397) = box10569_9_gram28_run32 :=
  run_from_eq row10569Orientation.signs 32 5 0x93a8a39790a4817487a3a04190314031431093a893a7a3974397a17471834031431093a893a7a397439791a4a874a174817487a3718393a893a7a397a874817487a3718393a893a7a397 box10569_9_gram28_run0_eq (box10569_9_gram28_run32_eq)

private def box10569_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram28_run32 0 0 7 8 (119031850342408) false).map Grid.toRows)
private def box10569_9_gram28_left : Option (Grid 12) := box10569_9_gram28_leftRows.map Grid.ofRows
private theorem box10569_9_gram28_left_eq : splitChild? row10569Orientation.signs box10569_9_gram28_run32 0 0 7 8 (119031850342408) false = box10569_9_gram28_left := by decide +kernel

private def box10569_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram28_run32 0 0 7 8 (119031850342408) true).map Grid.toRows)
private def box10569_9_gram28_right : Option (Grid 12) := box10569_9_gram28_rightRows.map Grid.ofRows
private theorem box10569_9_gram28_right_eq : splitChild? row10569Orientation.signs box10569_9_gram28_run32 0 0 7 8 (119031850342408) true = box10569_9_gram28_right := by decide +kernel

private def box10569_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram28_left.bind (run row10569Orientation.signs 16 0xb21021b9b0a892b6b296b096b295ba94b984b184b084a8749874817498a39230))).map Grid.toRows)
private def box10569_9_gram29_run0 : Option (Grid 12) := box10569_9_gram29_run0Rows.map Grid.ofRows
private theorem box10569_9_gram29_run0_eq : (box10569_9_gram28_left.bind (run row10569Orientation.signs 16 0xb21021b9b0a892b6b296b096b295ba94b984b184b084a8749874817498a39230)) = box10569_9_gram29_run0 := by decide +kernel

private theorem box10569_9_gram29_run : box10569_9_gram28_left.bind (run row10569Orientation.signs 16 0xb21021b9b0a892b6b296b096b295ba94b984b184b084a8749874817498a39230) = box10569_9_gram29_run0 :=
  box10569_9_gram29_run0_eq

def box10569_9_gram29 : Tree 12 := .close 16 0xb21021b9b0a892b6b296b096b295ba94b984b184b084a8749874817498a39230
private theorem box10569_9_gram29_checked : box10569_9_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram29_run (by decide +kernel)

private def box10569_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram28_right.bind (run row10569Orientation.signs 32 0x321032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817498a387a3b2a3a293718392b132902130b3a893a893a7a387b2a690a4ba94ba84b984b184987481747183a8734031329092304310))).map Grid.toRows)
private def box10569_9_gram30_run0 : Option (Grid 12) := box10569_9_gram30_run0Rows.map Grid.ofRows
private theorem box10569_9_gram30_run0_eq : (box10569_9_gram28_right.bind (run row10569Orientation.signs 32 0x321032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817498a387a3b2a3a293718392b132902130b3a893a893a7a387b2a690a4ba94ba84b984b184987481747183a8734031329092304310)) = box10569_9_gram30_run0 := by decide +kernel

private def box10569_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram30_run0.bind (run row10569Orientation.signs 9 0x321032ba21b9b3a8a39792b6b296a2b591a4))).map Grid.toRows)
private def box10569_9_gram30_run32 : Option (Grid 12) := box10569_9_gram30_run32Rows.map Grid.ofRows
private theorem box10569_9_gram30_run32_eq : (box10569_9_gram30_run0.bind (run row10569Orientation.signs 9 0x321032ba21b9b3a8a39792b6b296a2b591a4)) = box10569_9_gram30_run32 := by decide +kernel

private theorem box10569_9_gram30_run : box10569_9_gram28_right.bind (run row10569Orientation.signs 41 0x321032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817498a387a3b2a3a293718392b132902130b3a893a893a7a387b2a690a4ba94ba84b984b184987481747183a8734031329092304310) = box10569_9_gram30_run32 :=
  run_from_eq row10569Orientation.signs 32 9 0x321032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817498a387a3b2a3a293718392b132902130b3a893a893a7a387b2a690a4ba94ba84b984b184987481747183a8734031329092304310 box10569_9_gram30_run0_eq (box10569_9_gram30_run32_eq)

def box10569_9_gram30 : Tree 12 := .close 41 0x321032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817498a387a3b2a3a293718392b132902130b3a893a893a7a387b2a690a4ba94ba84b984b184987481747183a8734031329092304310
private theorem box10569_9_gram30_checked : box10569_9_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box10569_9_gram30_run (by decide +kernel)

def box10569_9_gram28 : Tree 12 := .split 37 0x93a8a39790a4817487a3a04190314031431093a893a7a3974397a17471834031431093a893a7a397439791a4a874a174817487a3718393a893a7a397a874817487a3718393a893a7a397 7 8 (119031850342408) box10569_9_gram29 box10569_9_gram30
private theorem box10569_9_gram28_checked : box10569_9_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram28_run box10569_9_gram28_left_eq box10569_9_gram28_right_eq box10569_9_gram29_checked box10569_9_gram30_checked

def box10569_9_gram24 : Tree 12 := .split 0 0x0 4 11 (-103427988558199) box10569_9_gram25 box10569_9_gram28
private theorem box10569_9_gram24_checked : box10569_9_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box10569_9_gram24_run box10569_9_gram24_left_eq box10569_9_gram24_right_eq box10569_9_gram25_checked box10569_9_gram28_checked

private def box10569_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram23_right.bind (run row10569Orientation.signs 10 0x85ba93a8a397ba94b984b0747083b79140314310))).map Grid.toRows)
private def box10569_9_gram31_run0 : Option (Grid 12) := box10569_9_gram31_run0Rows.map Grid.ofRows
private theorem box10569_9_gram31_run0_eq : (box10569_9_gram23_right.bind (run row10569Orientation.signs 10 0x85ba93a8a397ba94b984b0747083b79140314310)) = box10569_9_gram31_run0 := by decide +kernel

private theorem box10569_9_gram31_run : box10569_9_gram23_right.bind (run row10569Orientation.signs 10 0x85ba93a8a397ba94b984b0747083b79140314310) = box10569_9_gram31_run0 :=
  box10569_9_gram31_run0_eq

private def box10569_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram31_run0 0 0 4 11 (-80539250930689) false).map Grid.toRows)
private def box10569_9_gram31_left : Option (Grid 12) := box10569_9_gram31_leftRows.map Grid.ofRows
private theorem box10569_9_gram31_left_eq : splitChild? row10569Orientation.signs box10569_9_gram31_run0 0 0 4 11 (-80539250930689) false = box10569_9_gram31_left := by decide +kernel

private def box10569_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram31_run0 0 0 4 11 (-80539250930689) true).map Grid.toRows)
private def box10569_9_gram31_right : Option (Grid 12) := box10569_9_gram31_rightRows.map Grid.ofRows
private theorem box10569_9_gram31_right_eq : splitChild? row10569Orientation.signs box10569_9_gram31_run0 0 0 4 11 (-80539250930689) true = box10569_9_gram31_right := by decide +kernel

private def box10569_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram31_left.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431051b993a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a397439791a4b184a874a174817487a371833290923093a893a7a397b2a698b490a4ba94a874817487a3a0419031))).map Grid.toRows)
private def box10569_9_gram32_run0 : Option (Grid 12) := box10569_9_gram32_run0Rows.map Grid.ofRows
private theorem box10569_9_gram32_run0_eq : (box10569_9_gram31_left.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431051b993a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a397439791a4b184a874a174817487a371833290923093a893a7a397b2a698b490a4ba94a874817487a3a0419031)) = box10569_9_gram32_run0 := by decide +kernel

private def box10569_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram32_run0.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431051b993a893a7a397439790a4a874817487a3))).map Grid.toRows)
private def box10569_9_gram32_run32 : Option (Grid 12) := box10569_9_gram32_run32Rows.map Grid.ofRows
private theorem box10569_9_gram32_run32_eq : (box10569_9_gram32_run0.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431051b993a893a7a397439790a4a874817487a3)) = box10569_9_gram32_run32 := by decide +kernel

private def box10569_9_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram32_run32.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a8748174))).map Grid.toRows)
private def box10569_9_gram32_run64 : Option (Grid 12) := box10569_9_gram32_run64Rows.map Grid.ofRows
private theorem box10569_9_gram32_run64_eq : (box10569_9_gram32_run32.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a8748174)) = box10569_9_gram32_run64 := by decide +kernel

private def box10569_9_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram32_run64.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4))).map Grid.toRows)
private def box10569_9_gram32_run96 : Option (Grid 12) := box10569_9_gram32_run96Rows.map Grid.ofRows
private theorem box10569_9_gram32_run96_eq : (box10569_9_gram32_run64.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4)) = box10569_9_gram32_run96 := by decide +kernel

private def box10569_9_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram32_run96.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397))).map Grid.toRows)
private def box10569_9_gram32_run128 : Option (Grid 12) := box10569_9_gram32_run128Rows.map Grid.ofRows
private theorem box10569_9_gram32_run128_eq : (box10569_9_gram32_run96.bind (run row10569Orientation.signs 32 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397)) = box10569_9_gram32_run128 := by decide +kernel

private def box10569_9_gram32_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram32_run128.bind (run row10569Orientation.signs 8 0x85ba4397b184817487a3403132904310))).map Grid.toRows)
private def box10569_9_gram32_run160 : Option (Grid 12) := box10569_9_gram32_run160Rows.map Grid.ofRows
private theorem box10569_9_gram32_run160_eq : (box10569_9_gram32_run128.bind (run row10569Orientation.signs 8 0x85ba4397b184817487a3403132904310)) = box10569_9_gram32_run160 := by decide +kernel

private theorem box10569_9_gram32_run : box10569_9_gram31_left.bind (run row10569Orientation.signs 168 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431051b993a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a397439791a4b184a874a174817487a371833290923093a893a7a397b2a698b490a4ba94a874817487a3a0419031) = box10569_9_gram32_run160 :=
  run_from_eq row10569Orientation.signs 32 136 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431051b993a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a397439791a4b184a874a174817487a371833290923093a893a7a397b2a698b490a4ba94a874817487a3a0419031 box10569_9_gram32_run0_eq (run_from_eq row10569Orientation.signs 32 104 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431051b993a893a7a397439790a4a874817487a3 box10569_9_gram32_run32_eq (run_from_eq row10569Orientation.signs 32 72 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a8748174 box10569_9_gram32_run64_eq (run_from_eq row10569Orientation.signs 32 40 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4 box10569_9_gram32_run96_eq (run_from_eq row10569Orientation.signs 32 8 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397 box10569_9_gram32_run128_eq (box10569_9_gram32_run160_eq)))))

private def box10569_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram32_run160 0 0 7 8 (119031850342408) false).map Grid.toRows)
private def box10569_9_gram32_left : Option (Grid 12) := box10569_9_gram32_leftRows.map Grid.ofRows
private theorem box10569_9_gram32_left_eq : splitChild? row10569Orientation.signs box10569_9_gram32_run160 0 0 7 8 (119031850342408) false = box10569_9_gram32_left := by decide +kernel

private def box10569_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram32_run160 0 0 7 8 (119031850342408) true).map Grid.toRows)
private def box10569_9_gram32_right : Option (Grid 12) := box10569_9_gram32_rightRows.map Grid.ofRows
private theorem box10569_9_gram32_right_eq : splitChild? row10569Orientation.signs box10569_9_gram32_run160 0 0 7 8 (119031850342408) true = box10569_9_gram32_right := by decide +kernel

private def box10569_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram32_left.bind (run row10569Orientation.signs 26 0xb432423143104210321021ba21b9b3a8a387438792b6b296a2b5b295ba94b984b184a8749874a1748174718392b1403121304310))).map Grid.toRows)
private def box10569_9_gram33_run0 : Option (Grid 12) := box10569_9_gram33_run0Rows.map Grid.ofRows
private theorem box10569_9_gram33_run0_eq : (box10569_9_gram32_left.bind (run row10569Orientation.signs 26 0xb432423143104210321021ba21b9b3a8a387438792b6b296a2b5b295ba94b984b184a8749874a1748174718392b1403121304310)) = box10569_9_gram33_run0 := by decide +kernel

private theorem box10569_9_gram33_run : box10569_9_gram32_left.bind (run row10569Orientation.signs 26 0xb432423143104210321021ba21b9b3a8a387438792b6b296a2b5b295ba94b984b184a8749874a1748174718392b1403121304310) = box10569_9_gram33_run0 :=
  box10569_9_gram33_run0_eq

def box10569_9_gram33 : Tree 12 := .close 26 0xb432423143104210321021ba21b9b3a8a387438792b6b296a2b5b295ba94b984b184a8749874a1748174718392b1403121304310
private theorem box10569_9_gram33_checked : box10569_9_gram33.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram33_run (by decide +kernel)

private def box10569_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram32_right.bind (run row10569Orientation.signs 27 0x312021b992b632a6a2b5ba94b984b1849874817487a3b2a37183a25353bab3a863a853a8a387a2b5ba94b984987481747183a8736390))).map Grid.toRows)
private def box10569_9_gram34_run0 : Option (Grid 12) := box10569_9_gram34_run0Rows.map Grid.ofRows
private theorem box10569_9_gram34_run0_eq : (box10569_9_gram32_right.bind (run row10569Orientation.signs 27 0x312021b992b632a6a2b5ba94b984b1849874817487a3b2a37183a25353bab3a863a853a8a387a2b5ba94b984987481747183a8736390)) = box10569_9_gram34_run0 := by decide +kernel

private theorem box10569_9_gram34_run : box10569_9_gram32_right.bind (run row10569Orientation.signs 27 0x312021b992b632a6a2b5ba94b984b1849874817487a3b2a37183a25353bab3a863a853a8a387a2b5ba94b984987481747183a8736390) = box10569_9_gram34_run0 :=
  box10569_9_gram34_run0_eq

def box10569_9_gram34 : Tree 12 := .close 27 0x312021b992b632a6a2b5ba94b984b1849874817487a3b2a37183a25353bab3a863a853a8a387a2b5ba94b984987481747183a8736390
private theorem box10569_9_gram34_checked : box10569_9_gram34.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box10569_9_gram34_run (by decide +kernel)

def box10569_9_gram32 : Tree 12 := .split 168 0x85ba4397b184817487a340313290431093a893a7a3974397b1a590a4a174718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431093a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a3974397b1a591a4b184a874a174817487a3718340313290431051b993a893a7a397439790a4a874817487a3718392b1a041903140312130431093a893a7a397439791a4b184a874a174817487a371833290923093a893a7a397b2a698b490a4ba94a874817487a3a0419031 7 8 (119031850342408) box10569_9_gram33 box10569_9_gram34
private theorem box10569_9_gram32_checked : box10569_9_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box10569_9_gram32_run box10569_9_gram32_left_eq box10569_9_gram32_right_eq box10569_9_gram33_checked box10569_9_gram34_checked

private def box10569_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram31_right.bind (run row10569Orientation.signs 32 0xb0626052b2a065a860a850a8a2b5a0b580b4b084a87487a3b2a380a3b06250626052a041403132a03290431085b965a860a850a8a3974397b387a2b5a8749874a17487a380a37183a04190314031431086ba85b993a893a7a3974397b2a698b490a4ba94b794b984b784a874a174817487a37183))).map Grid.toRows)
private def box10569_9_gram35_run0 : Option (Grid 12) := box10569_9_gram35_run0Rows.map Grid.ofRows
private theorem box10569_9_gram35_run0_eq : (box10569_9_gram31_right.bind (run row10569Orientation.signs 32 0xb0626052b2a065a860a850a8a2b5a0b580b4b084a87487a3b2a380a3b06250626052a041403132a03290431085b965a860a850a8a3974397b387a2b5a8749874a17487a380a37183a04190314031431086ba85b993a893a7a3974397b2a698b490a4ba94b794b984b784a874a174817487a37183)) = box10569_9_gram35_run0 := by decide +kernel

private def box10569_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram35_run0.bind (run row10569Orientation.signs 26 0xb0626052b2a065a860a850a8a2b5a0b580b4b084a87487a3b2a380a3b06250626052a041403132a03290431085b965a860a850a8))).map Grid.toRows)
private def box10569_9_gram35_run32 : Option (Grid 12) := box10569_9_gram35_run32Rows.map Grid.ofRows
private theorem box10569_9_gram35_run32_eq : (box10569_9_gram35_run0.bind (run row10569Orientation.signs 26 0xb0626052b2a065a860a850a8a2b5a0b580b4b084a87487a3b2a380a3b06250626052a041403132a03290431085b965a860a850a8)) = box10569_9_gram35_run32 := by decide +kernel

private theorem box10569_9_gram35_run : box10569_9_gram31_right.bind (run row10569Orientation.signs 58 0xb0626052b2a065a860a850a8a2b5a0b580b4b084a87487a3b2a380a3b06250626052a041403132a03290431085b965a860a850a8a3974397b387a2b5a8749874a17487a380a37183a04190314031431086ba85b993a893a7a3974397b2a698b490a4ba94b794b984b784a874a174817487a37183) = box10569_9_gram35_run32 :=
  run_from_eq row10569Orientation.signs 32 26 0xb0626052b2a065a860a850a8a2b5a0b580b4b084a87487a3b2a380a3b06250626052a041403132a03290431085b965a860a850a8a3974397b387a2b5a8749874a17487a380a37183a04190314031431086ba85b993a893a7a3974397b2a698b490a4ba94b794b984b784a874a174817487a37183 box10569_9_gram35_run0_eq (box10569_9_gram35_run32_eq)

def box10569_9_gram35 : Tree 12 := .close 58 0xb0626052b2a065a860a850a8a2b5a0b580b4b084a87487a3b2a380a3b06250626052a041403132a03290431085b965a860a850a8a3974397b387a2b5a8749874a17487a380a37183a04190314031431086ba85b993a893a7a3974397b2a698b490a4ba94b794b984b784a874a174817487a37183
private theorem box10569_9_gram35_checked : box10569_9_gram35.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box10569_9_gram35_run (by decide +kernel)

def box10569_9_gram31 : Tree 12 := .split 10 0x85ba93a8a397ba94b984b0747083b79140314310 4 11 (-80539250930689) box10569_9_gram32 box10569_9_gram35
private theorem box10569_9_gram31_checked : box10569_9_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram31_run box10569_9_gram31_left_eq box10569_9_gram31_right_eq box10569_9_gram32_checked box10569_9_gram35_checked

def box10569_9_gram23 : Tree 12 := .split 61 0x4397b0a691a4b184a174817487a380a37183a0414031431093a860a893a7a3974397a874a174817487a380a37183403186a0431093a893a7a397a874817487a3a041403193a893a7a397439793a893a7a39793a893a7a39793a870a893a7a387a17487a37183a041632060a8a387b7849874a17481747183a873 4 11 (-91983619744444) box10569_9_gram24 box10569_9_gram31
private theorem box10569_9_gram23_checked : box10569_9_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram23_run box10569_9_gram23_left_eq box10569_9_gram23_right_eq box10569_9_gram24_checked box10569_9_gram31_checked

def box10569_9_gram17 : Tree 12 := .split 0 0x0 7 8 (108799125623558) box10569_9_gram18 box10569_9_gram23
private theorem box10569_9_gram17_checked : box10569_9_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box10569_9_gram17_run box10569_9_gram17_left_eq box10569_9_gram17_right_eq box10569_9_gram18_checked box10569_9_gram23_checked

private def box10569_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram16_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184))).map Grid.toRows)
private def box10569_9_gram36_run0 : Option (Grid 12) := box10569_9_gram36_run0Rows.map Grid.ofRows
private theorem box10569_9_gram36_run0_eq : (box10569_9_gram16_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184)) = box10569_9_gram36_run0 := by decide +kernel

private theorem box10569_9_gram36_run : box10569_9_gram16_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184) = box10569_9_gram36_run0 :=
  box10569_9_gram36_run0_eq

private def box10569_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram36_run0 0 0 7 8 (108399205345055) false).map Grid.toRows)
private def box10569_9_gram36_left : Option (Grid 12) := box10569_9_gram36_leftRows.map Grid.ofRows
private theorem box10569_9_gram36_left_eq : splitChild? row10569Orientation.signs box10569_9_gram36_run0 0 0 7 8 (108399205345055) false = box10569_9_gram36_left := by decide +kernel

private def box10569_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram36_run0 0 0 7 8 (108399205345055) true).map Grid.toRows)
private def box10569_9_gram36_right : Option (Grid 12) := box10569_9_gram36_rightRows.map Grid.ofRows
private theorem box10569_9_gram36_right_eq : splitChild? row10569Orientation.signs box10569_9_gram36_run0 0 0 7 8 (108399205345055) true = box10569_9_gram36_right := by decide +kernel

private def box10569_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram36_left.bind (run row10569Orientation.signs 6 0xba8585bab198a89498748174))).map Grid.toRows)
private def box10569_9_gram37_run0 : Option (Grid 12) := box10569_9_gram37_run0Rows.map Grid.ofRows
private theorem box10569_9_gram37_run0_eq : (box10569_9_gram36_left.bind (run row10569Orientation.signs 6 0xba8585bab198a89498748174)) = box10569_9_gram37_run0 := by decide +kernel

private theorem box10569_9_gram37_run : box10569_9_gram36_left.bind (run row10569Orientation.signs 6 0xba8585bab198a89498748174) = box10569_9_gram37_run0 :=
  box10569_9_gram37_run0_eq

private def box10569_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram37_run0 0 0 4 11 (-46206144489424) false).map Grid.toRows)
private def box10569_9_gram37_left : Option (Grid 12) := box10569_9_gram37_leftRows.map Grid.ofRows
private theorem box10569_9_gram37_left_eq : splitChild? row10569Orientation.signs box10569_9_gram37_run0 0 0 4 11 (-46206144489424) false = box10569_9_gram37_left := by decide +kernel

private def box10569_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram37_run0 0 0 4 11 (-46206144489424) true).map Grid.toRows)
private def box10569_9_gram37_right : Option (Grid 12) := box10569_9_gram37_rightRows.map Grid.ofRows
private theorem box10569_9_gram37_right_eq : splitChild? row10569Orientation.signs box10569_9_gram37_run0 0 0 4 11 (-46206144489424) true = box10569_9_gram37_right := by decide +kernel

private theorem box10569_9_gram38_run : box10569_9_gram37_left.bind (run row10569Orientation.signs 0 0x0) = box10569_9_gram37_left :=
  run_from_zero row10569Orientation.signs 0 box10569_9_gram37_left

private def box10569_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram37_left 0 0 7 8 (95219317373359) false).map Grid.toRows)
private def box10569_9_gram38_left : Option (Grid 12) := box10569_9_gram38_leftRows.map Grid.ofRows
private theorem box10569_9_gram38_left_eq : splitChild? row10569Orientation.signs box10569_9_gram37_left 0 0 7 8 (95219317373359) false = box10569_9_gram38_left := by decide +kernel

private def box10569_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram37_left 0 0 7 8 (95219317373359) true).map Grid.toRows)
private def box10569_9_gram38_right : Option (Grid 12) := box10569_9_gram38_rightRows.map Grid.ofRows
private theorem box10569_9_gram38_right_eq : splitChild? row10569Orientation.signs box10569_9_gram37_left 0 0 7 8 (95219317373359) true = box10569_9_gram38_right := by decide +kernel

private def box10569_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram38_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_9_gram39_run0 : Option (Grid 12) := box10569_9_gram39_run0Rows.map Grid.ofRows
private theorem box10569_9_gram39_run0_eq : (box10569_9_gram38_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_9_gram39_run0 := by decide +kernel

private theorem box10569_9_gram39_run : box10569_9_gram38_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_9_gram39_run0 :=
  box10569_9_gram39_run0_eq

def box10569_9_gram39 : Tree 12 := .close 2 0x30414387
private theorem box10569_9_gram39_checked : box10569_9_gram39.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram39_run (by decide +kernel)

private def box10569_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram38_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_9_gram40_run0 : Option (Grid 12) := box10569_9_gram40_run0Rows.map Grid.ofRows
private theorem box10569_9_gram40_run0_eq : (box10569_9_gram38_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_9_gram40_run0 := by decide +kernel

private theorem box10569_9_gram40_run : box10569_9_gram38_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_9_gram40_run0 :=
  box10569_9_gram40_run0_eq

def box10569_9_gram40 : Tree 12 := .close 2 0x30414387
private theorem box10569_9_gram40_checked : box10569_9_gram40.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box10569_9_gram40_run (by decide +kernel)

def box10569_9_gram38 : Tree 12 := .split 0 0x0 7 8 (95219317373359) box10569_9_gram39 box10569_9_gram40
private theorem box10569_9_gram38_checked : box10569_9_gram38.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box10569_9_gram38_run box10569_9_gram38_left_eq box10569_9_gram38_right_eq box10569_9_gram39_checked box10569_9_gram40_checked

private def box10569_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram37_right.bind (run row10569Orientation.signs 21 0x20a8a0988296a2b5906292b1b2a182a082302130321086ba21ba60a8a2b5b2a5b1a586b4b1a4ba94b984))).map Grid.toRows)
private def box10569_9_gram41_run0 : Option (Grid 12) := box10569_9_gram41_run0Rows.map Grid.ofRows
private theorem box10569_9_gram41_run0_eq : (box10569_9_gram37_right.bind (run row10569Orientation.signs 21 0x20a8a0988296a2b5906292b1b2a182a082302130321086ba21ba60a8a2b5b2a5b1a586b4b1a4ba94b984)) = box10569_9_gram41_run0 := by decide +kernel

private theorem box10569_9_gram41_run : box10569_9_gram37_right.bind (run row10569Orientation.signs 21 0x20a8a0988296a2b5906292b1b2a182a082302130321086ba21ba60a8a2b5b2a5b1a586b4b1a4ba94b984) = box10569_9_gram41_run0 :=
  box10569_9_gram41_run0_eq

def box10569_9_gram41 : Tree 12 := .close 21 0x20a8a0988296a2b5906292b1b2a182a082302130321086ba21ba60a8a2b5b2a5b1a586b4b1a4ba94b984
private theorem box10569_9_gram41_checked : box10569_9_gram41.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box10569_9_gram41_run (by decide +kernel)

def box10569_9_gram37 : Tree 12 := .split 6 0xba8585bab198a89498748174 4 11 (-46206144489424) box10569_9_gram38 box10569_9_gram41
private theorem box10569_9_gram37_checked : box10569_9_gram37.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box10569_9_gram37_run box10569_9_gram37_left_eq box10569_9_gram37_right_eq box10569_9_gram38_checked box10569_9_gram41_checked

private def box10569_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram36_right.bind (run row10569Orientation.signs 31 0xa6506520a0b860a850a8b09880a6b0a5ba85a08590a4ba9450626052a04165a860a850a8b498a1747183a04186ba85b9ba94b9849874a17481747183a873))).map Grid.toRows)
private def box10569_9_gram42_run0 : Option (Grid 12) := box10569_9_gram42_run0Rows.map Grid.ofRows
private theorem box10569_9_gram42_run0_eq : (box10569_9_gram36_right.bind (run row10569Orientation.signs 31 0xa6506520a0b860a850a8b09880a6b0a5ba85a08590a4ba9450626052a04165a860a850a8b498a1747183a04186ba85b9ba94b9849874a17481747183a873)) = box10569_9_gram42_run0 := by decide +kernel

private theorem box10569_9_gram42_run : box10569_9_gram36_right.bind (run row10569Orientation.signs 31 0xa6506520a0b860a850a8b09880a6b0a5ba85a08590a4ba9450626052a04165a860a850a8b498a1747183a04186ba85b9ba94b9849874a17481747183a873) = box10569_9_gram42_run0 :=
  box10569_9_gram42_run0_eq

def box10569_9_gram42 : Tree 12 := .close 31 0xa6506520a0b860a850a8b09880a6b0a5ba85a08590a4ba9450626052a04165a860a850a8b498a1747183a04186ba85b9ba94b9849874a17481747183a873
private theorem box10569_9_gram42_checked : box10569_9_gram42.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box10569_9_gram42_run (by decide +kernel)

def box10569_9_gram36 : Tree 12 := .split 7 0x85baba85b2a698b4ba94b984b184 7 8 (108399205345055) box10569_9_gram37 box10569_9_gram42
private theorem box10569_9_gram36_checked : box10569_9_gram36.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram36_run box10569_9_gram36_left_eq box10569_9_gram36_right_eq box10569_9_gram37_checked box10569_9_gram42_checked

def box10569_9_gram16 : Tree 12 := .split 8 0x87a3431090a498748174403143804310 4 11 (-69094882116934) box10569_9_gram17 box10569_9_gram36
private theorem box10569_9_gram16_checked : box10569_9_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram16_run box10569_9_gram16_left_eq box10569_9_gram16_right_eq box10569_9_gram17_checked box10569_9_gram36_checked

def box10569_9_gram14 : Tree 12 := .split 8 0x40314310403143804310403143804031 7 8 (82039429401664) box10569_9_gram15 box10569_9_gram16
theorem box10569_9_gram14_checked : box10569_9_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram14_run box10569_9_gram14_left_eq box10569_9_gram14_right_eq box10569_9_gram15_checked box10569_9_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
