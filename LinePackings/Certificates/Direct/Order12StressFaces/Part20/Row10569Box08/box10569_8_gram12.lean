module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box08.Bounds

/-! # Gram checks for row 10569 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram0_right.bind (run row10569Orientation.signs 3 0x90a440314310))).map Grid.toRows)
private def box10569_8_gram12_run0 : Option (Grid 12) := box10569_8_gram12_run0Rows.map Grid.ofRows
private theorem box10569_8_gram12_run0_eq : (box10569_8_gram0_right.bind (run row10569Orientation.signs 3 0x90a440314310)) = box10569_8_gram12_run0 := by decide +kernel

private theorem box10569_8_gram12_run : box10569_8_gram0_right.bind (run row10569Orientation.signs 3 0x90a440314310) = box10569_8_gram12_run0 :=
  box10569_8_gram12_run0_eq

private def box10569_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram12_run0 0 0 7 8 (81579803604007) false).map Grid.toRows)
private def box10569_8_gram12_left : Option (Grid 12) := box10569_8_gram12_leftRows.map Grid.ofRows
private theorem box10569_8_gram12_left_eq : splitChild? row10569Orientation.signs box10569_8_gram12_run0 0 0 7 8 (81579803604007) false = box10569_8_gram12_left := by decide +kernel

private def box10569_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram12_run0 0 0 7 8 (81579803604007) true).map Grid.toRows)
private def box10569_8_gram12_right : Option (Grid 12) := box10569_8_gram12_rightRows.map Grid.ofRows
private theorem box10569_8_gram12_right_eq : splitChild? row10569Orientation.signs box10569_8_gram12_run0 0 0 7 8 (81579803604007) true = box10569_8_gram12_right := by decide +kernel

private def box10569_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173))).map Grid.toRows)
private def box10569_8_gram13_run0 : Option (Grid 12) := box10569_8_gram13_run0Rows.map Grid.ofRows
private theorem box10569_8_gram13_run0_eq : (box10569_8_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173)) = box10569_8_gram13_run0 := by decide +kernel

private theorem box10569_8_gram13_run : box10569_8_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173) = box10569_8_gram13_run0 :=
  box10569_8_gram13_run0_eq

def box10569_8_gram13 : Tree 12 := .close 4 0x3041438181748173
private theorem box10569_8_gram13_checked : box10569_8_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram13_run (by decide +kernel)

private def box10569_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram12_right.bind (run row10569Orientation.signs 2 0x98744310))).map Grid.toRows)
private def box10569_8_gram14_run0 : Option (Grid 12) := box10569_8_gram14_run0Rows.map Grid.ofRows
private theorem box10569_8_gram14_run0_eq : (box10569_8_gram12_right.bind (run row10569Orientation.signs 2 0x98744310)) = box10569_8_gram14_run0 := by decide +kernel

private theorem box10569_8_gram14_run : box10569_8_gram12_right.bind (run row10569Orientation.signs 2 0x98744310) = box10569_8_gram14_run0 :=
  box10569_8_gram14_run0_eq

private def box10569_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram14_run0 0 0 4 11 (-68451477373796) false).map Grid.toRows)
private def box10569_8_gram14_left : Option (Grid 12) := box10569_8_gram14_leftRows.map Grid.ofRows
private theorem box10569_8_gram14_left_eq : splitChild? row10569Orientation.signs box10569_8_gram14_run0 0 0 4 11 (-68451477373796) false = box10569_8_gram14_left := by decide +kernel

private def box10569_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram14_run0 0 0 4 11 (-68451477373796) true).map Grid.toRows)
private def box10569_8_gram14_right : Option (Grid 12) := box10569_8_gram14_rightRows.map Grid.ofRows
private theorem box10569_8_gram14_right_eq : splitChild? row10569Orientation.signs box10569_8_gram14_run0 0 0 4 11 (-68451477373796) true = box10569_8_gram14_right := by decide +kernel

private theorem box10569_8_gram15_run : box10569_8_gram14_left.bind (run row10569Orientation.signs 0 0x0) = box10569_8_gram14_left :=
  run_from_zero row10569Orientation.signs 0 box10569_8_gram14_left

private def box10569_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram14_left 0 0 7 8 (108742120813861) false).map Grid.toRows)
private def box10569_8_gram15_left : Option (Grid 12) := box10569_8_gram15_leftRows.map Grid.ofRows
private theorem box10569_8_gram15_left_eq : splitChild? row10569Orientation.signs box10569_8_gram14_left 0 0 7 8 (108742120813861) false = box10569_8_gram15_left := by decide +kernel

private def box10569_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram14_left 0 0 7 8 (108742120813861) true).map Grid.toRows)
private def box10569_8_gram15_right : Option (Grid 12) := box10569_8_gram15_rightRows.map Grid.ofRows
private theorem box10569_8_gram15_right_eq : splitChild? row10569Orientation.signs box10569_8_gram14_left 0 0 7 8 (108742120813861) true = box10569_8_gram15_right := by decide +kernel

private def box10569_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram15_left.bind (run row10569Orientation.signs 15 0x60a8b0739031b7a8b3a893a7a387ba94a894b984987498a7a87481747083))).map Grid.toRows)
private def box10569_8_gram16_run0 : Option (Grid 12) := box10569_8_gram16_run0Rows.map Grid.ofRows
private theorem box10569_8_gram16_run0_eq : (box10569_8_gram15_left.bind (run row10569Orientation.signs 15 0x60a8b0739031b7a8b3a893a7a387ba94a894b984987498a7a87481747083)) = box10569_8_gram16_run0 := by decide +kernel

private theorem box10569_8_gram16_run : box10569_8_gram15_left.bind (run row10569Orientation.signs 15 0x60a8b0739031b7a8b3a893a7a387ba94a894b984987498a7a87481747083) = box10569_8_gram16_run0 :=
  box10569_8_gram16_run0_eq

private def box10569_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram16_run0 0 0 4 11 (-91561698861648) false).map Grid.toRows)
private def box10569_8_gram16_left : Option (Grid 12) := box10569_8_gram16_leftRows.map Grid.ofRows
private theorem box10569_8_gram16_left_eq : splitChild? row10569Orientation.signs box10569_8_gram16_run0 0 0 4 11 (-91561698861648) false = box10569_8_gram16_left := by decide +kernel

private def box10569_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram16_run0 0 0 4 11 (-91561698861648) true).map Grid.toRows)
private def box10569_8_gram16_right : Option (Grid 12) := box10569_8_gram16_rightRows.map Grid.ofRows
private theorem box10569_8_gram16_right_eq : splitChild? row10569Orientation.signs box10569_8_gram16_run0 0 0 4 11 (-91561698861648) true = box10569_8_gram16_right := by decide +kernel

private def box10569_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram16_left.bind (run row10569Orientation.signs 18 0x40b8b09660b490a4b062b291403164b943b8b3a8b0a892b6b296b295ba94b984b184b174))).map Grid.toRows)
private def box10569_8_gram17_run0 : Option (Grid 12) := box10569_8_gram17_run0Rows.map Grid.ofRows
private theorem box10569_8_gram17_run0_eq : (box10569_8_gram16_left.bind (run row10569Orientation.signs 18 0x40b8b09660b490a4b062b291403164b943b8b3a8b0a892b6b296b295ba94b984b184b174)) = box10569_8_gram17_run0 := by decide +kernel

private theorem box10569_8_gram17_run : box10569_8_gram16_left.bind (run row10569Orientation.signs 18 0x40b8b09660b490a4b062b291403164b943b8b3a8b0a892b6b296b295ba94b984b184b174) = box10569_8_gram17_run0 :=
  box10569_8_gram17_run0_eq

def box10569_8_gram17 : Tree 12 := .close 18 0x40b8b09660b490a4b062b291403164b943b8b3a8b0a892b6b296b295ba94b984b184b174
private theorem box10569_8_gram17_checked : box10569_8_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram17_run (by decide +kernel)

private def box10569_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram16_right.bind (run row10569Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box10569_8_gram18_run0 : Option (Grid 12) := box10569_8_gram18_run0Rows.map Grid.ofRows
private theorem box10569_8_gram18_run0_eq : (box10569_8_gram16_right.bind (run row10569Orientation.signs 1 0x43b8)) = box10569_8_gram18_run0 := by decide +kernel

private theorem box10569_8_gram18_run : box10569_8_gram16_right.bind (run row10569Orientation.signs 1 0x43b8) = box10569_8_gram18_run0 :=
  box10569_8_gram18_run0_eq

private def box10569_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram18_run0 0 0 7 8 (95160962208934) false).map Grid.toRows)
private def box10569_8_gram18_left : Option (Grid 12) := box10569_8_gram18_leftRows.map Grid.ofRows
private theorem box10569_8_gram18_left_eq : splitChild? row10569Orientation.signs box10569_8_gram18_run0 0 0 7 8 (95160962208934) false = box10569_8_gram18_left := by decide +kernel

private def box10569_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram18_run0 0 0 7 8 (95160962208934) true).map Grid.toRows)
private def box10569_8_gram18_right : Option (Grid 12) := box10569_8_gram18_rightRows.map Grid.ofRows
private theorem box10569_8_gram18_right_eq : splitChild? row10569Orientation.signs box10569_8_gram18_run0 0 0 7 8 (95160962208934) true = box10569_8_gram18_right := by decide +kernel

private def box10569_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram18_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_8_gram19_run0 : Option (Grid 12) := box10569_8_gram19_run0Rows.map Grid.ofRows
private theorem box10569_8_gram19_run0_eq : (box10569_8_gram18_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_8_gram19_run0 := by decide +kernel

private theorem box10569_8_gram19_run : box10569_8_gram18_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_8_gram19_run0 :=
  box10569_8_gram19_run0_eq

def box10569_8_gram19 : Tree 12 := .close 2 0x30414387
private theorem box10569_8_gram19_checked : box10569_8_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram19_run (by decide +kernel)

private def box10569_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram18_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_8_gram20_run0 : Option (Grid 12) := box10569_8_gram20_run0Rows.map Grid.ofRows
private theorem box10569_8_gram20_run0_eq : (box10569_8_gram18_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_8_gram20_run0 := by decide +kernel

private theorem box10569_8_gram20_run : box10569_8_gram18_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_8_gram20_run0 :=
  box10569_8_gram20_run0_eq

def box10569_8_gram20 : Tree 12 := .close 2 0x30414387
private theorem box10569_8_gram20_checked : box10569_8_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box10569_8_gram20_run (by decide +kernel)

def box10569_8_gram18 : Tree 12 := .split 1 0x43b8 7 8 (95160962208934) box10569_8_gram19 box10569_8_gram20
private theorem box10569_8_gram18_checked : box10569_8_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram18_run box10569_8_gram18_left_eq box10569_8_gram18_right_eq box10569_8_gram19_checked box10569_8_gram20_checked

def box10569_8_gram16 : Tree 12 := .split 15 0x60a8b0739031b7a8b3a893a7a387ba94a894b984987498a7a87481747083 4 11 (-91561698861648) box10569_8_gram17 box10569_8_gram18
private theorem box10569_8_gram16_checked : box10569_8_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box10569_8_gram16_run box10569_8_gram16_left_eq box10569_8_gram16_right_eq box10569_8_gram17_checked box10569_8_gram18_checked

private def box10569_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram15_right.bind (run row10569Orientation.signs 32 0x87a380a37183a0414031a3974397b0a691a4b184a174817487a37183a041431093a870a860a893a7a397a874a174817487a380a37183403186a093a893a7a387a874817487a3a041a387a17487a37183a387817487a3a387b7849874a873))).map Grid.toRows)
private def box10569_8_gram21_run0 : Option (Grid 12) := box10569_8_gram21_run0Rows.map Grid.ofRows
private theorem box10569_8_gram21_run0_eq : (box10569_8_gram15_right.bind (run row10569Orientation.signs 32 0x87a380a37183a0414031a3974397b0a691a4b184a174817487a37183a041431093a870a860a893a7a397a874a174817487a380a37183403186a093a893a7a387a874817487a3a041a387a17487a37183a387817487a3a387b7849874a873)) = box10569_8_gram21_run0 := by decide +kernel

private def box10569_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram21_run0.bind (run row10569Orientation.signs 15 0x87a380a37183a0414031a3974397b0a691a4b184a174817487a37183a041))).map Grid.toRows)
private def box10569_8_gram21_run32 : Option (Grid 12) := box10569_8_gram21_run32Rows.map Grid.ofRows
private theorem box10569_8_gram21_run32_eq : (box10569_8_gram21_run0.bind (run row10569Orientation.signs 15 0x87a380a37183a0414031a3974397b0a691a4b184a174817487a37183a041)) = box10569_8_gram21_run32 := by decide +kernel

private theorem box10569_8_gram21_run : box10569_8_gram15_right.bind (run row10569Orientation.signs 47 0x87a380a37183a0414031a3974397b0a691a4b184a174817487a37183a041431093a870a860a893a7a397a874a174817487a380a37183403186a093a893a7a387a874817487a3a041a387a17487a37183a387817487a3a387b7849874a873) = box10569_8_gram21_run32 :=
  run_from_eq row10569Orientation.signs 32 15 0x87a380a37183a0414031a3974397b0a691a4b184a174817487a37183a041431093a870a860a893a7a397a874a174817487a380a37183403186a093a893a7a387a874817487a3a041a387a17487a37183a387817487a3a387b7849874a873 box10569_8_gram21_run0_eq (box10569_8_gram21_run32_eq)

private def box10569_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram21_run32 0 0 4 11 (-91561698861648) false).map Grid.toRows)
private def box10569_8_gram21_left : Option (Grid 12) := box10569_8_gram21_leftRows.map Grid.ofRows
private theorem box10569_8_gram21_left_eq : splitChild? row10569Orientation.signs box10569_8_gram21_run32 0 0 4 11 (-91561698861648) false = box10569_8_gram21_left := by decide +kernel

private def box10569_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram21_run32 0 0 4 11 (-91561698861648) true).map Grid.toRows)
private def box10569_8_gram21_right : Option (Grid 12) := box10569_8_gram21_rightRows.map Grid.ofRows
private theorem box10569_8_gram21_right_eq : splitChild? row10569Orientation.signs box10569_8_gram21_run32 0 0 4 11 (-91561698861648) true = box10569_8_gram21_right := by decide +kernel

private theorem box10569_8_gram22_run : box10569_8_gram21_left.bind (run row10569Orientation.signs 0 0x0) = box10569_8_gram21_left :=
  run_from_zero row10569Orientation.signs 0 box10569_8_gram21_left

private def box10569_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram21_left 0 0 4 11 (-103116809605574) false).map Grid.toRows)
private def box10569_8_gram22_left : Option (Grid 12) := box10569_8_gram22_leftRows.map Grid.ofRows
private theorem box10569_8_gram22_left_eq : splitChild? row10569Orientation.signs box10569_8_gram21_left 0 0 4 11 (-103116809605574) false = box10569_8_gram22_left := by decide +kernel

private def box10569_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram21_left 0 0 4 11 (-103116809605574) true).map Grid.toRows)
private def box10569_8_gram22_right : Option (Grid 12) := box10569_8_gram22_rightRows.map Grid.ofRows
private theorem box10569_8_gram22_right_eq : splitChild? row10569Orientation.signs box10569_8_gram21_left 0 0 4 11 (-103116809605574) true = box10569_8_gram22_right := by decide +kernel

private def box10569_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram22_left.bind (run row10569Orientation.signs 32 0xb084403192304310439790a4a04190314031431093a7a3974397a17471834031431093a893a7a3974397a874817498a387a34031431093a893a7a397439791a4a17480a37183a0414031431093a893a7a3974397a874a174817487a371834031431093a893a7a397a874817487a393a893a7a397a87487a393a893a7a397a87493a893a7))).map Grid.toRows)
private def box10569_8_gram23_run0 : Option (Grid 12) := box10569_8_gram23_run0Rows.map Grid.ofRows
private theorem box10569_8_gram23_run0_eq : (box10569_8_gram22_left.bind (run row10569Orientation.signs 32 0xb084403192304310439790a4a04190314031431093a7a3974397a17471834031431093a893a7a3974397a874817498a387a34031431093a893a7a397439791a4a17480a37183a0414031431093a893a7a3974397a874a174817487a371834031431093a893a7a397a874817487a393a893a7a397a87487a393a893a7a397a87493a893a7)) = box10569_8_gram23_run0 := by decide +kernel

private def box10569_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram23_run0.bind (run row10569Orientation.signs 32 0xb084403192304310439790a4a04190314031431093a7a3974397a17471834031431093a893a7a3974397a874817498a387a34031431093a893a7a397439791a4a17480a3))).map Grid.toRows)
private def box10569_8_gram23_run32 : Option (Grid 12) := box10569_8_gram23_run32Rows.map Grid.ofRows
private theorem box10569_8_gram23_run32_eq : (box10569_8_gram23_run0.bind (run row10569Orientation.signs 32 0xb084403192304310439790a4a04190314031431093a7a3974397a17471834031431093a893a7a3974397a874817498a387a34031431093a893a7a397439791a4a17480a3)) = box10569_8_gram23_run32 := by decide +kernel

private def box10569_8_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram23_run32.bind (run row10569Orientation.signs 2 0xb0844031))).map Grid.toRows)
private def box10569_8_gram23_run64 : Option (Grid 12) := box10569_8_gram23_run64Rows.map Grid.ofRows
private theorem box10569_8_gram23_run64_eq : (box10569_8_gram23_run32.bind (run row10569Orientation.signs 2 0xb0844031)) = box10569_8_gram23_run64 := by decide +kernel

private theorem box10569_8_gram23_run : box10569_8_gram22_left.bind (run row10569Orientation.signs 66 0xb084403192304310439790a4a04190314031431093a7a3974397a17471834031431093a893a7a3974397a874817498a387a34031431093a893a7a397439791a4a17480a37183a0414031431093a893a7a3974397a874a174817487a371834031431093a893a7a397a874817487a393a893a7a397a87487a393a893a7a397a87493a893a7) = box10569_8_gram23_run64 :=
  run_from_eq row10569Orientation.signs 32 34 0xb084403192304310439790a4a04190314031431093a7a3974397a17471834031431093a893a7a3974397a874817498a387a34031431093a893a7a397439791a4a17480a37183a0414031431093a893a7a3974397a874a174817487a371834031431093a893a7a397a874817487a393a893a7a397a87487a393a893a7a397a87493a893a7 box10569_8_gram23_run0_eq (run_from_eq row10569Orientation.signs 32 2 0xb084403192304310439790a4a04190314031431093a7a3974397a17471834031431093a893a7a3974397a874817498a387a34031431093a893a7a397439791a4a17480a3 box10569_8_gram23_run32_eq (box10569_8_gram23_run64_eq))

private def box10569_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram23_run64 0 0 7 8 (119247351577982) false).map Grid.toRows)
private def box10569_8_gram23_left : Option (Grid 12) := box10569_8_gram23_leftRows.map Grid.ofRows
private theorem box10569_8_gram23_left_eq : splitChild? row10569Orientation.signs box10569_8_gram23_run64 0 0 7 8 (119247351577982) false = box10569_8_gram23_left := by decide +kernel

private def box10569_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram23_run64 0 0 7 8 (119247351577982) true).map Grid.toRows)
private def box10569_8_gram23_right : Option (Grid 12) := box10569_8_gram23_rightRows.map Grid.ofRows
private theorem box10569_8_gram23_right_eq : splitChild? row10569Orientation.signs box10569_8_gram23_run64 0 0 7 8 (119247351577982) true = box10569_8_gram23_right := by decide +kernel

private def box10569_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram23_left.bind (run row10569Orientation.signs 4 0x40b8b096b9849874))).map Grid.toRows)
private def box10569_8_gram24_run0 : Option (Grid 12) := box10569_8_gram24_run0Rows.map Grid.ofRows
private theorem box10569_8_gram24_run0_eq : (box10569_8_gram23_left.bind (run row10569Orientation.signs 4 0x40b8b096b9849874)) = box10569_8_gram24_run0 := by decide +kernel

private theorem box10569_8_gram24_run : box10569_8_gram23_left.bind (run row10569Orientation.signs 4 0x40b8b096b9849874) = box10569_8_gram24_run0 :=
  box10569_8_gram24_run0_eq

def box10569_8_gram24 : Tree 12 := .close 4 0x40b8b096b9849874
private theorem box10569_8_gram24_checked : box10569_8_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram24_run (by decide +kernel)

private def box10569_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram23_right.bind (run row10569Orientation.signs 17 0xb92121b0b2902130321021b992b6b296b096b295b984b1849874817498a37183a873))).map Grid.toRows)
private def box10569_8_gram25_run0 : Option (Grid 12) := box10569_8_gram25_run0Rows.map Grid.ofRows
private theorem box10569_8_gram25_run0_eq : (box10569_8_gram23_right.bind (run row10569Orientation.signs 17 0xb92121b0b2902130321021b992b6b296b096b295b984b1849874817498a37183a873)) = box10569_8_gram25_run0 := by decide +kernel

private theorem box10569_8_gram25_run : box10569_8_gram23_right.bind (run row10569Orientation.signs 17 0xb92121b0b2902130321021b992b6b296b096b295b984b1849874817498a37183a873) = box10569_8_gram25_run0 :=
  box10569_8_gram25_run0_eq

def box10569_8_gram25 : Tree 12 := .close 17 0xb92121b0b2902130321021b992b6b296b096b295b984b1849874817498a37183a873
private theorem box10569_8_gram25_checked : box10569_8_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box10569_8_gram25_run (by decide +kernel)

def box10569_8_gram23 : Tree 12 := .split 66 0xb084403192304310439790a4a04190314031431093a7a3974397a17471834031431093a893a7a3974397a874817498a387a34031431093a893a7a397439791a4a17480a37183a0414031431093a893a7a3974397a874a174817487a371834031431093a893a7a397a874817487a393a893a7a397a87487a393a893a7a397a87493a893a7 7 8 (119247351577982) box10569_8_gram24 box10569_8_gram25
private theorem box10569_8_gram23_checked : box10569_8_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box10569_8_gram23_run box10569_8_gram23_left_eq box10569_8_gram23_right_eq box10569_8_gram24_checked box10569_8_gram25_checked

private def box10569_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram22_right.bind (run row10569Orientation.signs 32 0x92b12130b2959031329093a7a39790a492b1903140312130431093a893a7a3974397b184a874817498a387a3a04140313290431093a893a7a3974397718392b1903140312130431085ba93a8b184a874a174817487a3718393a7a3974397329093a893a7a39791a490a48174a041903140319230431093a893a7b2a6ba94b984a874a174903140314310))).map Grid.toRows)
private def box10569_8_gram26_run0 : Option (Grid 12) := box10569_8_gram26_run0Rows.map Grid.ofRows
private theorem box10569_8_gram26_run0_eq : (box10569_8_gram22_right.bind (run row10569Orientation.signs 32 0x92b12130b2959031329093a7a39790a492b1903140312130431093a893a7a3974397b184a874817498a387a3a04140313290431093a893a7a3974397718392b1903140312130431085ba93a8b184a874a174817487a3718393a7a3974397329093a893a7a39791a490a48174a041903140319230431093a893a7b2a6ba94b984a874a174903140314310)) = box10569_8_gram26_run0 := by decide +kernel

private def box10569_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram26_run0.bind (run row10569Orientation.signs 32 0x92b12130b2959031329093a7a39790a492b1903140312130431093a893a7a3974397b184a874817498a387a3a04140313290431093a893a7a3974397718392b1903140312130431085ba))).map Grid.toRows)
private def box10569_8_gram26_run32 : Option (Grid 12) := box10569_8_gram26_run32Rows.map Grid.ofRows
private theorem box10569_8_gram26_run32_eq : (box10569_8_gram26_run0.bind (run row10569Orientation.signs 32 0x92b12130b2959031329093a7a39790a492b1903140312130431093a893a7a3974397b184a874817498a387a3a04140313290431093a893a7a3974397718392b1903140312130431085ba)) = box10569_8_gram26_run32 := by decide +kernel

private def box10569_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram26_run32.bind (run row10569Orientation.signs 5 0x92b12130b29590313290))).map Grid.toRows)
private def box10569_8_gram26_run64 : Option (Grid 12) := box10569_8_gram26_run64Rows.map Grid.ofRows
private theorem box10569_8_gram26_run64_eq : (box10569_8_gram26_run32.bind (run row10569Orientation.signs 5 0x92b12130b29590313290)) = box10569_8_gram26_run64 := by decide +kernel

private theorem box10569_8_gram26_run : box10569_8_gram22_right.bind (run row10569Orientation.signs 69 0x92b12130b2959031329093a7a39790a492b1903140312130431093a893a7a3974397b184a874817498a387a3a04140313290431093a893a7a3974397718392b1903140312130431085ba93a8b184a874a174817487a3718393a7a3974397329093a893a7a39791a490a48174a041903140319230431093a893a7b2a6ba94b984a874a174903140314310) = box10569_8_gram26_run64 :=
  run_from_eq row10569Orientation.signs 32 37 0x92b12130b2959031329093a7a39790a492b1903140312130431093a893a7a3974397b184a874817498a387a3a04140313290431093a893a7a3974397718392b1903140312130431085ba93a8b184a874a174817487a3718393a7a3974397329093a893a7a39791a490a48174a041903140319230431093a893a7b2a6ba94b984a874a174903140314310 box10569_8_gram26_run0_eq (run_from_eq row10569Orientation.signs 32 5 0x92b12130b2959031329093a7a39790a492b1903140312130431093a893a7a3974397b184a874817498a387a3a04140313290431093a893a7a3974397718392b1903140312130431085ba box10569_8_gram26_run32_eq (box10569_8_gram26_run64_eq))

private def box10569_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram26_run64 0 0 7 8 (119247351577982) false).map Grid.toRows)
private def box10569_8_gram26_left : Option (Grid 12) := box10569_8_gram26_leftRows.map Grid.ofRows
private theorem box10569_8_gram26_left_eq : splitChild? row10569Orientation.signs box10569_8_gram26_run64 0 0 7 8 (119247351577982) false = box10569_8_gram26_left := by decide +kernel

private def box10569_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram26_run64 0 0 7 8 (119247351577982) true).map Grid.toRows)
private def box10569_8_gram26_right : Option (Grid 12) := box10569_8_gram26_rightRows.map Grid.ofRows
private theorem box10569_8_gram26_right_eq : splitChild? row10569Orientation.signs box10569_8_gram26_run64 0 0 7 8 (119247351577982) true = box10569_8_gram26_right := by decide +kernel

private def box10569_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram26_left.bind (run row10569Orientation.signs 6 0x21b992b6b296b295b9849874))).map Grid.toRows)
private def box10569_8_gram27_run0 : Option (Grid 12) := box10569_8_gram27_run0Rows.map Grid.ofRows
private theorem box10569_8_gram27_run0_eq : (box10569_8_gram26_left.bind (run row10569Orientation.signs 6 0x21b992b6b296b295b9849874)) = box10569_8_gram27_run0 := by decide +kernel

private theorem box10569_8_gram27_run : box10569_8_gram26_left.bind (run row10569Orientation.signs 6 0x21b992b6b296b295b9849874) = box10569_8_gram27_run0 :=
  box10569_8_gram27_run0_eq

def box10569_8_gram27 : Tree 12 := .close 6 0x21b992b6b296b295b9849874
private theorem box10569_8_gram27_checked : box10569_8_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram27_run (by decide +kernel)

private def box10569_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram26_right.bind (run row10569Orientation.signs 28 0xb296b2a3a25392b15391329053ba53b951b9b3a893a853a893a7a38792b6b296a2b5b29591a4ba94b984b1849874a174817498a37183a873))).map Grid.toRows)
private def box10569_8_gram28_run0 : Option (Grid 12) := box10569_8_gram28_run0Rows.map Grid.ofRows
private theorem box10569_8_gram28_run0_eq : (box10569_8_gram26_right.bind (run row10569Orientation.signs 28 0xb296b2a3a25392b15391329053ba53b951b9b3a893a853a893a7a38792b6b296a2b5b29591a4ba94b984b1849874a174817498a37183a873)) = box10569_8_gram28_run0 := by decide +kernel

private theorem box10569_8_gram28_run : box10569_8_gram26_right.bind (run row10569Orientation.signs 28 0xb296b2a3a25392b15391329053ba53b951b9b3a893a853a893a7a38792b6b296a2b5b29591a4ba94b984b1849874a174817498a37183a873) = box10569_8_gram28_run0 :=
  box10569_8_gram28_run0_eq

def box10569_8_gram28 : Tree 12 := .close 28 0xb296b2a3a25392b15391329053ba53b951b9b3a893a853a893a7a38792b6b296a2b5b29591a4ba94b984b1849874a174817498a37183a873
private theorem box10569_8_gram28_checked : box10569_8_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box10569_8_gram28_run (by decide +kernel)

def box10569_8_gram26 : Tree 12 := .split 69 0x92b12130b2959031329093a7a39790a492b1903140312130431093a893a7a3974397b184a874817498a387a3a04140313290431093a893a7a3974397718392b1903140312130431085ba93a8b184a874a174817487a3718393a7a3974397329093a893a7a39791a490a48174a041903140319230431093a893a7b2a6ba94b984a874a174903140314310 7 8 (119247351577982) box10569_8_gram27 box10569_8_gram28
private theorem box10569_8_gram26_checked : box10569_8_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram26_run box10569_8_gram26_left_eq box10569_8_gram26_right_eq box10569_8_gram27_checked box10569_8_gram28_checked

def box10569_8_gram22 : Tree 12 := .split 0 0x0 4 11 (-103116809605574) box10569_8_gram23 box10569_8_gram26
private theorem box10569_8_gram22_checked : box10569_8_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box10569_8_gram22_run box10569_8_gram22_left_eq box10569_8_gram22_right_eq box10569_8_gram23_checked box10569_8_gram26_checked

private def box10569_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram21_right.bind (run row10569Orientation.signs 32 0x93a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718392b1a041903140312130431093a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718390314031431093a893a7a3974397923093a893a7b2a651a4ba94b984a8748174b0747083b791903140314310))).map Grid.toRows)
private def box10569_8_gram29_run0 : Option (Grid 12) := box10569_8_gram29_run0Rows.map Grid.ofRows
private theorem box10569_8_gram29_run0_eq : (box10569_8_gram21_right.bind (run row10569Orientation.signs 32 0x93a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718392b1a041903140312130431093a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718390314031431093a893a7a3974397923093a893a7b2a651a4ba94b984a8748174b0747083b791903140314310)) = box10569_8_gram29_run0 := by decide +kernel

private def box10569_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram29_run0.bind (run row10569Orientation.signs 32 0x93a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718392b1a041903140312130431093a893a7a3974397b1a5b184a874a174817487a3718340313290431093a8))).map Grid.toRows)
private def box10569_8_gram29_run32 : Option (Grid 12) := box10569_8_gram29_run32Rows.map Grid.ofRows
private theorem box10569_8_gram29_run32_eq : (box10569_8_gram29_run0.bind (run row10569Orientation.signs 32 0x93a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718392b1a041903140312130431093a893a7a3974397b1a5b184a874a174817487a3718340313290431093a8)) = box10569_8_gram29_run32 := by decide +kernel

private def box10569_8_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram29_run32.bind (run row10569Orientation.signs 14 0x93a893a7a3974397b1a5b184a874a174817487a37183403132904310))).map Grid.toRows)
private def box10569_8_gram29_run64 : Option (Grid 12) := box10569_8_gram29_run64Rows.map Grid.ofRows
private theorem box10569_8_gram29_run64_eq : (box10569_8_gram29_run32.bind (run row10569Orientation.signs 14 0x93a893a7a3974397b1a5b184a874a174817487a37183403132904310)) = box10569_8_gram29_run64 := by decide +kernel

private theorem box10569_8_gram29_run : box10569_8_gram21_right.bind (run row10569Orientation.signs 78 0x93a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718392b1a041903140312130431093a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718390314031431093a893a7a3974397923093a893a7b2a651a4ba94b984a8748174b0747083b791903140314310) = box10569_8_gram29_run64 :=
  run_from_eq row10569Orientation.signs 32 46 0x93a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718392b1a041903140312130431093a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718390314031431093a893a7a3974397923093a893a7b2a651a4ba94b984a8748174b0747083b791903140314310 box10569_8_gram29_run0_eq (run_from_eq row10569Orientation.signs 32 14 0x93a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718392b1a041903140312130431093a893a7a3974397b1a5b184a874a174817487a3718340313290431093a8 box10569_8_gram29_run32_eq (box10569_8_gram29_run64_eq))

private def box10569_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram29_run64 0 0 4 11 (-80006588117722) false).map Grid.toRows)
private def box10569_8_gram29_left : Option (Grid 12) := box10569_8_gram29_leftRows.map Grid.ofRows
private theorem box10569_8_gram29_left_eq : splitChild? row10569Orientation.signs box10569_8_gram29_run64 0 0 4 11 (-80006588117722) false = box10569_8_gram29_left := by decide +kernel

private def box10569_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram29_run64 0 0 4 11 (-80006588117722) true).map Grid.toRows)
private def box10569_8_gram29_right : Option (Grid 12) := box10569_8_gram29_rightRows.map Grid.ofRows
private theorem box10569_8_gram29_right_eq : splitChild? row10569Orientation.signs box10569_8_gram29_run64 0 0 4 11 (-80006588117722) true = box10569_8_gram29_right := by decide +kernel

private def box10569_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram29_left.bind (run row10569Orientation.signs 15 0x2130a07492b13290823086ba85ba98b490a4ba94b18492b1903140312130))).map Grid.toRows)
private def box10569_8_gram30_run0 : Option (Grid 12) := box10569_8_gram30_run0Rows.map Grid.ofRows
private theorem box10569_8_gram30_run0_eq : (box10569_8_gram29_left.bind (run row10569Orientation.signs 15 0x2130a07492b13290823086ba85ba98b490a4ba94b18492b1903140312130)) = box10569_8_gram30_run0 := by decide +kernel

private theorem box10569_8_gram30_run : box10569_8_gram29_left.bind (run row10569Orientation.signs 15 0x2130a07492b13290823086ba85ba98b490a4ba94b18492b1903140312130) = box10569_8_gram30_run0 :=
  box10569_8_gram30_run0_eq

private def box10569_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram30_run0 0 0 7 8 (119247351577982) false).map Grid.toRows)
private def box10569_8_gram30_left : Option (Grid 12) := box10569_8_gram30_leftRows.map Grid.ofRows
private theorem box10569_8_gram30_left_eq : splitChild? row10569Orientation.signs box10569_8_gram30_run0 0 0 7 8 (119247351577982) false = box10569_8_gram30_left := by decide +kernel

private def box10569_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram30_run0 0 0 7 8 (119247351577982) true).map Grid.toRows)
private def box10569_8_gram30_right : Option (Grid 12) := box10569_8_gram30_rightRows.map Grid.ofRows
private theorem box10569_8_gram30_right_eq : splitChild? row10569Orientation.signs box10569_8_gram30_run0 0 0 7 8 (119247351577982) true = box10569_8_gram30_right := by decide +kernel

private def box10569_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram30_left.bind (run row10569Orientation.signs 13 0x321032ba21b9b3a8a38792b6b296a2b5b295ba94b984a8749874))).map Grid.toRows)
private def box10569_8_gram31_run0 : Option (Grid 12) := box10569_8_gram31_run0Rows.map Grid.ofRows
private theorem box10569_8_gram31_run0_eq : (box10569_8_gram30_left.bind (run row10569Orientation.signs 13 0x321032ba21b9b3a8a38792b6b296a2b5b295ba94b984a8749874)) = box10569_8_gram31_run0 := by decide +kernel

private theorem box10569_8_gram31_run : box10569_8_gram30_left.bind (run row10569Orientation.signs 13 0x321032ba21b9b3a8a38792b6b296a2b5b295ba94b984a8749874) = box10569_8_gram31_run0 :=
  box10569_8_gram31_run0_eq

def box10569_8_gram31 : Tree 12 := .close 13 0x321032ba21b9b3a8a38792b6b296a2b5b295ba94b984a8749874
private theorem box10569_8_gram31_checked : box10569_8_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram31_run (by decide +kernel)

private def box10569_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram30_right.bind (run row10569Orientation.signs 32 0x20a8a29892b682b6b296a2b5a0b580b4ba94b984b084987487a3b2a382a3a253b0625062605292b1b2a15391a0414031329086ba53ba65a8b3a893a853a860a850a8519893a7a3874387a2b5b1a591a4ba94b984b1849874a174817498a37183a873))).map Grid.toRows)
private def box10569_8_gram32_run0 : Option (Grid 12) := box10569_8_gram32_run0Rows.map Grid.ofRows
private theorem box10569_8_gram32_run0_eq : (box10569_8_gram30_right.bind (run row10569Orientation.signs 32 0x20a8a29892b682b6b296a2b5a0b580b4ba94b984b084987487a3b2a382a3a253b0625062605292b1b2a15391a0414031329086ba53ba65a8b3a893a853a860a850a8519893a7a3874387a2b5b1a591a4ba94b984b1849874a174817498a37183a873)) = box10569_8_gram32_run0 := by decide +kernel

private def box10569_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram32_run0.bind (run row10569Orientation.signs 17 0x20a8a29892b682b6b296a2b5a0b580b4ba94b984b084987487a3b2a382a3a253b062))).map Grid.toRows)
private def box10569_8_gram32_run32 : Option (Grid 12) := box10569_8_gram32_run32Rows.map Grid.ofRows
private theorem box10569_8_gram32_run32_eq : (box10569_8_gram32_run0.bind (run row10569Orientation.signs 17 0x20a8a29892b682b6b296a2b5a0b580b4ba94b984b084987487a3b2a382a3a253b062)) = box10569_8_gram32_run32 := by decide +kernel

private theorem box10569_8_gram32_run : box10569_8_gram30_right.bind (run row10569Orientation.signs 49 0x20a8a29892b682b6b296a2b5a0b580b4ba94b984b084987487a3b2a382a3a253b0625062605292b1b2a15391a0414031329086ba53ba65a8b3a893a853a860a850a8519893a7a3874387a2b5b1a591a4ba94b984b1849874a174817498a37183a873) = box10569_8_gram32_run32 :=
  run_from_eq row10569Orientation.signs 32 17 0x20a8a29892b682b6b296a2b5a0b580b4ba94b984b084987487a3b2a382a3a253b0625062605292b1b2a15391a0414031329086ba53ba65a8b3a893a853a860a850a8519893a7a3874387a2b5b1a591a4ba94b984b1849874a174817498a37183a873 box10569_8_gram32_run0_eq (box10569_8_gram32_run32_eq)

def box10569_8_gram32 : Tree 12 := .close 49 0x20a8a29892b682b6b296a2b5a0b580b4ba94b984b084987487a3b2a382a3a253b0625062605292b1b2a15391a0414031329086ba53ba65a8b3a893a853a860a850a8519893a7a3874387a2b5b1a591a4ba94b984b1849874a174817498a37183a873
private theorem box10569_8_gram32_checked : box10569_8_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box10569_8_gram32_run (by decide +kernel)

def box10569_8_gram30 : Tree 12 := .split 15 0x2130a07492b13290823086ba85ba98b490a4ba94b18492b1903140312130 7 8 (119247351577982) box10569_8_gram31 box10569_8_gram32
private theorem box10569_8_gram30_checked : box10569_8_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box10569_8_gram30_run box10569_8_gram30_left_eq box10569_8_gram30_right_eq box10569_8_gram31_checked box10569_8_gram32_checked

private def box10569_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram29_right.bind (run row10569Orientation.signs 32 0xa2b0b2a0a260ba4040b860a8a0b5b0a5a2855062605282a0823065a860a850a8a2b582b5a07480a37083a04140313290431086ba85ba93a8a3974397b2a690a4ba94b984b084a874a17487a3718392b1a0419031403121304310))).map Grid.toRows)
private def box10569_8_gram33_run0 : Option (Grid 12) := box10569_8_gram33_run0Rows.map Grid.ofRows
private theorem box10569_8_gram33_run0_eq : (box10569_8_gram29_right.bind (run row10569Orientation.signs 32 0xa2b0b2a0a260ba4040b860a8a0b5b0a5a2855062605282a0823065a860a850a8a2b582b5a07480a37083a04140313290431086ba85ba93a8a3974397b2a690a4ba94b984b084a874a17487a3718392b1a0419031403121304310)) = box10569_8_gram33_run0 := by decide +kernel

private def box10569_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram33_run0.bind (run row10569Orientation.signs 13 0xa2b0b2a0a260ba4040b860a8a0b5b0a5a2855062605282a08230))).map Grid.toRows)
private def box10569_8_gram33_run32 : Option (Grid 12) := box10569_8_gram33_run32Rows.map Grid.ofRows
private theorem box10569_8_gram33_run32_eq : (box10569_8_gram33_run0.bind (run row10569Orientation.signs 13 0xa2b0b2a0a260ba4040b860a8a0b5b0a5a2855062605282a08230)) = box10569_8_gram33_run32 := by decide +kernel

private theorem box10569_8_gram33_run : box10569_8_gram29_right.bind (run row10569Orientation.signs 45 0xa2b0b2a0a260ba4040b860a8a0b5b0a5a2855062605282a0823065a860a850a8a2b582b5a07480a37083a04140313290431086ba85ba93a8a3974397b2a690a4ba94b984b084a874a17487a3718392b1a0419031403121304310) = box10569_8_gram33_run32 :=
  run_from_eq row10569Orientation.signs 32 13 0xa2b0b2a0a260ba4040b860a8a0b5b0a5a2855062605282a0823065a860a850a8a2b582b5a07480a37083a04140313290431086ba85ba93a8a3974397b2a690a4ba94b984b084a874a17487a3718392b1a0419031403121304310 box10569_8_gram33_run0_eq (box10569_8_gram33_run32_eq)

def box10569_8_gram33 : Tree 12 := .close 45 0xa2b0b2a0a260ba4040b860a8a0b5b0a5a2855062605282a0823065a860a850a8a2b582b5a07480a37083a04140313290431086ba85ba93a8a3974397b2a690a4ba94b984b084a874a17487a3718392b1a0419031403121304310
private theorem box10569_8_gram33_checked : box10569_8_gram33.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box10569_8_gram33_run (by decide +kernel)

def box10569_8_gram29 : Tree 12 := .split 78 0x93a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718392b1a041903140312130431093a893a7a3974397b1a5b184a874a174817487a3718340313290431093a893a7a397439791a490a4a874a174817487a3718390314031431093a893a7a3974397923093a893a7b2a651a4ba94b984a8748174b0747083b791903140314310 4 11 (-80006588117722) box10569_8_gram30 box10569_8_gram33
private theorem box10569_8_gram29_checked : box10569_8_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram29_run box10569_8_gram29_left_eq box10569_8_gram29_right_eq box10569_8_gram30_checked box10569_8_gram33_checked

def box10569_8_gram21 : Tree 12 := .split 47 0x87a380a37183a0414031a3974397b0a691a4b184a174817487a37183a041431093a870a860a893a7a397a874a174817487a380a37183403186a093a893a7a387a874817487a3a041a387a17487a37183a387817487a3a387b7849874a873 4 11 (-91561698861648) box10569_8_gram22 box10569_8_gram29
private theorem box10569_8_gram21_checked : box10569_8_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram21_run box10569_8_gram21_left_eq box10569_8_gram21_right_eq box10569_8_gram22_checked box10569_8_gram29_checked

def box10569_8_gram15 : Tree 12 := .split 0 0x0 7 8 (108742120813861) box10569_8_gram16 box10569_8_gram21
private theorem box10569_8_gram15_checked : box10569_8_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box10569_8_gram15_run box10569_8_gram15_left_eq box10569_8_gram15_right_eq box10569_8_gram16_checked box10569_8_gram21_checked

private def box10569_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram14_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184))).map Grid.toRows)
private def box10569_8_gram34_run0 : Option (Grid 12) := box10569_8_gram34_run0Rows.map Grid.ofRows
private theorem box10569_8_gram34_run0_eq : (box10569_8_gram14_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184)) = box10569_8_gram34_run0 := by decide +kernel

private theorem box10569_8_gram34_run : box10569_8_gram14_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184) = box10569_8_gram34_run0 :=
  box10569_8_gram34_run0_eq

private def box10569_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram34_run0 0 0 7 8 (108386356966106) false).map Grid.toRows)
private def box10569_8_gram34_left : Option (Grid 12) := box10569_8_gram34_leftRows.map Grid.ofRows
private theorem box10569_8_gram34_left_eq : splitChild? row10569Orientation.signs box10569_8_gram34_run0 0 0 7 8 (108386356966106) false = box10569_8_gram34_left := by decide +kernel

private def box10569_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram34_run0 0 0 7 8 (108386356966106) true).map Grid.toRows)
private def box10569_8_gram34_right : Option (Grid 12) := box10569_8_gram34_rightRows.map Grid.ofRows
private theorem box10569_8_gram34_right_eq : splitChild? row10569Orientation.signs box10569_8_gram34_run0 0 0 7 8 (108386356966106) true = box10569_8_gram34_right := by decide +kernel

private def box10569_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram34_left.bind (run row10569Orientation.signs 6 0xba85b198a387a87498748174))).map Grid.toRows)
private def box10569_8_gram35_run0 : Option (Grid 12) := box10569_8_gram35_run0Rows.map Grid.ofRows
private theorem box10569_8_gram35_run0_eq : (box10569_8_gram34_left.bind (run row10569Orientation.signs 6 0xba85b198a387a87498748174)) = box10569_8_gram35_run0 := by decide +kernel

private theorem box10569_8_gram35_run : box10569_8_gram34_left.bind (run row10569Orientation.signs 6 0xba85b198a387a87498748174) = box10569_8_gram35_run0 :=
  box10569_8_gram35_run0_eq

private def box10569_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram35_run0 0 0 4 11 (-45341255885944) false).map Grid.toRows)
private def box10569_8_gram35_left : Option (Grid 12) := box10569_8_gram35_leftRows.map Grid.ofRows
private theorem box10569_8_gram35_left_eq : splitChild? row10569Orientation.signs box10569_8_gram35_run0 0 0 4 11 (-45341255885944) false = box10569_8_gram35_left := by decide +kernel

private def box10569_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram35_run0 0 0 4 11 (-45341255885944) true).map Grid.toRows)
private def box10569_8_gram35_right : Option (Grid 12) := box10569_8_gram35_rightRows.map Grid.ofRows
private theorem box10569_8_gram35_right_eq : splitChild? row10569Orientation.signs box10569_8_gram35_run0 0 0 4 11 (-45341255885944) true = box10569_8_gram35_right := by decide +kernel

private def box10569_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram35_left.bind (run row10569Orientation.signs 2 0x43b8b3a8))).map Grid.toRows)
private def box10569_8_gram36_run0 : Option (Grid 12) := box10569_8_gram36_run0Rows.map Grid.ofRows
private theorem box10569_8_gram36_run0_eq : (box10569_8_gram35_left.bind (run row10569Orientation.signs 2 0x43b8b3a8)) = box10569_8_gram36_run0 := by decide +kernel

private theorem box10569_8_gram36_run : box10569_8_gram35_left.bind (run row10569Orientation.signs 2 0x43b8b3a8) = box10569_8_gram36_run0 :=
  box10569_8_gram36_run0_eq

private def box10569_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram36_run0 0 0 7 8 (94983080285056) false).map Grid.toRows)
private def box10569_8_gram36_left : Option (Grid 12) := box10569_8_gram36_leftRows.map Grid.ofRows
private theorem box10569_8_gram36_left_eq : splitChild? row10569Orientation.signs box10569_8_gram36_run0 0 0 7 8 (94983080285056) false = box10569_8_gram36_left := by decide +kernel

private def box10569_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram36_run0 0 0 7 8 (94983080285056) true).map Grid.toRows)
private def box10569_8_gram36_right : Option (Grid 12) := box10569_8_gram36_rightRows.map Grid.ofRows
private theorem box10569_8_gram36_right_eq : splitChild? row10569Orientation.signs box10569_8_gram36_run0 0 0 7 8 (94983080285056) true = box10569_8_gram36_right := by decide +kernel

private def box10569_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram36_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_8_gram37_run0 : Option (Grid 12) := box10569_8_gram37_run0Rows.map Grid.ofRows
private theorem box10569_8_gram37_run0_eq : (box10569_8_gram36_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_8_gram37_run0 := by decide +kernel

private theorem box10569_8_gram37_run : box10569_8_gram36_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_8_gram37_run0 :=
  box10569_8_gram37_run0_eq

def box10569_8_gram37 : Tree 12 := .close 2 0x30414387
private theorem box10569_8_gram37_checked : box10569_8_gram37.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram37_run (by decide +kernel)

private def box10569_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram36_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_8_gram38_run0 : Option (Grid 12) := box10569_8_gram38_run0Rows.map Grid.ofRows
private theorem box10569_8_gram38_run0_eq : (box10569_8_gram36_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_8_gram38_run0 := by decide +kernel

private theorem box10569_8_gram38_run : box10569_8_gram36_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_8_gram38_run0 :=
  box10569_8_gram38_run0_eq

def box10569_8_gram38 : Tree 12 := .close 2 0x30414387
private theorem box10569_8_gram38_checked : box10569_8_gram38.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box10569_8_gram38_run (by decide +kernel)

def box10569_8_gram36 : Tree 12 := .split 2 0x43b8b3a8 7 8 (94983080285056) box10569_8_gram37 box10569_8_gram38
private theorem box10569_8_gram36_checked : box10569_8_gram36.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box10569_8_gram36_run box10569_8_gram36_left_eq box10569_8_gram36_right_eq box10569_8_gram37_checked box10569_8_gram38_checked

private def box10569_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram35_right.bind (run row10569Orientation.signs 20 0x20a8a0988296a2b5906292b1b29182302130321086ba21ba60a8b2a6a2b5b2a5b1a5b1a4ba94b984))).map Grid.toRows)
private def box10569_8_gram39_run0 : Option (Grid 12) := box10569_8_gram39_run0Rows.map Grid.ofRows
private theorem box10569_8_gram39_run0_eq : (box10569_8_gram35_right.bind (run row10569Orientation.signs 20 0x20a8a0988296a2b5906292b1b29182302130321086ba21ba60a8b2a6a2b5b2a5b1a5b1a4ba94b984)) = box10569_8_gram39_run0 := by decide +kernel

private theorem box10569_8_gram39_run : box10569_8_gram35_right.bind (run row10569Orientation.signs 20 0x20a8a0988296a2b5906292b1b29182302130321086ba21ba60a8b2a6a2b5b2a5b1a5b1a4ba94b984) = box10569_8_gram39_run0 :=
  box10569_8_gram39_run0_eq

def box10569_8_gram39 : Tree 12 := .close 20 0x20a8a0988296a2b5906292b1b29182302130321086ba21ba60a8b2a6a2b5b2a5b1a5b1a4ba94b984
private theorem box10569_8_gram39_checked : box10569_8_gram39.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box10569_8_gram39_run (by decide +kernel)

def box10569_8_gram35 : Tree 12 := .split 6 0xba85b198a387a87498748174 4 11 (-45341255885944) box10569_8_gram36 box10569_8_gram39
private theorem box10569_8_gram35_checked : box10569_8_gram35.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box10569_8_gram35_run box10569_8_gram35_left_eq box10569_8_gram35_right_eq box10569_8_gram36_checked box10569_8_gram39_checked

private def box10569_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram34_right.bind (run row10569Orientation.signs 21 0xa650652060a850a8a08550626052a04165a860a850a8a174718386ba85b9ba94b9849874817487a3a873))).map Grid.toRows)
private def box10569_8_gram40_run0 : Option (Grid 12) := box10569_8_gram40_run0Rows.map Grid.ofRows
private theorem box10569_8_gram40_run0_eq : (box10569_8_gram34_right.bind (run row10569Orientation.signs 21 0xa650652060a850a8a08550626052a04165a860a850a8a174718386ba85b9ba94b9849874817487a3a873)) = box10569_8_gram40_run0 := by decide +kernel

private theorem box10569_8_gram40_run : box10569_8_gram34_right.bind (run row10569Orientation.signs 21 0xa650652060a850a8a08550626052a04165a860a850a8a174718386ba85b9ba94b9849874817487a3a873) = box10569_8_gram40_run0 :=
  box10569_8_gram40_run0_eq

def box10569_8_gram40 : Tree 12 := .close 21 0xa650652060a850a8a08550626052a04165a860a850a8a174718386ba85b9ba94b9849874817487a3a873
private theorem box10569_8_gram40_checked : box10569_8_gram40.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box10569_8_gram40_run (by decide +kernel)

def box10569_8_gram34 : Tree 12 := .split 7 0x85baba85b2a698b4ba94b984b184 7 8 (108386356966106) box10569_8_gram35 box10569_8_gram40
private theorem box10569_8_gram34_checked : box10569_8_gram34.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram34_run box10569_8_gram34_left_eq box10569_8_gram34_right_eq box10569_8_gram35_checked box10569_8_gram40_checked

def box10569_8_gram14 : Tree 12 := .split 2 0x98744310 4 11 (-68451477373796) box10569_8_gram15 box10569_8_gram34
private theorem box10569_8_gram14_checked : box10569_8_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram14_run box10569_8_gram14_left_eq box10569_8_gram14_right_eq box10569_8_gram15_checked box10569_8_gram34_checked

def box10569_8_gram12 : Tree 12 := .split 3 0x90a440314310 7 8 (81579803604007) box10569_8_gram13 box10569_8_gram14
theorem box10569_8_gram12_checked : box10569_8_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram12_run box10569_8_gram12_left_eq box10569_8_gram12_right_eq box10569_8_gram13_checked box10569_8_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
