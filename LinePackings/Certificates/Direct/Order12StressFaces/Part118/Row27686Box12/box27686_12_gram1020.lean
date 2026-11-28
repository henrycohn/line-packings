module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram1020_run : box27686_12_gram1019_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1019_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1019_left

private def box27686_12_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1019_left 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram1020_left : Option (Grid 12) := box27686_12_gram1020_leftRows.map Grid.ofRows
private theorem box27686_12_gram1020_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1019_left 0 0 1 7 (-89861023753828) false = box27686_12_gram1020_left := by decide +kernel

private def box27686_12_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1019_left 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram1020_right : Option (Grid 12) := box27686_12_gram1020_rightRows.map Grid.ofRows
private theorem box27686_12_gram1020_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1019_left 0 0 1 7 (-89861023753828) true = box27686_12_gram1020_right := by decide +kernel

private def box27686_12_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1020_left.bind (run row27686Orientation.signs 6 0xa9745073a471437175317031))).map Grid.toRows)
private def box27686_12_gram1021_run0 : Option (Grid 12) := box27686_12_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1021_run0_eq : (box27686_12_gram1020_left.bind (run row27686Orientation.signs 6 0xa9745073a471437175317031)) = box27686_12_gram1021_run0 := by decide +kernel

private theorem box27686_12_gram1021_run : box27686_12_gram1020_left.bind (run row27686Orientation.signs 6 0xa9745073a471437175317031) = box27686_12_gram1021_run0 :=
  box27686_12_gram1021_run0_eq

private def box27686_12_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1021_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram1021_left : Option (Grid 12) := box27686_12_gram1021_leftRows.map Grid.ofRows
private theorem box27686_12_gram1021_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1021_run0 0 0 1 10 (136392300865726) false = box27686_12_gram1021_left := by decide +kernel

private def box27686_12_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1021_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram1021_right : Option (Grid 12) := box27686_12_gram1021_rightRows.map Grid.ofRows
private theorem box27686_12_gram1021_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1021_run0 0 0 1 10 (136392300865726) true = box27686_12_gram1021_right := by decide +kernel

private def box27686_12_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1021_left.bind (run row27686Orientation.signs 9 0xa983a34140314351a37575a154a1a471a051))).map Grid.toRows)
private def box27686_12_gram1022_run0 : Option (Grid 12) := box27686_12_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1022_run0_eq : (box27686_12_gram1021_left.bind (run row27686Orientation.signs 9 0xa983a34140314351a37575a154a1a471a051)) = box27686_12_gram1022_run0 := by decide +kernel

private theorem box27686_12_gram1022_run : box27686_12_gram1021_left.bind (run row27686Orientation.signs 9 0xa983a34140314351a37575a154a1a471a051) = box27686_12_gram1022_run0 :=
  box27686_12_gram1022_run0_eq

private def box27686_12_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1022_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram1022_left : Option (Grid 12) := box27686_12_gram1022_leftRows.map Grid.ofRows
private theorem box27686_12_gram1022_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1022_run0 0 0 3 7 (74256626509560) false = box27686_12_gram1022_left := by decide +kernel

private def box27686_12_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1022_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram1022_right : Option (Grid 12) := box27686_12_gram1022_rightRows.map Grid.ofRows
private theorem box27686_12_gram1022_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1022_run0 0 0 3 7 (74256626509560) true = box27686_12_gram1022_right := by decide +kernel

private def box27686_12_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1022_left.bind (run row27686Orientation.signs 32 0xa980a94080a990a8a084807387a084a0a4908490a980a940984090a8a084807387a084a08490807398a087a0a983807387a084a0a9409830807387a0a375a07380737031))).map Grid.toRows)
private def box27686_12_gram1023_run0 : Option (Grid 12) := box27686_12_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1023_run0_eq : (box27686_12_gram1022_left.bind (run row27686Orientation.signs 32 0xa980a94080a990a8a084807387a084a0a4908490a980a940984090a8a084807387a084a08490807398a087a0a983807387a084a0a9409830807387a0a375a07380737031)) = box27686_12_gram1023_run0 := by decide +kernel

private def box27686_12_gram1023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1023_run0.bind (run row27686Orientation.signs 2 0xa980a940))).map Grid.toRows)
private def box27686_12_gram1023_run32 : Option (Grid 12) := box27686_12_gram1023_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1023_run32_eq : (box27686_12_gram1023_run0.bind (run row27686Orientation.signs 2 0xa980a940)) = box27686_12_gram1023_run32 := by decide +kernel

private theorem box27686_12_gram1023_run : box27686_12_gram1022_left.bind (run row27686Orientation.signs 34 0xa980a94080a990a8a084807387a084a0a4908490a980a940984090a8a084807387a084a08490807398a087a0a983807387a084a0a9409830807387a0a375a07380737031) = box27686_12_gram1023_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa980a94080a990a8a084807387a084a0a4908490a980a940984090a8a084807387a084a08490807398a087a0a983807387a084a0a9409830807387a0a375a07380737031 box27686_12_gram1023_run0_eq (box27686_12_gram1023_run32_eq)

def box27686_12_gram1023 : Tree 12 := .close 34 0xa980a94080a990a8a084807387a084a0a4908490a980a940984090a8a084807387a084a08490807398a087a0a983807387a084a0a9409830807387a0a375a07380737031
private theorem box27686_12_gram1023_checked : box27686_12_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1022_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1023_run (by decide +kernel)

private def box27686_12_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1022_right.bind (run row27686Orientation.signs 18 0x817487a38493437198a084a0a940984084a771a5a3758493a07380735371873175317031))).map Grid.toRows)
private def box27686_12_gram1024_run0 : Option (Grid 12) := box27686_12_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1024_run0_eq : (box27686_12_gram1022_right.bind (run row27686Orientation.signs 18 0x817487a38493437198a084a0a940984084a771a5a3758493a07380735371873175317031)) = box27686_12_gram1024_run0 := by decide +kernel

private theorem box27686_12_gram1024_run : box27686_12_gram1022_right.bind (run row27686Orientation.signs 18 0x817487a38493437198a084a0a940984084a771a5a3758493a07380735371873175317031) = box27686_12_gram1024_run0 :=
  box27686_12_gram1024_run0_eq

def box27686_12_gram1024 : Tree 12 := .close 18 0x817487a38493437198a084a0a940984084a771a5a3758493a07380735371873175317031
private theorem box27686_12_gram1024_checked : box27686_12_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1022_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1024_run (by decide +kernel)

def box27686_12_gram1022 : Tree 12 := .split 9 0xa983a34140314351a37575a154a1a471a051 3 7 (74256626509560) box27686_12_gram1023 box27686_12_gram1024
private theorem box27686_12_gram1022_checked : box27686_12_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1021_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1022_run box27686_12_gram1022_left_eq box27686_12_gram1022_right_eq box27686_12_gram1023_checked box27686_12_gram1024_checked

private def box27686_12_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1021_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5))).map Grid.toRows)
private def box27686_12_gram1025_run0 : Option (Grid 12) := box27686_12_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1025_run0_eq : (box27686_12_gram1021_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5)) = box27686_12_gram1025_run0 := by decide +kernel

private theorem box27686_12_gram1025_run : box27686_12_gram1021_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5) = box27686_12_gram1025_run0 :=
  box27686_12_gram1025_run0_eq

def box27686_12_gram1025 : Tree 12 := .close 4 0xa17575a1753171a5
private theorem box27686_12_gram1025_checked : box27686_12_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1021_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1025_run (by decide +kernel)

def box27686_12_gram1021 : Tree 12 := .split 6 0xa9745073a471437175317031 1 10 (136392300865726) box27686_12_gram1022 box27686_12_gram1025
private theorem box27686_12_gram1021_checked : box27686_12_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1020_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1021_run box27686_12_gram1021_left_eq box27686_12_gram1021_right_eq box27686_12_gram1022_checked box27686_12_gram1025_checked

private def box27686_12_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1020_right.bind (run row27686Orientation.signs 6 0x4351a941a471547197317031))).map Grid.toRows)
private def box27686_12_gram1026_run0 : Option (Grid 12) := box27686_12_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1026_run0_eq : (box27686_12_gram1020_right.bind (run row27686Orientation.signs 6 0x4351a941a471547197317031)) = box27686_12_gram1026_run0 := by decide +kernel

private theorem box27686_12_gram1026_run : box27686_12_gram1020_right.bind (run row27686Orientation.signs 6 0x4351a941a471547197317031) = box27686_12_gram1026_run0 :=
  box27686_12_gram1026_run0_eq

private def box27686_12_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1026_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram1026_left : Option (Grid 12) := box27686_12_gram1026_leftRows.map Grid.ofRows
private theorem box27686_12_gram1026_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1026_run0 0 0 1 10 (136392300865726) false = box27686_12_gram1026_left := by decide +kernel

private def box27686_12_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1026_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram1026_right : Option (Grid 12) := box27686_12_gram1026_rightRows.map Grid.ofRows
private theorem box27686_12_gram1026_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1026_run0 0 0 1 10 (136392300865726) true = box27686_12_gram1026_right := by decide +kernel

private def box27686_12_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1026_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_12_gram1027_run0 : Option (Grid 12) := box27686_12_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1027_run0_eq : (box27686_12_gram1026_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_12_gram1027_run0 := by decide +kernel

private theorem box27686_12_gram1027_run : box27686_12_gram1026_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_12_gram1027_run0 :=
  box27686_12_gram1027_run0_eq

private def box27686_12_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1027_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram1027_left : Option (Grid 12) := box27686_12_gram1027_leftRows.map Grid.ofRows
private theorem box27686_12_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1027_run0 0 0 3 7 (74256626509560) false = box27686_12_gram1027_left := by decide +kernel

private def box27686_12_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1027_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram1027_right : Option (Grid 12) := box27686_12_gram1027_rightRows.map Grid.ofRows
private theorem box27686_12_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1027_run0 0 0 3 7 (74256626509560) true = box27686_12_gram1027_right := by decide +kernel

private def box27686_12_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1027_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_12_gram1028_run0 : Option (Grid 12) := box27686_12_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1028_run0_eq : (box27686_12_gram1027_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_12_gram1028_run0 := by decide +kernel

private theorem box27686_12_gram1028_run : box27686_12_gram1027_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_12_gram1028_run0 :=
  box27686_12_gram1028_run0_eq

private def box27686_12_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1028_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram1028_left : Option (Grid 12) := box27686_12_gram1028_leftRows.map Grid.ofRows
private theorem box27686_12_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1028_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram1028_left := by decide +kernel

private def box27686_12_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1028_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram1028_right : Option (Grid 12) := box27686_12_gram1028_rightRows.map Grid.ofRows
private theorem box27686_12_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1028_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram1028_right := by decide +kernel

private def box27686_12_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1028_left.bind (run row27686Orientation.signs 32 0xa19791a4a1949174a9839783917387a1a490a39898a38193a9839783a34198a0a490a94097408740a08487a38493a98380739871a341403184a0974084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1029_run0 : Option (Grid 12) := box27686_12_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1029_run0_eq : (box27686_12_gram1028_left.bind (run row27686Orientation.signs 32 0xa19791a4a1949174a9839783917387a1a490a39898a38193a9839783a34198a0a490a94097408740a08487a38493a98380739871a341403184a0974084a787a380a3a0739143a471a37143717031)) = box27686_12_gram1029_run0 := by decide +kernel

private def box27686_12_gram1029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1029_run0.bind (run row27686Orientation.signs 7 0xa19791a4a1949174a98397839173))).map Grid.toRows)
private def box27686_12_gram1029_run32 : Option (Grid 12) := box27686_12_gram1029_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1029_run32_eq : (box27686_12_gram1029_run0.bind (run row27686Orientation.signs 7 0xa19791a4a1949174a98397839173)) = box27686_12_gram1029_run32 := by decide +kernel

private theorem box27686_12_gram1029_run : box27686_12_gram1028_left.bind (run row27686Orientation.signs 39 0xa19791a4a1949174a9839783917387a1a490a39898a38193a9839783a34198a0a490a94097408740a08487a38493a98380739871a341403184a0974084a787a380a3a0739143a471a37143717031) = box27686_12_gram1029_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa19791a4a1949174a9839783917387a1a490a39898a38193a9839783a34198a0a490a94097408740a08487a38493a98380739871a341403184a0974084a787a380a3a0739143a471a37143717031 box27686_12_gram1029_run0_eq (box27686_12_gram1029_run32_eq)

def box27686_12_gram1029 : Tree 12 := .close 39 0xa19791a4a1949174a9839783917387a1a490a39898a38193a9839783a34198a0a490a94097408740a08487a38493a98380739871a341403184a0974084a787a380a3a0739143a471a37143717031
private theorem box27686_12_gram1029_checked : box27686_12_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1028_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1029_run (by decide +kernel)

private def box27686_12_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1028_right.bind (run row27686Orientation.signs 32 0x7193978387a1819091749783807387a190318193917391749783987387a1874184a084938193987398a0a9409740914087a3a983a0738073a3414031984084a787a380a384939143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1030_run0 : Option (Grid 12) := box27686_12_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1030_run0_eq : (box27686_12_gram1028_right.bind (run row27686Orientation.signs 32 0x7193978387a1819091749783807387a190318193917391749783987387a1874184a084938193987398a0a9409740914087a3a983a0738073a3414031984084a787a380a384939143a471a37143717031)) = box27686_12_gram1030_run0 := by decide +kernel

private def box27686_12_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1030_run0.bind (run row27686Orientation.signs 8 0x7193978387a1819091749783807387a1))).map Grid.toRows)
private def box27686_12_gram1030_run32 : Option (Grid 12) := box27686_12_gram1030_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1030_run32_eq : (box27686_12_gram1030_run0.bind (run row27686Orientation.signs 8 0x7193978387a1819091749783807387a1)) = box27686_12_gram1030_run32 := by decide +kernel

private theorem box27686_12_gram1030_run : box27686_12_gram1028_right.bind (run row27686Orientation.signs 40 0x7193978387a1819091749783807387a190318193917391749783987387a1874184a084938193987398a0a9409740914087a3a983a0738073a3414031984084a787a380a384939143a471a37143717031) = box27686_12_gram1030_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x7193978387a1819091749783807387a190318193917391749783987387a1874184a084938193987398a0a9409740914087a3a983a0738073a3414031984084a787a380a384939143a471a37143717031 box27686_12_gram1030_run0_eq (box27686_12_gram1030_run32_eq)

def box27686_12_gram1030 : Tree 12 := .close 40 0x7193978387a1819091749783807387a190318193917391749783987387a1874184a084938193987398a0a9409740914087a3a983a0738073a3414031984084a787a380a384939143a471a37143717031
private theorem box27686_12_gram1030_checked : box27686_12_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1028_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1030_run (by decide +kernel)

def box27686_12_gram1028 : Tree 12 := .split 2 0x40314371 1 7 (-78228204475853) box27686_12_gram1029 box27686_12_gram1030
private theorem box27686_12_gram1028_checked : box27686_12_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1027_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1028_run box27686_12_gram1028_left_eq box27686_12_gram1028_right_eq box27686_12_gram1029_checked box27686_12_gram1030_checked

private def box27686_12_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1027_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_12_gram1031_run0 : Option (Grid 12) := box27686_12_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1031_run0_eq : (box27686_12_gram1027_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_12_gram1031_run0 := by decide +kernel

private theorem box27686_12_gram1031_run : box27686_12_gram1027_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_12_gram1031_run0 :=
  box27686_12_gram1031_run0_eq

private def box27686_12_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1031_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram1031_left : Option (Grid 12) := box27686_12_gram1031_leftRows.map Grid.ofRows
private theorem box27686_12_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1031_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram1031_left := by decide +kernel

private def box27686_12_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1031_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram1031_right : Option (Grid 12) := box27686_12_gram1031_rightRows.map Grid.ofRows
private theorem box27686_12_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1031_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram1031_right := by decide +kernel

private def box27686_12_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1031_left.bind (run row27686Orientation.signs 25 0x90a8807387a187a0a940a084849381938073403198a084a0a940984084a787a384939173a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1032_run0 : Option (Grid 12) := box27686_12_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1032_run0_eq : (box27686_12_gram1031_left.bind (run row27686Orientation.signs 25 0x90a8807387a187a0a940a084849381938073403198a084a0a940984084a787a384939173a07380739143a471a37143717031)) = box27686_12_gram1032_run0 := by decide +kernel

private theorem box27686_12_gram1032_run : box27686_12_gram1031_left.bind (run row27686Orientation.signs 25 0x90a8807387a187a0a940a084849381938073403198a084a0a940984084a787a384939173a07380739143a471a37143717031) = box27686_12_gram1032_run0 :=
  box27686_12_gram1032_run0_eq

def box27686_12_gram1032 : Tree 12 := .close 25 0x90a8807387a187a0a940a084849381938073403198a084a0a940984084a787a384939173a07380739143a471a37143717031
private theorem box27686_12_gram1032_checked : box27686_12_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1031_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1032_run (by decide +kernel)

private def box27686_12_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1031_right.bind (run row27686Orientation.signs 30 0x409884a7a4879873807387a197418741819391739174978387a1874198408493819398a084a0a9408073403184a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1033_run0 : Option (Grid 12) := box27686_12_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1033_run0_eq : (box27686_12_gram1031_right.bind (run row27686Orientation.signs 30 0x409884a7a4879873807387a197418741819391739174978387a1874198408493819398a084a0a9408073403184a787a3a0739143a471a37143717031)) = box27686_12_gram1033_run0 := by decide +kernel

private theorem box27686_12_gram1033_run : box27686_12_gram1031_right.bind (run row27686Orientation.signs 30 0x409884a7a4879873807387a197418741819391739174978387a1874198408493819398a084a0a9408073403184a787a3a0739143a471a37143717031) = box27686_12_gram1033_run0 :=
  box27686_12_gram1033_run0_eq

def box27686_12_gram1033 : Tree 12 := .close 30 0x409884a7a4879873807387a197418741819391739174978387a1874198408493819398a084a0a9408073403184a787a3a0739143a471a37143717031
private theorem box27686_12_gram1033_checked : box27686_12_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1031_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1033_run (by decide +kernel)

def box27686_12_gram1031 : Tree 12 := .split 2 0x40314371 1 7 (-78228204475853) box27686_12_gram1032 box27686_12_gram1033
private theorem box27686_12_gram1031_checked : box27686_12_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1027_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1031_run box27686_12_gram1031_left_eq box27686_12_gram1031_right_eq box27686_12_gram1032_checked box27686_12_gram1033_checked

def box27686_12_gram1027 : Tree 12 := .split 3 0xa051507375a1 3 7 (74256626509560) box27686_12_gram1028 box27686_12_gram1031
private theorem box27686_12_gram1027_checked : box27686_12_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1026_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1027_run box27686_12_gram1027_left_eq box27686_12_gram1027_right_eq box27686_12_gram1028_checked box27686_12_gram1031_checked

private def box27686_12_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1026_right.bind (run row27686Orientation.signs 2 0x923075a1))).map Grid.toRows)
private def box27686_12_gram1034_run0 : Option (Grid 12) := box27686_12_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1034_run0_eq : (box27686_12_gram1026_right.bind (run row27686Orientation.signs 2 0x923075a1)) = box27686_12_gram1034_run0 := by decide +kernel

private theorem box27686_12_gram1034_run : box27686_12_gram1026_right.bind (run row27686Orientation.signs 2 0x923075a1) = box27686_12_gram1034_run0 :=
  box27686_12_gram1034_run0_eq

private def box27686_12_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1034_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram1034_left : Option (Grid 12) := box27686_12_gram1034_leftRows.map Grid.ofRows
private theorem box27686_12_gram1034_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1034_run0 0 0 3 7 (74256626509560) false = box27686_12_gram1034_left := by decide +kernel

private def box27686_12_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1034_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram1034_right : Option (Grid 12) := box27686_12_gram1034_rightRows.map Grid.ofRows
private theorem box27686_12_gram1034_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1034_run0 0 0 3 7 (74256626509560) true = box27686_12_gram1034_right := by decide +kernel

private theorem box27686_12_gram1035_run : box27686_12_gram1034_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1034_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1034_left

private def box27686_12_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1034_left 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram1035_left : Option (Grid 12) := box27686_12_gram1035_leftRows.map Grid.ofRows
private theorem box27686_12_gram1035_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1034_left 0 0 1 7 (-78228204475853) false = box27686_12_gram1035_left := by decide +kernel

private def box27686_12_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1034_left 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram1035_right : Option (Grid 12) := box27686_12_gram1035_rightRows.map Grid.ofRows
private theorem box27686_12_gram1035_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1034_left 0 0 1 7 (-78228204475853) true = box27686_12_gram1035_right := by decide +kernel

private def box27686_12_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1035_left.bind (run row27686Orientation.signs 8 0x403132705073a4716371437175317031))).map Grid.toRows)
private def box27686_12_gram1036_run0 : Option (Grid 12) := box27686_12_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1036_run0_eq : (box27686_12_gram1035_left.bind (run row27686Orientation.signs 8 0x403132705073a4716371437175317031)) = box27686_12_gram1036_run0 := by decide +kernel

private theorem box27686_12_gram1036_run : box27686_12_gram1035_left.bind (run row27686Orientation.signs 8 0x403132705073a4716371437175317031) = box27686_12_gram1036_run0 :=
  box27686_12_gram1036_run0_eq

private def box27686_12_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1036_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram1036_left : Option (Grid 12) := box27686_12_gram1036_leftRows.map Grid.ofRows
private theorem box27686_12_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1036_run0 0 0 1 10 (148025120143701) false = box27686_12_gram1036_left := by decide +kernel

private def box27686_12_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1036_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram1036_right : Option (Grid 12) := box27686_12_gram1036_rightRows.map Grid.ofRows
private theorem box27686_12_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1036_run0 0 0 1 10 (148025120143701) true = box27686_12_gram1036_right := by decide +kernel

private def box27686_12_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1036_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573a2735273b79292a032a0b398b79498a397a390a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram1037_run0 : Option (Grid 12) := box27686_12_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1037_run0_eq : (box27686_12_gram1036_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573a2735273b79292a032a0b398b79498a397a390a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341)) = box27686_12_gram1037_run0 := by decide +kernel

private theorem box27686_12_gram1037_run : box27686_12_gram1036_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573a2735273b79292a032a0b398b79498a397a390a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341) = box27686_12_gram1037_run0 :=
  box27686_12_gram1037_run0_eq

def box27686_12_gram1037 : Tree 12 := .close 28 0x52b6b2a3b573a2735273b79292a032a0b398b79498a397a390a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341
private theorem box27686_12_gram1037_checked : box27686_12_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1036_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1037_run (by decide +kernel)

private def box27686_12_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1036_right.bind (run row27686Orientation.signs 32 0x98b696718621762182a09840974086b984a782a761a587a396a390a3879384938193a98398738073a653914396726352a3414031a62143a761a587a392a3a27352732173765363725371a451a3415431a62132a021a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram1038_run0 : Option (Grid 12) := box27686_12_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1038_run0_eq : (box27686_12_gram1036_right.bind (run row27686Orientation.signs 32 0x98b696718621762182a09840974086b984a782a761a587a396a390a3879384938193a98398738073a653914396726352a3414031a62143a761a587a392a3a27352732173765363725371a451a3415431a62132a021a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341)) = box27686_12_gram1038_run0 := by decide +kernel

private def box27686_12_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1038_run0.bind (run row27686Orientation.signs 27 0x98b696718621762182a09840974086b984a782a761a587a396a390a3879384938193a98398738073a653914396726352a3414031a621))).map Grid.toRows)
private def box27686_12_gram1038_run32 : Option (Grid 12) := box27686_12_gram1038_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1038_run32_eq : (box27686_12_gram1038_run0.bind (run row27686Orientation.signs 27 0x98b696718621762182a09840974086b984a782a761a587a396a390a3879384938193a98398738073a653914396726352a3414031a621)) = box27686_12_gram1038_run32 := by decide +kernel

private theorem box27686_12_gram1038_run : box27686_12_gram1036_right.bind (run row27686Orientation.signs 59 0x98b696718621762182a09840974086b984a782a761a587a396a390a3879384938193a98398738073a653914396726352a3414031a62143a761a587a392a3a27352732173765363725371a451a3415431a62132a021a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341) = box27686_12_gram1038_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b696718621762182a09840974086b984a782a761a587a396a390a3879384938193a98398738073a653914396726352a3414031a62143a761a587a392a3a27352732173765363725371a451a3415431a62132a021a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341 box27686_12_gram1038_run0_eq (box27686_12_gram1038_run32_eq)

def box27686_12_gram1038 : Tree 12 := .close 59 0x98b696718621762182a09840974086b984a782a761a587a396a390a3879384938193a98398738073a653914396726352a3414031a62143a761a587a392a3a27352732173765363725371a451a3415431a62132a021a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341
private theorem box27686_12_gram1038_checked : box27686_12_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1036_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1038_run (by decide +kernel)

def box27686_12_gram1036 : Tree 12 := .split 8 0x403132705073a4716371437175317031 1 10 (148025120143701) box27686_12_gram1037 box27686_12_gram1038
private theorem box27686_12_gram1036_checked : box27686_12_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1035_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1036_run box27686_12_gram1036_left_eq box27686_12_gram1036_right_eq box27686_12_gram1037_checked box27686_12_gram1038_checked

private def box27686_12_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1035_right.bind (run row27686Orientation.signs 9 0x7653637232705073a4716371537143717031))).map Grid.toRows)
private def box27686_12_gram1039_run0 : Option (Grid 12) := box27686_12_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1039_run0_eq : (box27686_12_gram1035_right.bind (run row27686Orientation.signs 9 0x7653637232705073a4716371537143717031)) = box27686_12_gram1039_run0 := by decide +kernel

private theorem box27686_12_gram1039_run : box27686_12_gram1035_right.bind (run row27686Orientation.signs 9 0x7653637232705073a4716371537143717031) = box27686_12_gram1039_run0 :=
  box27686_12_gram1039_run0_eq

private def box27686_12_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1039_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram1039_left : Option (Grid 12) := box27686_12_gram1039_leftRows.map Grid.ofRows
private theorem box27686_12_gram1039_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1039_run0 0 0 1 10 (148025120143701) false = box27686_12_gram1039_left := by decide +kernel

private def box27686_12_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1039_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram1039_right : Option (Grid 12) := box27686_12_gram1039_rightRows.map Grid.ofRows
private theorem box27686_12_gram1039_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1039_run0 0 0 1 10 (148025120143701) true = box27686_12_gram1039_right := by decide +kernel

private def box27686_12_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1039_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b882a761a596a390a3807396728741a621862184a0a940984082a761a590a381938073a6536352874184a0a9409840914090a381939783827380736372874184a0807391437692967292a021a0a9409740914087a392a390a38493a98397839873a273a051a34150314031a9409840974084a743a787a35273807376535371a3414031a67587a375a1a471a371a051))).map Grid.toRows)
private def box27686_12_gram1040_run0 : Option (Grid 12) := box27686_12_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1040_run0_eq : (box27686_12_gram1039_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b882a761a596a390a3807396728741a621862184a0a940984082a761a590a381938073a6536352874184a0a9409840914090a381939783827380736372874184a0807391437692967292a021a0a9409740914087a392a390a38493a98397839873a273a051a34150314031a9409840974084a743a787a35273807376535371a3414031a67587a375a1a471a371a051)) = box27686_12_gram1040_run0 := by decide +kernel

private def box27686_12_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1040_run0.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b882a761a596a390a3807396728741a621862184a0a940984082a761a590a381938073a6536352874184a0a9409840914090a381939783827380736372874184a0807391437692967292a021a0a940))).map Grid.toRows)
private def box27686_12_gram1040_run32 : Option (Grid 12) := box27686_12_gram1040_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1040_run32_eq : (box27686_12_gram1040_run0.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b882a761a596a390a3807396728741a621862184a0a940984082a761a590a381938073a6536352874184a0a9409840914090a381939783827380736372874184a0807391437692967292a021a0a940)) = box27686_12_gram1040_run32 := by decide +kernel

private def box27686_12_gram1040_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1040_run32.bind (run row27686Orientation.signs 15 0x98b69671862176219840974086b996b882a761a596a390a3807396728741))).map Grid.toRows)
private def box27686_12_gram1040_run64 : Option (Grid 12) := box27686_12_gram1040_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1040_run64_eq : (box27686_12_gram1040_run32.bind (run row27686Orientation.signs 15 0x98b69671862176219840974086b996b882a761a596a390a3807396728741)) = box27686_12_gram1040_run64 := by decide +kernel

private theorem box27686_12_gram1040_run : box27686_12_gram1039_left.bind (run row27686Orientation.signs 79 0x98b69671862176219840974086b996b882a761a596a390a3807396728741a621862184a0a940984082a761a590a381938073a6536352874184a0a9409840914090a381939783827380736372874184a0807391437692967292a021a0a9409740914087a392a390a38493a98397839873a273a051a34150314031a9409840974084a743a787a35273807376535371a3414031a67587a375a1a471a371a051) = box27686_12_gram1040_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x98b69671862176219840974086b996b882a761a596a390a3807396728741a621862184a0a940984082a761a590a381938073a6536352874184a0a9409840914090a381939783827380736372874184a0807391437692967292a021a0a9409740914087a392a390a38493a98397839873a273a051a34150314031a9409840974084a743a787a35273807376535371a3414031a67587a375a1a471a371a051 box27686_12_gram1040_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x98b69671862176219840974086b996b882a761a596a390a3807396728741a621862184a0a940984082a761a590a381938073a6536352874184a0a9409840914090a381939783827380736372874184a0807391437692967292a021a0a940 box27686_12_gram1040_run32_eq (box27686_12_gram1040_run64_eq))

def box27686_12_gram1040 : Tree 12 := .close 79 0x98b69671862176219840974086b996b882a761a596a390a3807396728741a621862184a0a940984082a761a590a381938073a6536352874184a0a9409840914090a381939783827380736372874184a0807391437692967292a021a0a9409740914087a392a390a38493a98397839873a273a051a34150314031a9409840974084a743a787a35273807376535371a3414031a67587a375a1a471a371a051
private theorem box27686_12_gram1040_checked : box27686_12_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1039_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1040_run (by decide +kernel)

private def box27686_12_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1039_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a2a3828732967182618621762186b998b661a58193827396718261a651a6218621762132a09840974084a761a587a384934031a62161a5a273827321738073a653765391436352a34132a043a732a787a3a2735273904363725371a341403132a0984084a743a732a7a67587a380a3a27375a182a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram1041_run0 : Option (Grid 12) := box27686_12_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1041_run0_eq : (box27686_12_gram1039_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a2a3828732967182618621762186b998b661a58193827396718261a651a6218621762132a09840974084a761a587a384934031a62161a5a273827321738073a653765391436352a34132a043a732a787a3a2735273904363725371a341403132a0984084a743a732a7a67587a380a3a27375a182a1a471a051a341)) = box27686_12_gram1041_run0 := by decide +kernel

private def box27686_12_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1041_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a380a2a3828732967182618621762186b998b661a58193827396718261a651a6218621762132a09840974084a761a587a384934031a62161a5a2738273))).map Grid.toRows)
private def box27686_12_gram1041_run32 : Option (Grid 12) := box27686_12_gram1041_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1041_run32_eq : (box27686_12_gram1041_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a380a2a3828732967182618621762186b998b661a58193827396718261a651a6218621762132a09840974084a761a587a384934031a62161a5a2738273)) = box27686_12_gram1041_run32 := by decide +kernel

private def box27686_12_gram1041_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1041_run32.bind (run row27686Orientation.signs 2 0x409884a7))).map Grid.toRows)
private def box27686_12_gram1041_run64 : Option (Grid 12) := box27686_12_gram1041_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1041_run64_eq : (box27686_12_gram1041_run32.bind (run row27686Orientation.signs 2 0x409884a7)) = box27686_12_gram1041_run64 := by decide +kernel

private theorem box27686_12_gram1041_run : box27686_12_gram1039_right.bind (run row27686Orientation.signs 66 0x409884a798b687a380a2a3828732967182618621762186b998b661a58193827396718261a651a6218621762132a09840974084a761a587a384934031a62161a5a273827321738073a653765391436352a34132a043a732a787a3a2735273904363725371a341403132a0984084a743a732a7a67587a380a3a27375a182a1a471a051a341) = box27686_12_gram1041_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x409884a798b687a380a2a3828732967182618621762186b998b661a58193827396718261a651a6218621762132a09840974084a761a587a384934031a62161a5a273827321738073a653765391436352a34132a043a732a787a3a2735273904363725371a341403132a0984084a743a732a7a67587a380a3a27375a182a1a471a051a341 box27686_12_gram1041_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x409884a798b687a380a2a3828732967182618621762186b998b661a58193827396718261a651a6218621762132a09840974084a761a587a384934031a62161a5a2738273 box27686_12_gram1041_run32_eq (box27686_12_gram1041_run64_eq))

def box27686_12_gram1041 : Tree 12 := .close 66 0x409884a798b687a380a2a3828732967182618621762186b998b661a58193827396718261a651a6218621762132a09840974084a761a587a384934031a62161a5a273827321738073a653765391436352a34132a043a732a787a3a2735273904363725371a341403132a0984084a743a732a7a67587a380a3a27375a182a1a471a051a341
private theorem box27686_12_gram1041_checked : box27686_12_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1039_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1041_run (by decide +kernel)

def box27686_12_gram1039 : Tree 12 := .split 9 0x7653637232705073a4716371537143717031 1 10 (148025120143701) box27686_12_gram1040 box27686_12_gram1041
private theorem box27686_12_gram1039_checked : box27686_12_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1035_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1039_run box27686_12_gram1039_left_eq box27686_12_gram1039_right_eq box27686_12_gram1040_checked box27686_12_gram1041_checked

def box27686_12_gram1035 : Tree 12 := .split 0 0x0 1 7 (-78228204475853) box27686_12_gram1036 box27686_12_gram1039
private theorem box27686_12_gram1035_checked : box27686_12_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1034_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1035_run box27686_12_gram1035_left_eq box27686_12_gram1035_right_eq box27686_12_gram1036_checked box27686_12_gram1039_checked

private def box27686_12_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1034_right.bind (run row27686Orientation.signs 3 0xa05150734371))).map Grid.toRows)
private def box27686_12_gram1042_run0 : Option (Grid 12) := box27686_12_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1042_run0_eq : (box27686_12_gram1034_right.bind (run row27686Orientation.signs 3 0xa05150734371)) = box27686_12_gram1042_run0 := by decide +kernel

private theorem box27686_12_gram1042_run : box27686_12_gram1034_right.bind (run row27686Orientation.signs 3 0xa05150734371) = box27686_12_gram1042_run0 :=
  box27686_12_gram1042_run0_eq

private def box27686_12_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1042_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram1042_left : Option (Grid 12) := box27686_12_gram1042_leftRows.map Grid.ofRows
private theorem box27686_12_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1042_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram1042_left := by decide +kernel

private def box27686_12_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1042_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram1042_right : Option (Grid 12) := box27686_12_gram1042_rightRows.map Grid.ofRows
private theorem box27686_12_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1042_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram1042_right := by decide +kernel

private def box27686_12_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1042_left.bind (run row27686Orientation.signs 23 0xa09490a3a983a471a371a05198a0a940984084a771a5a375a17587a3a073807375a1a471a3715371753170314031))).map Grid.toRows)
private def box27686_12_gram1043_run0 : Option (Grid 12) := box27686_12_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1043_run0_eq : (box27686_12_gram1042_left.bind (run row27686Orientation.signs 23 0xa09490a3a983a471a371a05198a0a940984084a771a5a375a17587a3a073807375a1a471a3715371753170314031)) = box27686_12_gram1043_run0 := by decide +kernel

private theorem box27686_12_gram1043_run : box27686_12_gram1042_left.bind (run row27686Orientation.signs 23 0xa09490a3a983a471a371a05198a0a940984084a771a5a375a17587a3a073807375a1a471a3715371753170314031) = box27686_12_gram1043_run0 :=
  box27686_12_gram1043_run0_eq

def box27686_12_gram1043 : Tree 12 := .close 23 0xa09490a3a983a471a371a05198a0a940984084a771a5a375a17587a3a073807375a1a471a3715371753170314031
private theorem box27686_12_gram1043_checked : box27686_12_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1042_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1043_run (by decide +kernel)

private def box27686_12_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1042_right.bind (run row27686Orientation.signs 8 0x537150313270807375a1537143717031))).map Grid.toRows)
private def box27686_12_gram1044_run0 : Option (Grid 12) := box27686_12_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1044_run0_eq : (box27686_12_gram1042_right.bind (run row27686Orientation.signs 8 0x537150313270807375a1537143717031)) = box27686_12_gram1044_run0 := by decide +kernel

private theorem box27686_12_gram1044_run : box27686_12_gram1042_right.bind (run row27686Orientation.signs 8 0x537150313270807375a1537143717031) = box27686_12_gram1044_run0 :=
  box27686_12_gram1044_run0_eq

private def box27686_12_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1044_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram1044_left : Option (Grid 12) := box27686_12_gram1044_leftRows.map Grid.ofRows
private theorem box27686_12_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1044_run0 0 0 1 10 (148025120143701) false = box27686_12_gram1044_left := by decide +kernel

private def box27686_12_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1044_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram1044_right : Option (Grid 12) := box27686_12_gram1044_rightRows.map Grid.ofRows
private theorem box27686_12_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1044_run0 0 0 1 10 (148025120143701) true = box27686_12_gram1044_right := by decide +kernel

private def box27686_12_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1044_left.bind (run row27686Orientation.signs 29 0x765387414031a940984043a787a3849381936372a351a051a3415031403198a084a08073914353717051a94084a743a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_12_gram1045_run0 : Option (Grid 12) := box27686_12_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1045_run0_eq : (box27686_12_gram1044_left.bind (run row27686Orientation.signs 29 0x765387414031a940984043a787a3849381936372a351a051a3415031403198a084a08073914353717051a94084a743a787a375a1a471a371a051)) = box27686_12_gram1045_run0 := by decide +kernel

private theorem box27686_12_gram1045_run : box27686_12_gram1044_left.bind (run row27686Orientation.signs 29 0x765387414031a940984043a787a3849381936372a351a051a3415031403198a084a08073914353717051a94084a743a787a375a1a471a371a051) = box27686_12_gram1045_run0 :=
  box27686_12_gram1045_run0_eq

private def box27686_12_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1045_run0 0 0 3 7 (80253562419742) false).map Grid.toRows)
private def box27686_12_gram1045_left : Option (Grid 12) := box27686_12_gram1045_leftRows.map Grid.ofRows
private theorem box27686_12_gram1045_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1045_run0 0 0 3 7 (80253562419742) false = box27686_12_gram1045_left := by decide +kernel

private def box27686_12_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1045_run0 0 0 3 7 (80253562419742) true).map Grid.toRows)
private def box27686_12_gram1045_right : Option (Grid 12) := box27686_12_gram1045_rightRows.map Grid.ofRows
private theorem box27686_12_gram1045_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1045_run0 0 0 3 7 (80253562419742) true = box27686_12_gram1045_right := by decide +kernel

private def box27686_12_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1045_left.bind (run row27686Orientation.signs 30 0x98b6967596718621762182a0984084a782a761a521738073a6537653635287a1957187413270974032a78193a273527391436372a371437170313270))).map Grid.toRows)
private def box27686_12_gram1046_run0 : Option (Grid 12) := box27686_12_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1046_run0_eq : (box27686_12_gram1045_left.bind (run row27686Orientation.signs 30 0x98b6967596718621762182a0984084a782a761a521738073a6537653635287a1957187413270974032a78193a273527391436372a371437170313270)) = box27686_12_gram1046_run0 := by decide +kernel

private theorem box27686_12_gram1046_run : box27686_12_gram1045_left.bind (run row27686Orientation.signs 30 0x98b6967596718621762182a0984084a782a761a521738073a6537653635287a1957187413270974032a78193a273527391436372a371437170313270) = box27686_12_gram1046_run0 :=
  box27686_12_gram1046_run0_eq

def box27686_12_gram1046 : Tree 12 := .close 30 0x98b6967596718621762182a0984084a782a761a521738073a6537653635287a1957187413270974032a78193a273527391436372a371437170313270
private theorem box27686_12_gram1046_checked : box27686_12_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1045_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1046_run (by decide +kernel)

private def box27686_12_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1045_right.bind (run row27686Orientation.signs 32 0x805380a28562826185415431862182a0213086b982a732a761a596a38193a983a27352738073a65398439143635287a1a3518741503184a03270a94043a732a7a67590a384938193a9835273a07380739143a37163715371437132717051753170313270))).map Grid.toRows)
private def box27686_12_gram1047_run0 : Option (Grid 12) := box27686_12_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1047_run0_eq : (box27686_12_gram1045_right.bind (run row27686Orientation.signs 32 0x805380a28562826185415431862182a0213086b982a732a761a596a38193a983a27352738073a65398439143635287a1a3518741503184a03270a94043a732a7a67590a384938193a9835273a07380739143a37163715371437132717051753170313270)) = box27686_12_gram1047_run0 := by decide +kernel

private def box27686_12_gram1047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1047_run0.bind (run row27686Orientation.signs 18 0x805380a28562826185415431862182a0213086b982a732a761a596a38193a983a2735273))).map Grid.toRows)
private def box27686_12_gram1047_run32 : Option (Grid 12) := box27686_12_gram1047_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1047_run32_eq : (box27686_12_gram1047_run0.bind (run row27686Orientation.signs 18 0x805380a28562826185415431862182a0213086b982a732a761a596a38193a983a2735273)) = box27686_12_gram1047_run32 := by decide +kernel

private theorem box27686_12_gram1047_run : box27686_12_gram1045_right.bind (run row27686Orientation.signs 50 0x805380a28562826185415431862182a0213086b982a732a761a596a38193a983a27352738073a65398439143635287a1a3518741503184a03270a94043a732a7a67590a384938193a9835273a07380739143a37163715371437132717051753170313270) = box27686_12_gram1047_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x805380a28562826185415431862182a0213086b982a732a761a596a38193a983a27352738073a65398439143635287a1a3518741503184a03270a94043a732a7a67590a384938193a9835273a07380739143a37163715371437132717051753170313270 box27686_12_gram1047_run0_eq (box27686_12_gram1047_run32_eq)

def box27686_12_gram1047 : Tree 12 := .close 50 0x805380a28562826185415431862182a0213086b982a732a761a596a38193a983a27352738073a65398439143635287a1a3518741503184a03270a94043a732a7a67590a384938193a9835273a07380739143a37163715371437132717051753170313270
private theorem box27686_12_gram1047_checked : box27686_12_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1045_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1047_run (by decide +kernel)

def box27686_12_gram1045 : Tree 12 := .split 29 0x765387414031a940984043a787a3849381936372a351a051a3415031403198a084a08073914353717051a94084a743a787a375a1a471a371a051 3 7 (80253562419742) box27686_12_gram1046 box27686_12_gram1047
private theorem box27686_12_gram1045_checked : box27686_12_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1044_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1045_run box27686_12_gram1045_left_eq box27686_12_gram1045_right_eq box27686_12_gram1046_checked box27686_12_gram1047_checked

private def box27686_12_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1044_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b998b661a596758193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a384938193a27382739571a35154315031a6213270a94098409740213084a743a761a5a273914354715371a4517051a34154314031a62132a0213043a732a761a5a67587a3a27375a1a471a351a051))).map Grid.toRows)
private def box27686_12_gram1048_run0 : Option (Grid 12) := box27686_12_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1048_run0_eq : (box27686_12_gram1044_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b998b661a596758193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a384938193a27382739571a35154315031a6213270a94098409740213084a743a761a5a273914354715371a4517051a34154314031a62132a0213043a732a761a5a67587a3a27375a1a471a351a051)) = box27686_12_gram1048_run0 := by decide +kernel

private def box27686_12_gram1048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1048_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b998b661a596758193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a384938193a27382739571a3515431))).map Grid.toRows)
private def box27686_12_gram1048_run32 : Option (Grid 12) := box27686_12_gram1048_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1048_run32_eq : (box27686_12_gram1048_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b998b661a596758193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a384938193a27382739571a3515431)) = box27686_12_gram1048_run32 := by decide +kernel

private def box27686_12_gram1048_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1048_run32.bind (run row27686Orientation.signs 8 0xa283a2738273a382a372826132a02130))).map Grid.toRows)
private def box27686_12_gram1048_run64 : Option (Grid 12) := box27686_12_gram1048_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1048_run64_eq : (box27686_12_gram1048_run32.bind (run row27686Orientation.signs 8 0xa283a2738273a382a372826132a02130)) = box27686_12_gram1048_run64 := by decide +kernel

private theorem box27686_12_gram1048_run : box27686_12_gram1044_right.bind (run row27686Orientation.signs 72 0xa283a2738273a382a372826132a0213086b998b661a596758193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a384938193a27382739571a35154315031a6213270a94098409740213084a743a761a5a273914354715371a4517051a34154314031a62132a0213043a732a761a5a67587a3a27375a1a471a351a051) = box27686_12_gram1048_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xa283a2738273a382a372826132a0213086b998b661a596758193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a384938193a27382739571a35154315031a6213270a94098409740213084a743a761a5a273914354715371a4517051a34154314031a62132a0213043a732a761a5a67587a3a27375a1a471a351a051 box27686_12_gram1048_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xa283a2738273a382a372826132a0213086b998b661a596758193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a384938193a27382739571a3515431 box27686_12_gram1048_run32_eq (box27686_12_gram1048_run64_eq))

def box27686_12_gram1048 : Tree 12 := .close 72 0xa283a2738273a382a372826132a0213086b998b661a596758193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a384938193a27382739571a35154315031a6213270a94098409740213084a743a761a5a273914354715371a4517051a34154314031a62132a0213043a732a761a5a67587a3a27375a1a471a351a051
private theorem box27686_12_gram1048_checked : box27686_12_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1044_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1048_run (by decide +kernel)

def box27686_12_gram1044 : Tree 12 := .split 8 0x537150313270807375a1537143717031 1 10 (148025120143701) box27686_12_gram1045 box27686_12_gram1048
private theorem box27686_12_gram1044_checked : box27686_12_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1042_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1044_run box27686_12_gram1044_left_eq box27686_12_gram1044_right_eq box27686_12_gram1045_checked box27686_12_gram1048_checked

def box27686_12_gram1042 : Tree 12 := .split 3 0xa05150734371 1 7 (-78228204475853) box27686_12_gram1043 box27686_12_gram1044
private theorem box27686_12_gram1042_checked : box27686_12_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1034_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1042_run box27686_12_gram1042_left_eq box27686_12_gram1042_right_eq box27686_12_gram1043_checked box27686_12_gram1044_checked

def box27686_12_gram1034 : Tree 12 := .split 2 0x923075a1 3 7 (74256626509560) box27686_12_gram1035 box27686_12_gram1042
private theorem box27686_12_gram1034_checked : box27686_12_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1026_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1034_run box27686_12_gram1034_left_eq box27686_12_gram1034_right_eq box27686_12_gram1035_checked box27686_12_gram1042_checked

def box27686_12_gram1026 : Tree 12 := .split 6 0x4351a941a471547197317031 1 10 (136392300865726) box27686_12_gram1027 box27686_12_gram1034
private theorem box27686_12_gram1026_checked : box27686_12_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1020_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1026_run box27686_12_gram1026_left_eq box27686_12_gram1026_right_eq box27686_12_gram1027_checked box27686_12_gram1034_checked

def box27686_12_gram1020 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram1021 box27686_12_gram1026
theorem box27686_12_gram1020_checked : box27686_12_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1019_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1020_run box27686_12_gram1020_left_eq box27686_12_gram1020_right_eq box27686_12_gram1021_checked box27686_12_gram1026_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
