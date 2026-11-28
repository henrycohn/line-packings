module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

/-! # Gram checks for row 14881 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_11_gram17_run : box14881_11_gram16_left.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram16_left :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram16_left

private def box14881_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram16_left 0 0 1 11 (121287993032608) false).map Grid.toRows)
private def box14881_11_gram17_left : Option (Grid 12) := box14881_11_gram17_leftRows.map Grid.ofRows
private theorem box14881_11_gram17_left_eq : splitChild? row14881Orientation.signs box14881_11_gram16_left 0 0 1 11 (121287993032608) false = box14881_11_gram17_left := by decide +kernel

private def box14881_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram16_left 0 0 1 11 (121287993032608) true).map Grid.toRows)
private def box14881_11_gram17_right : Option (Grid 12) := box14881_11_gram17_rightRows.map Grid.ofRows
private theorem box14881_11_gram17_right_eq : splitChild? row14881Orientation.signs box14881_11_gram16_left 0 0 1 11 (121287993032608) true = box14881_11_gram17_right := by decide +kernel

private theorem box14881_11_gram18_run : box14881_11_gram17_left.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram17_left :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram17_left

private def box14881_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram17_left 0 0 3 11 (-112533854115491) false).map Grid.toRows)
private def box14881_11_gram18_left : Option (Grid 12) := box14881_11_gram18_leftRows.map Grid.ofRows
private theorem box14881_11_gram18_left_eq : splitChild? row14881Orientation.signs box14881_11_gram17_left 0 0 3 11 (-112533854115491) false = box14881_11_gram18_left := by decide +kernel

private def box14881_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram17_left 0 0 3 11 (-112533854115491) true).map Grid.toRows)
private def box14881_11_gram18_right : Option (Grid 12) := box14881_11_gram18_rightRows.map Grid.ofRows
private theorem box14881_11_gram18_right_eq : splitChild? row14881Orientation.signs box14881_11_gram17_left 0 0 3 11 (-112533854115491) true = box14881_11_gram18_right := by decide +kernel

private def box14881_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram18_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_11_gram19_run0 : Option (Grid 12) := box14881_11_gram19_run0Rows.map Grid.ofRows
private theorem box14881_11_gram19_run0_eq : (box14881_11_gram18_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_11_gram19_run0 := by decide +kernel

private theorem box14881_11_gram19_run : box14881_11_gram18_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_11_gram19_run0 :=
  box14881_11_gram19_run0_eq

def box14881_11_gram19 : Tree 12 := .close 1 0xb031
private theorem box14881_11_gram19_checked : box14881_11_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram19_run (by decide +kernel)

private def box14881_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram18_right.bind (run row14881Orientation.signs 4 0x91737093978387b3))).map Grid.toRows)
private def box14881_11_gram20_run0 : Option (Grid 12) := box14881_11_gram20_run0Rows.map Grid.ofRows
private theorem box14881_11_gram20_run0_eq : (box14881_11_gram18_right.bind (run row14881Orientation.signs 4 0x91737093978387b3)) = box14881_11_gram20_run0 := by decide +kernel

private theorem box14881_11_gram20_run : box14881_11_gram18_right.bind (run row14881Orientation.signs 4 0x91737093978387b3) = box14881_11_gram20_run0 :=
  box14881_11_gram20_run0_eq

private def box14881_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram20_run0 0 0 1 11 (111294781975356) false).map Grid.toRows)
private def box14881_11_gram20_left : Option (Grid 12) := box14881_11_gram20_leftRows.map Grid.ofRows
private theorem box14881_11_gram20_left_eq : splitChild? row14881Orientation.signs box14881_11_gram20_run0 0 0 1 11 (111294781975356) false = box14881_11_gram20_left := by decide +kernel

private def box14881_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram20_run0 0 0 1 11 (111294781975356) true).map Grid.toRows)
private def box14881_11_gram20_right : Option (Grid 12) := box14881_11_gram20_rightRows.map Grid.ofRows
private theorem box14881_11_gram20_right_eq : splitChild? row14881Orientation.signs box14881_11_gram20_run0 0 0 1 11 (111294781975356) true = box14881_11_gram20_right := by decide +kernel

private def box14881_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram20_left.bind (run row14881Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box14881_11_gram21_run0 : Option (Grid 12) := box14881_11_gram21_run0Rows.map Grid.ofRows
private theorem box14881_11_gram21_run0_eq : (box14881_11_gram20_left.bind (run row14881Orientation.signs 1 0x43b1)) = box14881_11_gram21_run0 := by decide +kernel

private theorem box14881_11_gram21_run : box14881_11_gram20_left.bind (run row14881Orientation.signs 1 0x43b1) = box14881_11_gram21_run0 :=
  box14881_11_gram21_run0_eq

private def box14881_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram21_run0 0 0 3 11 (-102965128124869) false).map Grid.toRows)
private def box14881_11_gram21_left : Option (Grid 12) := box14881_11_gram21_leftRows.map Grid.ofRows
private theorem box14881_11_gram21_left_eq : splitChild? row14881Orientation.signs box14881_11_gram21_run0 0 0 3 11 (-102965128124869) false = box14881_11_gram21_left := by decide +kernel

private def box14881_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram21_run0 0 0 3 11 (-102965128124869) true).map Grid.toRows)
private def box14881_11_gram21_right : Option (Grid 12) := box14881_11_gram21_rightRows.map Grid.ofRows
private theorem box14881_11_gram21_right_eq : splitChild? row14881Orientation.signs box14881_11_gram21_run0 0 0 3 11 (-102965128124869) true = box14881_11_gram21_right := by decide +kernel

private def box14881_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram21_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_11_gram22_run0 : Option (Grid 12) := box14881_11_gram22_run0Rows.map Grid.ofRows
private theorem box14881_11_gram22_run0_eq : (box14881_11_gram21_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_11_gram22_run0 := by decide +kernel

private theorem box14881_11_gram22_run : box14881_11_gram21_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_11_gram22_run0 :=
  box14881_11_gram22_run0_eq

def box14881_11_gram22 : Tree 12 := .close 1 0xb031
private theorem box14881_11_gram22_checked : box14881_11_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram22_run (by decide +kernel)

private def box14881_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram21_right.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b3645354b2653242b192b042b032b0213064a932b896b782b5b67596756375b253659294b092b032b021b09480b29590b340b192b0b295b0529271215072b996b795b375b351b351939783b0838073507375b853b8928587b395b392b3b093b983))).map Grid.toRows)
private def box14881_11_gram23_run0 : Option (Grid 12) := box14881_11_gram23_run0Rows.map Grid.ofRows
private theorem box14881_11_gram23_run0_eq : (box14881_11_gram21_right.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b3645354b2653242b192b042b032b0213064a932b896b782b5b67596756375b253659294b092b032b021b09480b29590b340b192b0b295b0529271215072b996b795b375b351b351939783b0838073507375b853b8928587b395b392b3b093b983)) = box14881_11_gram23_run0 := by decide +kernel

private def box14881_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram23_run0.bind (run row14881Orientation.signs 22 0x42a994a6a296967596a492b3645354b2653242b192b042b032b0213064a932b896b782b5b67596756375b253))).map Grid.toRows)
private def box14881_11_gram23_run32 : Option (Grid 12) := box14881_11_gram23_run32Rows.map Grid.ofRows
private theorem box14881_11_gram23_run32_eq : (box14881_11_gram23_run0.bind (run row14881Orientation.signs 22 0x42a994a6a296967596a492b3645354b2653242b192b042b032b0213064a932b896b782b5b67596756375b253)) = box14881_11_gram23_run32 := by decide +kernel

private theorem box14881_11_gram23_run : box14881_11_gram21_right.bind (run row14881Orientation.signs 54 0x42a994a6a296967596a492b3645354b2653242b192b042b032b0213064a932b896b782b5b67596756375b253659294b092b032b021b09480b29590b340b192b0b295b0529271215072b996b795b375b351b351939783b0838073507375b853b8928587b395b392b3b093b983) = box14881_11_gram23_run32 :=
  run_from_eq row14881Orientation.signs 32 22 0x42a994a6a296967596a492b3645354b2653242b192b042b032b0213064a932b896b782b5b67596756375b253659294b092b032b021b09480b29590b340b192b0b295b0529271215072b996b795b375b351b351939783b0838073507375b853b8928587b395b392b3b093b983 box14881_11_gram23_run0_eq (box14881_11_gram23_run32_eq)

def box14881_11_gram23 : Tree 12 := .close 54 0x42a994a6a296967596a492b3645354b2653242b192b042b032b0213064a932b896b782b5b67596756375b253659294b092b032b021b09480b29590b340b192b0b295b0529271215072b996b795b375b351b351939783b0838073507375b853b8928587b395b392b3b093b983
private theorem box14881_11_gram23_checked : box14881_11_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram23_run (by decide +kernel)

def box14881_11_gram21 : Tree 12 := .split 1 0x43b1 3 11 (-102965128124869) box14881_11_gram22 box14881_11_gram23
private theorem box14881_11_gram21_checked : box14881_11_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram21_run box14881_11_gram21_left_eq box14881_11_gram21_right_eq box14881_11_gram22_checked box14881_11_gram23_checked

private def box14881_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram20_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_11_gram24_run0 : Option (Grid 12) := box14881_11_gram24_run0Rows.map Grid.ofRows
private theorem box14881_11_gram24_run0_eq : (box14881_11_gram20_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_11_gram24_run0 := by decide +kernel

private theorem box14881_11_gram24_run : box14881_11_gram20_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_11_gram24_run0 :=
  box14881_11_gram24_run0_eq

def box14881_11_gram24 : Tree 12 := .close 1 0xb031
private theorem box14881_11_gram24_checked : box14881_11_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram24_run (by decide +kernel)

def box14881_11_gram20 : Tree 12 := .split 4 0x91737093978387b3 1 11 (111294781975356) box14881_11_gram21 box14881_11_gram24
private theorem box14881_11_gram20_checked : box14881_11_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram20_run box14881_11_gram20_left_eq box14881_11_gram20_right_eq box14881_11_gram21_checked box14881_11_gram24_checked

def box14881_11_gram18 : Tree 12 := .split 0 0x0 3 11 (-112533854115491) box14881_11_gram19 box14881_11_gram20
private theorem box14881_11_gram18_checked : box14881_11_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram18_run box14881_11_gram18_left_eq box14881_11_gram18_right_eq box14881_11_gram19_checked box14881_11_gram20_checked

private def box14881_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram17_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_11_gram25_run0 : Option (Grid 12) := box14881_11_gram25_run0Rows.map Grid.ofRows
private theorem box14881_11_gram25_run0_eq : (box14881_11_gram17_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_11_gram25_run0 := by decide +kernel

private theorem box14881_11_gram25_run : box14881_11_gram17_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_11_gram25_run0 :=
  box14881_11_gram25_run0_eq

def box14881_11_gram25 : Tree 12 := .close 1 0xb031
private theorem box14881_11_gram25_checked : box14881_11_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram25_run (by decide +kernel)

def box14881_11_gram17 : Tree 12 := .split 0 0x0 1 11 (121287993032608) box14881_11_gram18 box14881_11_gram25
theorem box14881_11_gram17_checked : box14881_11_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram17_run box14881_11_gram17_left_eq box14881_11_gram17_right_eq box14881_11_gram18_checked box14881_11_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
