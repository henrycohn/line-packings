module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

/-! # Gram checks for row 14881 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_12_gram19_run : box14881_12_gram18_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram18_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram18_left

private def box14881_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram18_left 0 0 1 11 (120506831351282) false).map Grid.toRows)
private def box14881_12_gram19_left : Option (Grid 12) := box14881_12_gram19_leftRows.map Grid.ofRows
private theorem box14881_12_gram19_left_eq : splitChild? row14881Orientation.signs box14881_12_gram18_left 0 0 1 11 (120506831351282) false = box14881_12_gram19_left := by decide +kernel

private def box14881_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram18_left 0 0 1 11 (120506831351282) true).map Grid.toRows)
private def box14881_12_gram19_right : Option (Grid 12) := box14881_12_gram19_rightRows.map Grid.ofRows
private theorem box14881_12_gram19_right_eq : splitChild? row14881Orientation.signs box14881_12_gram18_left 0 0 1 11 (120506831351282) true = box14881_12_gram19_right := by decide +kernel

private theorem box14881_12_gram20_run : box14881_12_gram19_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram19_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram19_left

private def box14881_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram19_left 0 0 3 11 (-113242480058848) false).map Grid.toRows)
private def box14881_12_gram20_left : Option (Grid 12) := box14881_12_gram20_leftRows.map Grid.ofRows
private theorem box14881_12_gram20_left_eq : splitChild? row14881Orientation.signs box14881_12_gram19_left 0 0 3 11 (-113242480058848) false = box14881_12_gram20_left := by decide +kernel

private def box14881_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram19_left 0 0 3 11 (-113242480058848) true).map Grid.toRows)
private def box14881_12_gram20_right : Option (Grid 12) := box14881_12_gram20_rightRows.map Grid.ofRows
private theorem box14881_12_gram20_right_eq : splitChild? row14881Orientation.signs box14881_12_gram19_left 0 0 3 11 (-113242480058848) true = box14881_12_gram20_right := by decide +kernel

private def box14881_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram20_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_12_gram21_run0 : Option (Grid 12) := box14881_12_gram21_run0Rows.map Grid.ofRows
private theorem box14881_12_gram21_run0_eq : (box14881_12_gram20_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_12_gram21_run0 := by decide +kernel

private theorem box14881_12_gram21_run : box14881_12_gram20_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_12_gram21_run0 :=
  box14881_12_gram21_run0_eq

def box14881_12_gram21 : Tree 12 := .close 1 0xb031
private theorem box14881_12_gram21_checked : box14881_12_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram21_run (by decide +kernel)

private theorem box14881_12_gram22_run : box14881_12_gram20_right.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram20_right :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram20_right

private def box14881_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram20_right 0 0 1 11 (110821324795344) false).map Grid.toRows)
private def box14881_12_gram22_left : Option (Grid 12) := box14881_12_gram22_leftRows.map Grid.ofRows
private theorem box14881_12_gram22_left_eq : splitChild? row14881Orientation.signs box14881_12_gram20_right 0 0 1 11 (110821324795344) false = box14881_12_gram22_left := by decide +kernel

private def box14881_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram20_right 0 0 1 11 (110821324795344) true).map Grid.toRows)
private def box14881_12_gram22_right : Option (Grid 12) := box14881_12_gram22_rightRows.map Grid.ofRows
private theorem box14881_12_gram22_right_eq : splitChild? row14881Orientation.signs box14881_12_gram20_right 0 0 1 11 (110821324795344) true = box14881_12_gram22_right := by decide +kernel

private def box14881_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram22_left.bind (run row14881Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box14881_12_gram23_run0 : Option (Grid 12) := box14881_12_gram23_run0Rows.map Grid.ofRows
private theorem box14881_12_gram23_run0_eq : (box14881_12_gram22_left.bind (run row14881Orientation.signs 1 0x43b1)) = box14881_12_gram23_run0 := by decide +kernel

private theorem box14881_12_gram23_run : box14881_12_gram22_left.bind (run row14881Orientation.signs 1 0x43b1) = box14881_12_gram23_run0 :=
  box14881_12_gram23_run0_eq

private def box14881_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram23_run0 0 0 3 11 (-103707673071869) false).map Grid.toRows)
private def box14881_12_gram23_left : Option (Grid 12) := box14881_12_gram23_leftRows.map Grid.ofRows
private theorem box14881_12_gram23_left_eq : splitChild? row14881Orientation.signs box14881_12_gram23_run0 0 0 3 11 (-103707673071869) false = box14881_12_gram23_left := by decide +kernel

private def box14881_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram23_run0 0 0 3 11 (-103707673071869) true).map Grid.toRows)
private def box14881_12_gram23_right : Option (Grid 12) := box14881_12_gram23_rightRows.map Grid.ofRows
private theorem box14881_12_gram23_right_eq : splitChild? row14881Orientation.signs box14881_12_gram23_run0 0 0 3 11 (-103707673071869) true = box14881_12_gram23_right := by decide +kernel

private def box14881_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram23_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_12_gram24_run0 : Option (Grid 12) := box14881_12_gram24_run0Rows.map Grid.ofRows
private theorem box14881_12_gram24_run0_eq : (box14881_12_gram23_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_12_gram24_run0 := by decide +kernel

private theorem box14881_12_gram24_run : box14881_12_gram23_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_12_gram24_run0 :=
  box14881_12_gram24_run0_eq

def box14881_12_gram24 : Tree 12 := .close 1 0xb031
private theorem box14881_12_gram24_checked : box14881_12_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram24_run (by decide +kernel)

private def box14881_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram23_right.bind (run row14881Orientation.signs 32 0x643242b132b0213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0218032b882b56375b253659240b192b032b0b253b052321081939173507321b02130321096b7639795b375b39783b083807321b053b8928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_12_gram25_run0 : Option (Grid 12) := box14881_12_gram25_run0Rows.map Grid.ofRows
private theorem box14881_12_gram25_run0_eq : (box14881_12_gram23_right.bind (run row14881Orientation.signs 32 0x643242b132b0213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0218032b882b56375b253659240b192b032b0b253b052321081939173507321b02130321096b7639795b375b39783b083807321b053b8928587b395b392b3b093b983b073)) = box14881_12_gram25_run0 := by decide +kernel

private def box14881_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram25_run0.bind (run row14881Orientation.signs 25 0x643242b132b0213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0218032b8))).map Grid.toRows)
private def box14881_12_gram25_run32 : Option (Grid 12) := box14881_12_gram25_run32Rows.map Grid.ofRows
private theorem box14881_12_gram25_run32_eq : (box14881_12_gram25_run0.bind (run row14881Orientation.signs 25 0x643242b132b0213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0218032b8)) = box14881_12_gram25_run32 := by decide +kernel

private theorem box14881_12_gram25_run : box14881_12_gram23_right.bind (run row14881Orientation.signs 57 0x643242b132b0213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0218032b882b56375b253659240b192b032b0b253b052321081939173507321b02130321096b7639795b375b39783b083807321b053b8928587b395b392b3b093b983b073) = box14881_12_gram25_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x643242b132b0213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0218032b882b56375b253659240b192b032b0b253b052321081939173507321b02130321096b7639795b375b39783b083807321b053b8928587b395b392b3b093b983b073 box14881_12_gram25_run0_eq (box14881_12_gram25_run32_eq)

def box14881_12_gram25 : Tree 12 := .close 57 0x643242b132b0213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0218032b882b56375b253659240b192b032b0b253b052321081939173507321b02130321096b7639795b375b39783b083807321b053b8928587b395b392b3b093b983b073
private theorem box14881_12_gram25_checked : box14881_12_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram25_run (by decide +kernel)

def box14881_12_gram23 : Tree 12 := .split 1 0x43b1 3 11 (-103707673071869) box14881_12_gram24 box14881_12_gram25
private theorem box14881_12_gram23_checked : box14881_12_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram23_run box14881_12_gram23_left_eq box14881_12_gram23_right_eq box14881_12_gram24_checked box14881_12_gram25_checked

private def box14881_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram22_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_12_gram26_run0 : Option (Grid 12) := box14881_12_gram26_run0Rows.map Grid.ofRows
private theorem box14881_12_gram26_run0_eq : (box14881_12_gram22_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_12_gram26_run0 := by decide +kernel

private theorem box14881_12_gram26_run : box14881_12_gram22_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_12_gram26_run0 :=
  box14881_12_gram26_run0_eq

def box14881_12_gram26 : Tree 12 := .close 1 0xb031
private theorem box14881_12_gram26_checked : box14881_12_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram26_run (by decide +kernel)

def box14881_12_gram22 : Tree 12 := .split 0 0x0 1 11 (110821324795344) box14881_12_gram23 box14881_12_gram26
private theorem box14881_12_gram22_checked : box14881_12_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram22_run box14881_12_gram22_left_eq box14881_12_gram22_right_eq box14881_12_gram23_checked box14881_12_gram26_checked

def box14881_12_gram20 : Tree 12 := .split 0 0x0 3 11 (-113242480058848) box14881_12_gram21 box14881_12_gram22
private theorem box14881_12_gram20_checked : box14881_12_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram20_run box14881_12_gram20_left_eq box14881_12_gram20_right_eq box14881_12_gram21_checked box14881_12_gram22_checked

private def box14881_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram19_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_12_gram27_run0 : Option (Grid 12) := box14881_12_gram27_run0Rows.map Grid.ofRows
private theorem box14881_12_gram27_run0_eq : (box14881_12_gram19_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_12_gram27_run0 := by decide +kernel

private theorem box14881_12_gram27_run : box14881_12_gram19_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_12_gram27_run0 :=
  box14881_12_gram27_run0_eq

def box14881_12_gram27 : Tree 12 := .close 1 0xb031
private theorem box14881_12_gram27_checked : box14881_12_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram27_run (by decide +kernel)

def box14881_12_gram19 : Tree 12 := .split 0 0x0 1 11 (120506831351282) box14881_12_gram20 box14881_12_gram27
theorem box14881_12_gram19_checked : box14881_12_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram19_run box14881_12_gram19_left_eq box14881_12_gram19_right_eq box14881_12_gram20_checked box14881_12_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
