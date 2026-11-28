module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_14_gram25_run : box14881_14_gram24_left.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram24_left :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram24_left

private def box14881_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram24_left 0 0 3 11 (-114662326253798) false).map Grid.toRows)
private def box14881_14_gram25_left : Option (Grid 12) := box14881_14_gram25_leftRows.map Grid.ofRows
private theorem box14881_14_gram25_left_eq : splitChild? row14881Orientation.signs box14881_14_gram24_left 0 0 3 11 (-114662326253798) false = box14881_14_gram25_left := by decide +kernel

private def box14881_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram24_left 0 0 3 11 (-114662326253798) true).map Grid.toRows)
private def box14881_14_gram25_right : Option (Grid 12) := box14881_14_gram25_rightRows.map Grid.ofRows
private theorem box14881_14_gram25_right_eq : splitChild? row14881Orientation.signs box14881_14_gram24_left 0 0 3 11 (-114662326253798) true = box14881_14_gram25_right := by decide +kernel

private def box14881_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram25_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_14_gram26_run0 : Option (Grid 12) := box14881_14_gram26_run0Rows.map Grid.ofRows
private theorem box14881_14_gram26_run0_eq : (box14881_14_gram25_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_14_gram26_run0 := by decide +kernel

private theorem box14881_14_gram26_run : box14881_14_gram25_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_14_gram26_run0 :=
  box14881_14_gram26_run0_eq

def box14881_14_gram26 : Tree 12 := .close 1 0xb031
private theorem box14881_14_gram26_checked : box14881_14_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram26_run (by decide +kernel)

private theorem box14881_14_gram27_run : box14881_14_gram25_right.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram25_right :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram25_right

private def box14881_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram25_right 0 0 1 11 (115142675115281) false).map Grid.toRows)
private def box14881_14_gram27_left : Option (Grid 12) := box14881_14_gram27_leftRows.map Grid.ofRows
private theorem box14881_14_gram27_left_eq : splitChild? row14881Orientation.signs box14881_14_gram25_right 0 0 1 11 (115142675115281) false = box14881_14_gram27_left := by decide +kernel

private def box14881_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram25_right 0 0 1 11 (115142675115281) true).map Grid.toRows)
private def box14881_14_gram27_right : Option (Grid 12) := box14881_14_gram27_rightRows.map Grid.ofRows
private theorem box14881_14_gram27_right_eq : splitChild? row14881Orientation.signs box14881_14_gram25_right 0 0 1 11 (115142675115281) true = box14881_14_gram27_right := by decide +kernel

private def box14881_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram27_left.bind (run row14881Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box14881_14_gram28_run0 : Option (Grid 12) := box14881_14_gram28_run0Rows.map Grid.ofRows
private theorem box14881_14_gram28_run0_eq : (box14881_14_gram27_left.bind (run row14881Orientation.signs 1 0x43b1)) = box14881_14_gram28_run0 := by decide +kernel

private theorem box14881_14_gram28_run : box14881_14_gram27_left.bind (run row14881Orientation.signs 1 0x43b1) = box14881_14_gram28_run0 :=
  box14881_14_gram28_run0_eq

private def box14881_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram28_run0 0 0 3 11 (-105195616704927) false).map Grid.toRows)
private def box14881_14_gram28_left : Option (Grid 12) := box14881_14_gram28_leftRows.map Grid.ofRows
private theorem box14881_14_gram28_left_eq : splitChild? row14881Orientation.signs box14881_14_gram28_run0 0 0 3 11 (-105195616704927) false = box14881_14_gram28_left := by decide +kernel

private def box14881_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram28_run0 0 0 3 11 (-105195616704927) true).map Grid.toRows)
private def box14881_14_gram28_right : Option (Grid 12) := box14881_14_gram28_rightRows.map Grid.ofRows
private theorem box14881_14_gram28_right_eq : splitChild? row14881Orientation.signs box14881_14_gram28_run0 0 0 3 11 (-105195616704927) true = box14881_14_gram28_right := by decide +kernel

private def box14881_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram28_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_14_gram29_run0 : Option (Grid 12) := box14881_14_gram29_run0Rows.map Grid.ofRows
private theorem box14881_14_gram29_run0_eq : (box14881_14_gram28_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_14_gram29_run0 := by decide +kernel

private theorem box14881_14_gram29_run : box14881_14_gram28_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_14_gram29_run0 :=
  box14881_14_gram29_run0_eq

def box14881_14_gram29 : Tree 12 := .close 1 0xb031
private theorem box14881_14_gram29_checked : box14881_14_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram29_run (by decide +kernel)

private def box14881_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram28_right.bind (run row14881Orientation.signs 32 0x3264426342b1218064a932b896b794a682b596756375b6536453b253653232b064a996756375b253653232b096b7b6756375b253659294b092b042b032b0948092b390b3b253b05254b14081321081935193917350732130321096b7639795b375b39783807321b053b8928587b395b3b093b983b073))).map Grid.toRows)
private def box14881_14_gram30_run0 : Option (Grid 12) := box14881_14_gram30_run0Rows.map Grid.ofRows
private theorem box14881_14_gram30_run0_eq : (box14881_14_gram28_right.bind (run row14881Orientation.signs 32 0x3264426342b1218064a932b896b794a682b596756375b6536453b253653232b064a996756375b253653232b096b7b6756375b253659294b092b042b032b0948092b390b3b253b05254b14081321081935193917350732130321096b7639795b375b39783807321b053b8928587b395b3b093b983b073)) = box14881_14_gram30_run0 := by decide +kernel

private def box14881_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram30_run0.bind (run row14881Orientation.signs 27 0x3264426342b1218064a932b896b794a682b596756375b6536453b253653232b064a996756375b253653232b096b7b6756375b2536592))).map Grid.toRows)
private def box14881_14_gram30_run32 : Option (Grid 12) := box14881_14_gram30_run32Rows.map Grid.ofRows
private theorem box14881_14_gram30_run32_eq : (box14881_14_gram30_run0.bind (run row14881Orientation.signs 27 0x3264426342b1218064a932b896b794a682b596756375b6536453b253653232b064a996756375b253653232b096b7b6756375b2536592)) = box14881_14_gram30_run32 := by decide +kernel

private theorem box14881_14_gram30_run : box14881_14_gram28_right.bind (run row14881Orientation.signs 59 0x3264426342b1218064a932b896b794a682b596756375b6536453b253653232b064a996756375b253653232b096b7b6756375b253659294b092b042b032b0948092b390b3b253b05254b14081321081935193917350732130321096b7639795b375b39783807321b053b8928587b395b3b093b983b073) = box14881_14_gram30_run32 :=
  run_from_eq row14881Orientation.signs 32 27 0x3264426342b1218064a932b896b794a682b596756375b6536453b253653232b064a996756375b253653232b096b7b6756375b253659294b092b042b032b0948092b390b3b253b05254b14081321081935193917350732130321096b7639795b375b39783807321b053b8928587b395b3b093b983b073 box14881_14_gram30_run0_eq (box14881_14_gram30_run32_eq)

def box14881_14_gram30 : Tree 12 := .close 59 0x3264426342b1218064a932b896b794a682b596756375b6536453b253653232b064a996756375b253653232b096b7b6756375b253659294b092b042b032b0948092b390b3b253b05254b14081321081935193917350732130321096b7639795b375b39783807321b053b8928587b395b3b093b983b073
private theorem box14881_14_gram30_checked : box14881_14_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram30_run (by decide +kernel)

def box14881_14_gram28 : Tree 12 := .split 1 0x43b1 3 11 (-105195616704927) box14881_14_gram29 box14881_14_gram30
private theorem box14881_14_gram28_checked : box14881_14_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram28_run box14881_14_gram28_left_eq box14881_14_gram28_right_eq box14881_14_gram29_checked box14881_14_gram30_checked

private def box14881_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram27_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_14_gram31_run0 : Option (Grid 12) := box14881_14_gram31_run0Rows.map Grid.ofRows
private theorem box14881_14_gram31_run0_eq : (box14881_14_gram27_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_14_gram31_run0 := by decide +kernel

private theorem box14881_14_gram31_run : box14881_14_gram27_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_14_gram31_run0 :=
  box14881_14_gram31_run0_eq

def box14881_14_gram31 : Tree 12 := .close 1 0xb031
private theorem box14881_14_gram31_checked : box14881_14_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram31_run (by decide +kernel)

def box14881_14_gram27 : Tree 12 := .split 0 0x0 1 11 (115142675115281) box14881_14_gram28 box14881_14_gram31
private theorem box14881_14_gram27_checked : box14881_14_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram27_run box14881_14_gram27_left_eq box14881_14_gram27_right_eq box14881_14_gram28_checked box14881_14_gram31_checked

def box14881_14_gram25 : Tree 12 := .split 0 0x0 3 11 (-114662326253798) box14881_14_gram26 box14881_14_gram27
theorem box14881_14_gram25_checked : box14881_14_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram25_run box14881_14_gram25_left_eq box14881_14_gram25_right_eq box14881_14_gram26_checked box14881_14_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
