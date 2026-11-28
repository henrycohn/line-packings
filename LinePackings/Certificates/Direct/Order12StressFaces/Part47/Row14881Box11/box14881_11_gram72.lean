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
private def box14881_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram26_right.bind (run row14881Orientation.signs 4 0xb397978387b1b041))).map Grid.toRows)
private def box14881_11_gram72_run0 : Option (Grid 12) := box14881_11_gram72_run0Rows.map Grid.ofRows
private theorem box14881_11_gram72_run0_eq : (box14881_11_gram26_right.bind (run row14881Orientation.signs 4 0xb397978387b1b041)) = box14881_11_gram72_run0 := by decide +kernel

private theorem box14881_11_gram72_run : box14881_11_gram26_right.bind (run row14881Orientation.signs 4 0xb397978387b1b041) = box14881_11_gram72_run0 :=
  box14881_11_gram72_run0_eq

private def box14881_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram72_run0 0 0 3 11 (-76099694044084) false).map Grid.toRows)
private def box14881_11_gram72_left : Option (Grid 12) := box14881_11_gram72_leftRows.map Grid.ofRows
private theorem box14881_11_gram72_left_eq : splitChild? row14881Orientation.signs box14881_11_gram72_run0 0 0 3 11 (-76099694044084) false = box14881_11_gram72_left := by decide +kernel

private def box14881_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram72_run0 0 0 3 11 (-76099694044084) true).map Grid.toRows)
private def box14881_11_gram72_right : Option (Grid 12) := box14881_11_gram72_rightRows.map Grid.ofRows
private theorem box14881_11_gram72_right_eq : splitChild? row14881Orientation.signs box14881_11_gram72_run0 0 0 3 11 (-76099694044084) true = box14881_11_gram72_right := by decide +kernel

private def box14881_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram72_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_11_gram73_run0 : Option (Grid 12) := box14881_11_gram73_run0Rows.map Grid.ofRows
private theorem box14881_11_gram73_run0_eq : (box14881_11_gram72_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_11_gram73_run0 := by decide +kernel

private theorem box14881_11_gram73_run : box14881_11_gram72_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_11_gram73_run0 :=
  box14881_11_gram73_run0_eq

def box14881_11_gram73 : Tree 12 := .close 1 0xb031
private theorem box14881_11_gram73_checked : box14881_11_gram73.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram73_run (by decide +kernel)

private def box14881_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram72_right.bind (run row14881Orientation.signs 29 0xa598b397978387b3b397978387b3b3979783b29587b395b392b392b0b397b097b29595b392b3978392b053b7b397b097928597b387b395b3b973))).map Grid.toRows)
private def box14881_11_gram74_run0 : Option (Grid 12) := box14881_11_gram74_run0Rows.map Grid.ofRows
private theorem box14881_11_gram74_run0_eq : (box14881_11_gram72_right.bind (run row14881Orientation.signs 29 0xa598b397978387b3b397978387b3b3979783b29587b395b392b392b0b397b097b29595b392b3978392b053b7b397b097928597b387b395b3b973)) = box14881_11_gram74_run0 := by decide +kernel

private theorem box14881_11_gram74_run : box14881_11_gram72_right.bind (run row14881Orientation.signs 29 0xa598b397978387b3b397978387b3b3979783b29587b395b392b392b0b397b097b29595b392b3978392b053b7b397b097928597b387b395b3b973) = box14881_11_gram74_run0 :=
  box14881_11_gram74_run0_eq

private def box14881_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram74_run0 0 0 1 11 (141681009208475) false).map Grid.toRows)
private def box14881_11_gram74_left : Option (Grid 12) := box14881_11_gram74_leftRows.map Grid.ofRows
private theorem box14881_11_gram74_left_eq : splitChild? row14881Orientation.signs box14881_11_gram74_run0 0 0 1 11 (141681009208475) false = box14881_11_gram74_left := by decide +kernel

private def box14881_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram74_run0 0 0 1 11 (141681009208475) true).map Grid.toRows)
private def box14881_11_gram74_right : Option (Grid 12) := box14881_11_gram74_rightRows.map Grid.ofRows
private theorem box14881_11_gram74_right_eq : splitChild? row14881Orientation.signs box14881_11_gram74_run0 0 0 1 11 (141681009208475) true = box14881_11_gram74_right := by decide +kernel

private def box14881_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram74_left.bind (run row14881Orientation.signs 2 0x32b0b031))).map Grid.toRows)
private def box14881_11_gram75_run0 : Option (Grid 12) := box14881_11_gram75_run0Rows.map Grid.ofRows
private theorem box14881_11_gram75_run0_eq : (box14881_11_gram74_left.bind (run row14881Orientation.signs 2 0x32b0b031)) = box14881_11_gram75_run0 := by decide +kernel

private theorem box14881_11_gram75_run : box14881_11_gram74_left.bind (run row14881Orientation.signs 2 0x32b0b031) = box14881_11_gram75_run0 :=
  box14881_11_gram75_run0_eq

private def box14881_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram75_run0 0 0 3 11 (-69941822401077) false).map Grid.toRows)
private def box14881_11_gram75_left : Option (Grid 12) := box14881_11_gram75_leftRows.map Grid.ofRows
private theorem box14881_11_gram75_left_eq : splitChild? row14881Orientation.signs box14881_11_gram75_run0 0 0 3 11 (-69941822401077) false = box14881_11_gram75_left := by decide +kernel

private def box14881_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram75_run0 0 0 3 11 (-69941822401077) true).map Grid.toRows)
private def box14881_11_gram75_right : Option (Grid 12) := box14881_11_gram75_rightRows.map Grid.ofRows
private theorem box14881_11_gram75_right_eq : splitChild? row14881Orientation.signs box14881_11_gram75_run0 0 0 3 11 (-69941822401077) true = box14881_11_gram75_right := by decide +kernel

private def box14881_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram75_left.bind (run row14881Orientation.signs 21 0xa276a795a29595b37253a543a59292b032b075b853b8a39495b394b354b392b390b3b983b25343b1b031))).map Grid.toRows)
private def box14881_11_gram76_run0 : Option (Grid 12) := box14881_11_gram76_run0Rows.map Grid.ofRows
private theorem box14881_11_gram76_run0_eq : (box14881_11_gram75_left.bind (run row14881Orientation.signs 21 0xa276a795a29595b37253a543a59292b032b075b853b8a39495b394b354b392b390b3b983b25343b1b031)) = box14881_11_gram76_run0 := by decide +kernel

private theorem box14881_11_gram76_run : box14881_11_gram75_left.bind (run row14881Orientation.signs 21 0xa276a795a29595b37253a543a59292b032b075b853b8a39495b394b354b392b390b3b983b25343b1b031) = box14881_11_gram76_run0 :=
  box14881_11_gram76_run0_eq

def box14881_11_gram76 : Tree 12 := .close 21 0xa276a795a29595b37253a543a59292b032b075b853b8a39495b394b354b392b390b3b983b25343b1b031
private theorem box14881_11_gram76_checked : box14881_11_gram76.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram76_run (by decide +kernel)

private def box14881_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram75_right.bind (run row14881Orientation.signs 2 0xb38787b3))).map Grid.toRows)
private def box14881_11_gram77_run0 : Option (Grid 12) := box14881_11_gram77_run0Rows.map Grid.ofRows
private theorem box14881_11_gram77_run0_eq : (box14881_11_gram75_right.bind (run row14881Orientation.signs 2 0xb38787b3)) = box14881_11_gram77_run0 := by decide +kernel

private theorem box14881_11_gram77_run : box14881_11_gram75_right.bind (run row14881Orientation.signs 2 0xb38787b3) = box14881_11_gram77_run0 :=
  box14881_11_gram77_run0_eq

def box14881_11_gram77 : Tree 12 := .close 2 0xb38787b3
private theorem box14881_11_gram77_checked : box14881_11_gram77.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram77_run (by decide +kernel)

def box14881_11_gram75 : Tree 12 := .split 2 0x32b0b031 3 11 (-69941822401077) box14881_11_gram76 box14881_11_gram77
private theorem box14881_11_gram75_checked : box14881_11_gram75.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram75_run box14881_11_gram75_left_eq box14881_11_gram75_right_eq box14881_11_gram76_checked box14881_11_gram77_checked

private def box14881_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram74_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_11_gram78_run0 : Option (Grid 12) := box14881_11_gram78_run0Rows.map Grid.ofRows
private theorem box14881_11_gram78_run0_eq : (box14881_11_gram74_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_11_gram78_run0 := by decide +kernel

private theorem box14881_11_gram78_run : box14881_11_gram74_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_11_gram78_run0 :=
  box14881_11_gram78_run0_eq

def box14881_11_gram78 : Tree 12 := .close 1 0xb031
private theorem box14881_11_gram78_checked : box14881_11_gram78.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram78_run (by decide +kernel)

def box14881_11_gram74 : Tree 12 := .split 29 0xa598b397978387b3b397978387b3b3979783b29587b395b392b392b0b397b097b29595b392b3978392b053b7b397b097928597b387b395b3b973 1 11 (141681009208475) box14881_11_gram75 box14881_11_gram78
private theorem box14881_11_gram74_checked : box14881_11_gram74.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram74_run box14881_11_gram74_left_eq box14881_11_gram74_right_eq box14881_11_gram75_checked box14881_11_gram78_checked

def box14881_11_gram72 : Tree 12 := .split 4 0xb397978387b1b041 3 11 (-76099694044084) box14881_11_gram73 box14881_11_gram74
theorem box14881_11_gram72_checked : box14881_11_gram72.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram72_run box14881_11_gram72_left_eq box14881_11_gram72_right_eq box14881_11_gram73_checked box14881_11_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
