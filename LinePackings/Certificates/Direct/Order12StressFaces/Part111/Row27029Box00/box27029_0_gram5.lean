module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.Bounds

/-! # Gram checks for row 27029 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram4_left.bind (run row27029Orientation.signs 2 0xa051a1b8))).map Grid.toRows)
private def box27029_0_gram5_run0 : Option (Grid 12) := box27029_0_gram5_run0Rows.map Grid.ofRows
private theorem box27029_0_gram5_run0_eq : (box27029_0_gram4_left.bind (run row27029Orientation.signs 2 0xa051a1b8)) = box27029_0_gram5_run0 := by decide +kernel

private theorem box27029_0_gram5_run : box27029_0_gram4_left.bind (run row27029Orientation.signs 2 0xa051a1b8) = box27029_0_gram5_run0 :=
  box27029_0_gram5_run0_eq

private def box27029_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram5_run0 0 0 3 11 (-57704889021029) false).map Grid.toRows)
private def box27029_0_gram5_left : Option (Grid 12) := box27029_0_gram5_leftRows.map Grid.ofRows
private theorem box27029_0_gram5_left_eq : splitChild? row27029Orientation.signs box27029_0_gram5_run0 0 0 3 11 (-57704889021029) false = box27029_0_gram5_left := by decide +kernel

private def box27029_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram5_run0 0 0 3 11 (-57704889021029) true).map Grid.toRows)
private def box27029_0_gram5_right : Option (Grid 12) := box27029_0_gram5_rightRows.map Grid.ofRows
private theorem box27029_0_gram5_right_eq : splitChild? row27029Orientation.signs box27029_0_gram5_run0 0 0 3 11 (-57704889021029) true = box27029_0_gram5_right := by decide +kernel

private def box27029_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram5_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_0_gram6_run0 : Option (Grid 12) := box27029_0_gram6_run0Rows.map Grid.ofRows
private theorem box27029_0_gram6_run0_eq : (box27029_0_gram5_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_0_gram6_run0 := by decide +kernel

private theorem box27029_0_gram6_run : box27029_0_gram5_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_0_gram6_run0 :=
  box27029_0_gram6_run0_eq

private def box27029_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram6_run0 0 0 1 11 (76331272240915) false).map Grid.toRows)
private def box27029_0_gram6_left : Option (Grid 12) := box27029_0_gram6_leftRows.map Grid.ofRows
private theorem box27029_0_gram6_left_eq : splitChild? row27029Orientation.signs box27029_0_gram6_run0 0 0 1 11 (76331272240915) false = box27029_0_gram6_left := by decide +kernel

private def box27029_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram6_run0 0 0 1 11 (76331272240915) true).map Grid.toRows)
private def box27029_0_gram6_right : Option (Grid 12) := box27029_0_gram6_rightRows.map Grid.ofRows
private theorem box27029_0_gram6_right_eq : splitChild? row27029Orientation.signs box27029_0_gram6_run0 0 0 1 11 (76331272240915) true = box27029_0_gram6_right := by decide +kernel

private def box27029_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram6_left.bind (run row27029Orientation.signs 10 0xa041a431a031a3b8a8b7a1b771b5ba75b781b751))).map Grid.toRows)
private def box27029_0_gram7_run0 : Option (Grid 12) := box27029_0_gram7_run0Rows.map Grid.ofRows
private theorem box27029_0_gram7_run0_eq : (box27029_0_gram6_left.bind (run row27029Orientation.signs 10 0xa041a431a031a3b8a8b7a1b771b5ba75b781b751)) = box27029_0_gram7_run0 := by decide +kernel

private theorem box27029_0_gram7_run : box27029_0_gram6_left.bind (run row27029Orientation.signs 10 0xa041a431a031a3b8a8b7a1b771b5ba75b781b751) = box27029_0_gram7_run0 :=
  box27029_0_gram7_run0_eq

def box27029_0_gram7 : Tree 12 := .close 10 0xa041a431a031a3b8a8b7a1b771b5ba75b781b751
private theorem box27029_0_gram7_checked : box27029_0_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram7_run (by decide +kernel)

private def box27029_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram6_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_0_gram8_run0 : Option (Grid 12) := box27029_0_gram8_run0Rows.map Grid.ofRows
private theorem box27029_0_gram8_run0_eq : (box27029_0_gram6_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_0_gram8_run0 := by decide +kernel

private theorem box27029_0_gram8_run : box27029_0_gram6_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_0_gram8_run0 :=
  box27029_0_gram8_run0_eq

private def box27029_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram8_run0 0 0 3 11 (-79752394494588) false).map Grid.toRows)
private def box27029_0_gram8_left : Option (Grid 12) := box27029_0_gram8_leftRows.map Grid.ofRows
private theorem box27029_0_gram8_left_eq : splitChild? row27029Orientation.signs box27029_0_gram8_run0 0 0 3 11 (-79752394494588) false = box27029_0_gram8_left := by decide +kernel

private def box27029_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram8_run0 0 0 3 11 (-79752394494588) true).map Grid.toRows)
private def box27029_0_gram8_right : Option (Grid 12) := box27029_0_gram8_rightRows.map Grid.ofRows
private theorem box27029_0_gram8_right_eq : splitChild? row27029Orientation.signs box27029_0_gram8_run0 0 0 3 11 (-79752394494588) true = box27029_0_gram8_right := by decide +kernel

private def box27029_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram8_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483))).map Grid.toRows)
private def box27029_0_gram9_run0 : Option (Grid 12) := box27029_0_gram9_run0Rows.map Grid.ofRows
private theorem box27029_0_gram9_run0_eq : (box27029_0_gram8_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483)) = box27029_0_gram9_run0 := by decide +kernel

private theorem box27029_0_gram9_run : box27029_0_gram8_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483) = box27029_0_gram9_run0 :=
  box27029_0_gram9_run0_eq

private def box27029_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram9_run0 0 0 1 11 (97190095696620) false).map Grid.toRows)
private def box27029_0_gram9_left : Option (Grid 12) := box27029_0_gram9_leftRows.map Grid.ofRows
private theorem box27029_0_gram9_left_eq : splitChild? row27029Orientation.signs box27029_0_gram9_run0 0 0 1 11 (97190095696620) false = box27029_0_gram9_left := by decide +kernel

private def box27029_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram9_run0 0 0 1 11 (97190095696620) true).map Grid.toRows)
private def box27029_0_gram9_right : Option (Grid 12) := box27029_0_gram9_rightRows.map Grid.ofRows
private theorem box27029_0_gram9_right_eq : splitChild? row27029Orientation.signs box27029_0_gram9_run0 0 0 1 11 (97190095696620) true = box27029_0_gram9_right := by decide +kernel

private def box27029_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram9_left.bind (run row27029Orientation.signs 13 0x31a4a4b3a341a4b0b4a0a1b8ba7581b3a0b1b781b751b431b031))).map Grid.toRows)
private def box27029_0_gram10_run0 : Option (Grid 12) := box27029_0_gram10_run0Rows.map Grid.ofRows
private theorem box27029_0_gram10_run0_eq : (box27029_0_gram9_left.bind (run row27029Orientation.signs 13 0x31a4a4b3a341a4b0b4a0a1b8ba7581b3a0b1b781b751b431b031)) = box27029_0_gram10_run0 := by decide +kernel

private theorem box27029_0_gram10_run : box27029_0_gram9_left.bind (run row27029Orientation.signs 13 0x31a4a4b3a341a4b0b4a0a1b8ba7581b3a0b1b781b751b431b031) = box27029_0_gram10_run0 :=
  box27029_0_gram10_run0_eq

def box27029_0_gram10 : Tree 12 := .close 13 0x31a4a4b3a341a4b0b4a0a1b8ba7581b3a0b1b781b751b431b031
private theorem box27029_0_gram10_checked : box27029_0_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram10_run (by decide +kernel)

private def box27029_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram9_right.bind (run row27029Orientation.signs 12 0xa341a3b4a4b3a153a341a4b0b4a0b043a0b1b051b431b031))).map Grid.toRows)
private def box27029_0_gram11_run0 : Option (Grid 12) := box27029_0_gram11_run0Rows.map Grid.ofRows
private theorem box27029_0_gram11_run0_eq : (box27029_0_gram9_right.bind (run row27029Orientation.signs 12 0xa341a3b4a4b3a153a341a4b0b4a0b043a0b1b051b431b031)) = box27029_0_gram11_run0 := by decide +kernel

private theorem box27029_0_gram11_run : box27029_0_gram9_right.bind (run row27029Orientation.signs 12 0xa341a3b4a4b3a153a341a4b0b4a0b043a0b1b051b431b031) = box27029_0_gram11_run0 :=
  box27029_0_gram11_run0_eq

def box27029_0_gram11 : Tree 12 := .close 12 0xa341a3b4a4b3a153a341a4b0b4a0b043a0b1b051b431b031
private theorem box27029_0_gram11_checked : box27029_0_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram11_run (by decide +kernel)

def box27029_0_gram9 : Tree 12 := .split 3 0xa053a3b8b483 1 11 (97190095696620) box27029_0_gram10 box27029_0_gram11
private theorem box27029_0_gram9_checked : box27029_0_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram9_run box27029_0_gram9_left_eq box27029_0_gram9_right_eq box27029_0_gram10_checked box27029_0_gram11_checked

private def box27029_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram8_right.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_0_gram12_run0 : Option (Grid 12) := box27029_0_gram12_run0Rows.map Grid.ofRows
private theorem box27029_0_gram12_run0_eq : (box27029_0_gram8_right.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_0_gram12_run0 := by decide +kernel

private theorem box27029_0_gram12_run : box27029_0_gram8_right.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_0_gram12_run0 :=
  box27029_0_gram12_run0_eq

private def box27029_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram12_run0 0 0 1 11 (97190095696620) false).map Grid.toRows)
private def box27029_0_gram12_left : Option (Grid 12) := box27029_0_gram12_leftRows.map Grid.ofRows
private theorem box27029_0_gram12_left_eq : splitChild? row27029Orientation.signs box27029_0_gram12_run0 0 0 1 11 (97190095696620) false = box27029_0_gram12_left := by decide +kernel

private def box27029_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram12_run0 0 0 1 11 (97190095696620) true).map Grid.toRows)
private def box27029_0_gram12_right : Option (Grid 12) := box27029_0_gram12_rightRows.map Grid.ofRows
private theorem box27029_0_gram12_right_eq : splitChild? row27029Orientation.signs box27029_0_gram12_run0 0 0 1 11 (97190095696620) true = box27029_0_gram12_right := by decide +kernel

private def box27029_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram12_left.bind (run row27029Orientation.signs 14 0x41a3a341a431a3b8ba75a4b3b781b751a451b431b430a1b881b3b031))).map Grid.toRows)
private def box27029_0_gram13_run0 : Option (Grid 12) := box27029_0_gram13_run0Rows.map Grid.ofRows
private theorem box27029_0_gram13_run0_eq : (box27029_0_gram12_left.bind (run row27029Orientation.signs 14 0x41a3a341a431a3b8ba75a4b3b781b751a451b431b430a1b881b3b031)) = box27029_0_gram13_run0 := by decide +kernel

private theorem box27029_0_gram13_run : box27029_0_gram12_left.bind (run row27029Orientation.signs 14 0x41a3a341a431a3b8ba75a4b3b781b751a451b431b430a1b881b3b031) = box27029_0_gram13_run0 :=
  box27029_0_gram13_run0_eq

def box27029_0_gram13 : Tree 12 := .close 14 0x41a3a341a431a3b8ba75a4b3b781b751a451b431b430a1b881b3b031
private theorem box27029_0_gram13_checked : box27029_0_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram13_run (by decide +kernel)

private def box27029_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram12_right.bind (run row27029Orientation.signs 8 0x804384b3b451541050b1b051b431b031))).map Grid.toRows)
private def box27029_0_gram14_run0 : Option (Grid 12) := box27029_0_gram14_run0Rows.map Grid.ofRows
private theorem box27029_0_gram14_run0_eq : (box27029_0_gram12_right.bind (run row27029Orientation.signs 8 0x804384b3b451541050b1b051b431b031)) = box27029_0_gram14_run0 := by decide +kernel

private theorem box27029_0_gram14_run : box27029_0_gram12_right.bind (run row27029Orientation.signs 8 0x804384b3b451541050b1b051b431b031) = box27029_0_gram14_run0 :=
  box27029_0_gram14_run0_eq

private def box27029_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram14_run0 0 0 3 11 (-68728641757809) false).map Grid.toRows)
private def box27029_0_gram14_left : Option (Grid 12) := box27029_0_gram14_leftRows.map Grid.ofRows
private theorem box27029_0_gram14_left_eq : splitChild? row27029Orientation.signs box27029_0_gram14_run0 0 0 3 11 (-68728641757809) false = box27029_0_gram14_left := by decide +kernel

private def box27029_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram14_run0 0 0 3 11 (-68728641757809) true).map Grid.toRows)
private def box27029_0_gram14_right : Option (Grid 12) := box27029_0_gram14_rightRows.map Grid.ofRows
private theorem box27029_0_gram14_right_eq : splitChild? row27029Orientation.signs box27029_0_gram14_run0 0 0 3 11 (-68728641757809) true = box27029_0_gram14_right := by decide +kernel

private def box27029_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram14_left.bind (run row27029Orientation.signs 18 0x81a4a184a4b384b3b4a3a143a341b431a4b0b410a3b8a1b881b3b053a053b04353b1b431))).map Grid.toRows)
private def box27029_0_gram15_run0 : Option (Grid 12) := box27029_0_gram15_run0Rows.map Grid.ofRows
private theorem box27029_0_gram15_run0_eq : (box27029_0_gram14_left.bind (run row27029Orientation.signs 18 0x81a4a184a4b384b3b4a3a143a341b431a4b0b410a3b8a1b881b3b053a053b04353b1b431)) = box27029_0_gram15_run0 := by decide +kernel

private theorem box27029_0_gram15_run : box27029_0_gram14_left.bind (run row27029Orientation.signs 18 0x81a4a184a4b384b3b4a3a143a341b431a4b0b410a3b8a1b881b3b053a053b04353b1b431) = box27029_0_gram15_run0 :=
  box27029_0_gram15_run0_eq

def box27029_0_gram15 : Tree 12 := .close 18 0x81a4a184a4b384b3b4a3a143a341b431a4b0b410a3b8a1b881b3b053a053b04353b1b431
private theorem box27029_0_gram15_checked : box27029_0_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram15_run (by decide +kernel)

private def box27029_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram14_right.bind (run row27029Orientation.signs 16 0xb1a5ba43a143a341a431a480b410a3b8a1b884b381b3a0b380b3a0b1b431b031))).map Grid.toRows)
private def box27029_0_gram16_run0 : Option (Grid 12) := box27029_0_gram16_run0Rows.map Grid.ofRows
private theorem box27029_0_gram16_run0_eq : (box27029_0_gram14_right.bind (run row27029Orientation.signs 16 0xb1a5ba43a143a341a431a480b410a3b8a1b884b381b3a0b380b3a0b1b431b031)) = box27029_0_gram16_run0 := by decide +kernel

private theorem box27029_0_gram16_run : box27029_0_gram14_right.bind (run row27029Orientation.signs 16 0xb1a5ba43a143a341a431a480b410a3b8a1b884b381b3a0b380b3a0b1b431b031) = box27029_0_gram16_run0 :=
  box27029_0_gram16_run0_eq

def box27029_0_gram16 : Tree 12 := .close 16 0xb1a5ba43a143a341a431a480b410a3b8a1b884b381b3a0b380b3a0b1b431b031
private theorem box27029_0_gram16_checked : box27029_0_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram16_run (by decide +kernel)

def box27029_0_gram14 : Tree 12 := .split 8 0x804384b3b451541050b1b051b431b031 3 11 (-68728641757809) box27029_0_gram15 box27029_0_gram16
private theorem box27029_0_gram14_checked : box27029_0_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram14_run box27029_0_gram14_left_eq box27029_0_gram14_right_eq box27029_0_gram15_checked box27029_0_gram16_checked

def box27029_0_gram12 : Tree 12 := .split 1 0xa3b8 1 11 (97190095696620) box27029_0_gram13 box27029_0_gram14
private theorem box27029_0_gram12_checked : box27029_0_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram12_run box27029_0_gram12_left_eq box27029_0_gram12_right_eq box27029_0_gram13_checked box27029_0_gram14_checked

def box27029_0_gram8 : Tree 12 := .split 1 0xb051 3 11 (-79752394494588) box27029_0_gram9 box27029_0_gram12
private theorem box27029_0_gram8_checked : box27029_0_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram8_run box27029_0_gram8_left_eq box27029_0_gram8_right_eq box27029_0_gram9_checked box27029_0_gram12_checked

def box27029_0_gram6 : Tree 12 := .split 1 0xa3b5 1 11 (76331272240915) box27029_0_gram7 box27029_0_gram8
private theorem box27029_0_gram6_checked : box27029_0_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram6_run box27029_0_gram6_left_eq box27029_0_gram6_right_eq box27029_0_gram7_checked box27029_0_gram8_checked

private def box27029_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram5_right.bind (run row27029Orientation.signs 2 0xb052b253))).map Grid.toRows)
private def box27029_0_gram17_run0 : Option (Grid 12) := box27029_0_gram17_run0Rows.map Grid.ofRows
private theorem box27029_0_gram17_run0_eq : (box27029_0_gram5_right.bind (run row27029Orientation.signs 2 0xb052b253)) = box27029_0_gram17_run0 := by decide +kernel

private theorem box27029_0_gram17_run : box27029_0_gram5_right.bind (run row27029Orientation.signs 2 0xb052b253) = box27029_0_gram17_run0 :=
  box27029_0_gram17_run0_eq

private def box27029_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram17_run0 0 0 1 11 (76331272240915) false).map Grid.toRows)
private def box27029_0_gram17_left : Option (Grid 12) := box27029_0_gram17_leftRows.map Grid.ofRows
private theorem box27029_0_gram17_left_eq : splitChild? row27029Orientation.signs box27029_0_gram17_run0 0 0 1 11 (76331272240915) false = box27029_0_gram17_left := by decide +kernel

private def box27029_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram17_run0 0 0 1 11 (76331272240915) true).map Grid.toRows)
private def box27029_0_gram17_right : Option (Grid 12) := box27029_0_gram17_rightRows.map Grid.ofRows
private theorem box27029_0_gram17_right_eq : splitChild? row27029Orientation.signs box27029_0_gram17_run0 0 0 1 11 (76331272240915) true = box27029_0_gram17_right := by decide +kernel

private def box27029_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram17_left.bind (run row27029Orientation.signs 32 0x74808470746076408430741080ba64a9a4b8a8b7ba75a6b384b374b3637263526052a8b176b1a3b173b132b1a0b170b150b1b271b751b051b431b0315021321061baa1b771b561b521b5ba75b175b781b751b451))).map Grid.toRows)
private def box27029_0_gram18_run0 : Option (Grid 12) := box27029_0_gram18_run0Rows.map Grid.ofRows
private theorem box27029_0_gram18_run0_eq : (box27029_0_gram17_left.bind (run row27029Orientation.signs 32 0x74808470746076408430741080ba64a9a4b8a8b7ba75a6b384b374b3637263526052a8b176b1a3b173b132b1a0b170b150b1b271b751b051b431b0315021321061baa1b771b561b521b5ba75b175b781b751b451)) = box27029_0_gram18_run0 := by decide +kernel

private def box27029_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram18_run0.bind (run row27029Orientation.signs 10 0x74808470746076408430741080ba64a9a4b8a8b7))).map Grid.toRows)
private def box27029_0_gram18_run32 : Option (Grid 12) := box27029_0_gram18_run32Rows.map Grid.ofRows
private theorem box27029_0_gram18_run32_eq : (box27029_0_gram18_run0.bind (run row27029Orientation.signs 10 0x74808470746076408430741080ba64a9a4b8a8b7)) = box27029_0_gram18_run32 := by decide +kernel

private theorem box27029_0_gram18_run : box27029_0_gram17_left.bind (run row27029Orientation.signs 42 0x74808470746076408430741080ba64a9a4b8a8b7ba75a6b384b374b3637263526052a8b176b1a3b173b132b1a0b170b150b1b271b751b051b431b0315021321061baa1b771b561b521b5ba75b175b781b751b451) = box27029_0_gram18_run32 :=
  run_from_eq row27029Orientation.signs 32 10 0x74808470746076408430741080ba64a9a4b8a8b7ba75a6b384b374b3637263526052a8b176b1a3b173b132b1a0b170b150b1b271b751b051b431b0315021321061baa1b771b561b521b5ba75b175b781b751b451 box27029_0_gram18_run0_eq (box27029_0_gram18_run32_eq)

def box27029_0_gram18 : Tree 12 := .close 42 0x74808470746076408430741080ba64a9a4b8a8b7ba75a6b384b374b3637263526052a8b176b1a3b173b132b1a0b170b150b1b271b751b051b431b0315021321061baa1b771b561b521b5ba75b175b781b751b451
private theorem box27029_0_gram18_checked : box27029_0_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram18_run (by decide +kernel)

private def box27029_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram17_right.bind (run row27029Orientation.signs 2 0xb451b051))).map Grid.toRows)
private def box27029_0_gram19_run0 : Option (Grid 12) := box27029_0_gram19_run0Rows.map Grid.ofRows
private theorem box27029_0_gram19_run0_eq : (box27029_0_gram17_right.bind (run row27029Orientation.signs 2 0xb451b051)) = box27029_0_gram19_run0 := by decide +kernel

private theorem box27029_0_gram19_run : box27029_0_gram17_right.bind (run row27029Orientation.signs 2 0xb451b051) = box27029_0_gram19_run0 :=
  box27029_0_gram19_run0_eq

private def box27029_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram19_run0 0 0 3 11 (-35657383547470) false).map Grid.toRows)
private def box27029_0_gram19_left : Option (Grid 12) := box27029_0_gram19_leftRows.map Grid.ofRows
private theorem box27029_0_gram19_left_eq : splitChild? row27029Orientation.signs box27029_0_gram19_run0 0 0 3 11 (-35657383547470) false = box27029_0_gram19_left := by decide +kernel

private def box27029_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram19_run0 0 0 3 11 (-35657383547470) true).map Grid.toRows)
private def box27029_0_gram19_right : Option (Grid 12) := box27029_0_gram19_rightRows.map Grid.ofRows
private theorem box27029_0_gram19_right_eq : splitChild? row27029Orientation.signs box27029_0_gram19_run0 0 0 3 11 (-35657383547470) true = box27029_0_gram19_right := by decide +kernel

private theorem box27029_0_gram20_run : box27029_0_gram19_left.bind (run row27029Orientation.signs 0 0x0) = box27029_0_gram19_left :=
  run_from_zero row27029Orientation.signs 0 box27029_0_gram19_left

private def box27029_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram19_left 0 0 1 11 (97190095696620) false).map Grid.toRows)
private def box27029_0_gram20_left : Option (Grid 12) := box27029_0_gram20_leftRows.map Grid.ofRows
private theorem box27029_0_gram20_left_eq : splitChild? row27029Orientation.signs box27029_0_gram19_left 0 0 1 11 (97190095696620) false = box27029_0_gram20_left := by decide +kernel

private def box27029_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram19_left 0 0 1 11 (97190095696620) true).map Grid.toRows)
private def box27029_0_gram20_right : Option (Grid 12) := box27029_0_gram20_rightRows.map Grid.ofRows
private theorem box27029_0_gram20_right_eq : splitChild? row27029Orientation.signs box27029_0_gram19_left 0 0 1 11 (97190095696620) true = box27029_0_gram20_right := by decide +kernel

private def box27029_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram20_left.bind (run row27029Orientation.signs 32 0x432042b942a992b6b296329593549254a4b3b9a395a342839253a3b132b18271425121b05410b210a3b8a1b8a3b7b2a7a3b5ba7593b484b353b150b1b781b751b431b031))).map Grid.toRows)
private def box27029_0_gram21_run0 : Option (Grid 12) := box27029_0_gram21_run0Rows.map Grid.ofRows
private theorem box27029_0_gram21_run0_eq : (box27029_0_gram20_left.bind (run row27029Orientation.signs 32 0x432042b942a992b6b296329593549254a4b3b9a395a342839253a3b132b18271425121b05410b210a3b8a1b8a3b7b2a7a3b5ba7593b484b353b150b1b781b751b431b031)) = box27029_0_gram21_run0 := by decide +kernel

private def box27029_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram21_run0.bind (run row27029Orientation.signs 2 0x432042b9))).map Grid.toRows)
private def box27029_0_gram21_run32 : Option (Grid 12) := box27029_0_gram21_run32Rows.map Grid.ofRows
private theorem box27029_0_gram21_run32_eq : (box27029_0_gram21_run0.bind (run row27029Orientation.signs 2 0x432042b9)) = box27029_0_gram21_run32 := by decide +kernel

private theorem box27029_0_gram21_run : box27029_0_gram20_left.bind (run row27029Orientation.signs 34 0x432042b942a992b6b296329593549254a4b3b9a395a342839253a3b132b18271425121b05410b210a3b8a1b8a3b7b2a7a3b5ba7593b484b353b150b1b781b751b431b031) = box27029_0_gram21_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0x432042b942a992b6b296329593549254a4b3b9a395a342839253a3b132b18271425121b05410b210a3b8a1b8a3b7b2a7a3b5ba7593b484b353b150b1b781b751b431b031 box27029_0_gram21_run0_eq (box27029_0_gram21_run32_eq)

def box27029_0_gram21 : Tree 12 := .close 34 0x432042b942a992b6b296329593549254a4b3b9a395a342839253a3b132b18271425121b05410b210a3b8a1b8a3b7b2a7a3b5ba7593b484b353b150b1b781b751b431b031
private theorem box27029_0_gram21_checked : box27029_0_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram21_run (by decide +kernel)

private def box27029_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram20_right.bind (run row27029Orientation.signs 32 0xb953b943935295424231542121405410321095ba42a992b6b9a3b2539253a251423150212180321095ba93b4b9a3a3b18271a3412180a17593b442838043827121b0a4b8a3b8a3b773b571b584b3b781a381b431b031a1b881b3b25373b153b1b781b451b051))).map Grid.toRows)
private def box27029_0_gram22_run0 : Option (Grid 12) := box27029_0_gram22_run0Rows.map Grid.ofRows
private theorem box27029_0_gram22_run0_eq : (box27029_0_gram20_right.bind (run row27029Orientation.signs 32 0xb953b943935295424231542121405410321095ba42a992b6b9a3b2539253a251423150212180321095ba93b4b9a3a3b18271a3412180a17593b442838043827121b0a4b8a3b8a3b773b571b584b3b781a381b431b031a1b881b3b25373b153b1b781b451b051)) = box27029_0_gram22_run0 := by decide +kernel

private def box27029_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram22_run0.bind (run row27029Orientation.signs 19 0xb953b943935295424231542121405410321095ba42a992b6b9a3b2539253a251423150212180))).map Grid.toRows)
private def box27029_0_gram22_run32 : Option (Grid 12) := box27029_0_gram22_run32Rows.map Grid.ofRows
private theorem box27029_0_gram22_run32_eq : (box27029_0_gram22_run0.bind (run row27029Orientation.signs 19 0xb953b943935295424231542121405410321095ba42a992b6b9a3b2539253a251423150212180)) = box27029_0_gram22_run32 := by decide +kernel

private theorem box27029_0_gram22_run : box27029_0_gram20_right.bind (run row27029Orientation.signs 51 0xb953b943935295424231542121405410321095ba42a992b6b9a3b2539253a251423150212180321095ba93b4b9a3a3b18271a3412180a17593b442838043827121b0a4b8a3b8a3b773b571b584b3b781a381b431b031a1b881b3b25373b153b1b781b451b051) = box27029_0_gram22_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0xb953b943935295424231542121405410321095ba42a992b6b9a3b2539253a251423150212180321095ba93b4b9a3a3b18271a3412180a17593b442838043827121b0a4b8a3b8a3b773b571b584b3b781a381b431b031a1b881b3b25373b153b1b781b451b051 box27029_0_gram22_run0_eq (box27029_0_gram22_run32_eq)

def box27029_0_gram22 : Tree 12 := .close 51 0xb953b943935295424231542121405410321095ba42a992b6b9a3b2539253a251423150212180321095ba93b4b9a3a3b18271a3412180a17593b442838043827121b0a4b8a3b8a3b773b571b584b3b781a381b431b031a1b881b3b25373b153b1b781b451b051
private theorem box27029_0_gram22_checked : box27029_0_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram22_run (by decide +kernel)

def box27029_0_gram20 : Tree 12 := .split 0 0x0 1 11 (97190095696620) box27029_0_gram21 box27029_0_gram22
private theorem box27029_0_gram20_checked : box27029_0_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram20_run box27029_0_gram20_left_eq box27029_0_gram20_right_eq box27029_0_gram21_checked box27029_0_gram22_checked

private def box27029_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram19_right.bind (run row27029Orientation.signs 15 0x8271218082712180a081827121804283804384b382b380b3b253b041b431))).map Grid.toRows)
private def box27029_0_gram23_run0 : Option (Grid 12) := box27029_0_gram23_run0Rows.map Grid.ofRows
private theorem box27029_0_gram23_run0_eq : (box27029_0_gram19_right.bind (run row27029Orientation.signs 15 0x8271218082712180a081827121804283804384b382b380b3b253b041b431)) = box27029_0_gram23_run0 := by decide +kernel

private theorem box27029_0_gram23_run : box27029_0_gram19_right.bind (run row27029Orientation.signs 15 0x8271218082712180a081827121804283804384b382b380b3b253b041b431) = box27029_0_gram23_run0 :=
  box27029_0_gram23_run0_eq

private def box27029_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram23_run0 0 0 1 11 (97190095696620) false).map Grid.toRows)
private def box27029_0_gram23_left : Option (Grid 12) := box27029_0_gram23_leftRows.map Grid.ofRows
private theorem box27029_0_gram23_left_eq : splitChild? row27029Orientation.signs box27029_0_gram23_run0 0 0 1 11 (97190095696620) false = box27029_0_gram23_left := by decide +kernel

private def box27029_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram23_run0 0 0 1 11 (97190095696620) true).map Grid.toRows)
private def box27029_0_gram23_right : Option (Grid 12) := box27029_0_gram23_rightRows.map Grid.ofRows
private theorem box27029_0_gram23_right_eq : splitChild? row27029Orientation.signs box27029_0_gram23_run0 0 0 1 11 (97190095696620) true = box27029_0_gram23_right := by decide +kernel

private def box27029_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram23_left.bind (run row27029Orientation.signs 9 0x324042b632b1b251b431b231423121803210))).map Grid.toRows)
private def box27029_0_gram24_run0 : Option (Grid 12) := box27029_0_gram24_run0Rows.map Grid.ofRows
private theorem box27029_0_gram24_run0_eq : (box27029_0_gram23_left.bind (run row27029Orientation.signs 9 0x324042b632b1b251b431b231423121803210)) = box27029_0_gram24_run0 := by decide +kernel

private theorem box27029_0_gram24_run : box27029_0_gram23_left.bind (run row27029Orientation.signs 9 0x324042b632b1b251b431b231423121803210) = box27029_0_gram24_run0 :=
  box27029_0_gram24_run0_eq

def box27029_0_gram24 : Tree 12 := .close 9 0x324042b632b1b251b431b231423121803210
private theorem box27029_0_gram24_checked : box27029_0_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram24_run (by decide +kernel)

private def box27029_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram23_right.bind (run row27029Orientation.signs 17 0x4321324042a992b69253b9434231a48093b4b253a08253b18271a251b43121803210))).map Grid.toRows)
private def box27029_0_gram25_run0 : Option (Grid 12) := box27029_0_gram25_run0Rows.map Grid.ofRows
private theorem box27029_0_gram25_run0_eq : (box27029_0_gram23_right.bind (run row27029Orientation.signs 17 0x4321324042a992b69253b9434231a48093b4b253a08253b18271a251b43121803210)) = box27029_0_gram25_run0 := by decide +kernel

private theorem box27029_0_gram25_run : box27029_0_gram23_right.bind (run row27029Orientation.signs 17 0x4321324042a992b69253b9434231a48093b4b253a08253b18271a251b43121803210) = box27029_0_gram25_run0 :=
  box27029_0_gram25_run0_eq

def box27029_0_gram25 : Tree 12 := .close 17 0x4321324042a992b69253b9434231a48093b4b253a08253b18271a251b43121803210
private theorem box27029_0_gram25_checked : box27029_0_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram25_run (by decide +kernel)

def box27029_0_gram23 : Tree 12 := .split 15 0x8271218082712180a081827121804283804384b382b380b3b253b041b431 1 11 (97190095696620) box27029_0_gram24 box27029_0_gram25
private theorem box27029_0_gram23_checked : box27029_0_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram23_run box27029_0_gram23_left_eq box27029_0_gram23_right_eq box27029_0_gram24_checked box27029_0_gram25_checked

def box27029_0_gram19 : Tree 12 := .split 2 0xb451b051 3 11 (-35657383547470) box27029_0_gram20 box27029_0_gram23
private theorem box27029_0_gram19_checked : box27029_0_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram19_run box27029_0_gram19_left_eq box27029_0_gram19_right_eq box27029_0_gram20_checked box27029_0_gram23_checked

def box27029_0_gram17 : Tree 12 := .split 2 0xb052b253 1 11 (76331272240915) box27029_0_gram18 box27029_0_gram19
private theorem box27029_0_gram17_checked : box27029_0_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram17_run box27029_0_gram17_left_eq box27029_0_gram17_right_eq box27029_0_gram18_checked box27029_0_gram19_checked

def box27029_0_gram5 : Tree 12 := .split 2 0xa051a1b8 3 11 (-57704889021029) box27029_0_gram6 box27029_0_gram17
theorem box27029_0_gram5_checked : box27029_0_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram5_run box27029_0_gram5_left_eq box27029_0_gram5_right_eq box27029_0_gram6_checked box27029_0_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
