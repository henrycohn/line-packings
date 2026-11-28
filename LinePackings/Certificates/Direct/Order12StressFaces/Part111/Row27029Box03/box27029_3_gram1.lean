module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box03.Bounds

/-! # Gram checks for row 27029 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b8))).map Grid.toRows)
private def box27029_3_gram1_run0 : Option (Grid 12) := box27029_3_gram1_run0Rows.map Grid.ofRows
private theorem box27029_3_gram1_run0_eq : (box27029_3_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b8)) = box27029_3_gram1_run0 := by decide +kernel

private theorem box27029_3_gram1_run : box27029_3_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b8) = box27029_3_gram1_run0 :=
  box27029_3_gram1_run0_eq

private def box27029_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram1_run0 0 0 3 11 (-101006025933219) false).map Grid.toRows)
private def box27029_3_gram1_left : Option (Grid 12) := box27029_3_gram1_leftRows.map Grid.ofRows
private theorem box27029_3_gram1_left_eq : splitChild? row27029Orientation.signs box27029_3_gram1_run0 0 0 3 11 (-101006025933219) false = box27029_3_gram1_left := by decide +kernel

private def box27029_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram1_run0 0 0 3 11 (-101006025933219) true).map Grid.toRows)
private def box27029_3_gram1_right : Option (Grid 12) := box27029_3_gram1_rightRows.map Grid.ofRows
private theorem box27029_3_gram1_right_eq : splitChild? row27029Orientation.signs box27029_3_gram1_run0 0 0 3 11 (-101006025933219) true = box27029_3_gram1_right := by decide +kernel

private def box27029_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram1_left.bind (run row27029Orientation.signs 2 0xa3b5b483))).map Grid.toRows)
private def box27029_3_gram2_run0 : Option (Grid 12) := box27029_3_gram2_run0Rows.map Grid.ofRows
private theorem box27029_3_gram2_run0_eq : (box27029_3_gram1_left.bind (run row27029Orientation.signs 2 0xa3b5b483)) = box27029_3_gram2_run0 := by decide +kernel

private theorem box27029_3_gram2_run : box27029_3_gram1_left.bind (run row27029Orientation.signs 2 0xa3b5b483) = box27029_3_gram2_run0 :=
  box27029_3_gram2_run0_eq

private def box27029_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram2_run0 0 0 1 11 (70278175330216) false).map Grid.toRows)
private def box27029_3_gram2_left : Option (Grid 12) := box27029_3_gram2_leftRows.map Grid.ofRows
private theorem box27029_3_gram2_left_eq : splitChild? row27029Orientation.signs box27029_3_gram2_run0 0 0 1 11 (70278175330216) false = box27029_3_gram2_left := by decide +kernel

private def box27029_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram2_run0 0 0 1 11 (70278175330216) true).map Grid.toRows)
private def box27029_3_gram2_right : Option (Grid 12) := box27029_3_gram2_rightRows.map Grid.ofRows
private theorem box27029_3_gram2_right_eq : splitChild? row27029Orientation.signs box27029_3_gram2_run0 0 0 1 11 (70278175330216) true = box27029_3_gram2_right := by decide +kernel

private def box27029_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram2_left.bind (run row27029Orientation.signs 2 0xb175b781))).map Grid.toRows)
private def box27029_3_gram3_run0 : Option (Grid 12) := box27029_3_gram3_run0Rows.map Grid.ofRows
private theorem box27029_3_gram3_run0_eq : (box27029_3_gram2_left.bind (run row27029Orientation.signs 2 0xb175b781)) = box27029_3_gram3_run0 := by decide +kernel

private theorem box27029_3_gram3_run : box27029_3_gram2_left.bind (run row27029Orientation.signs 2 0xb175b781) = box27029_3_gram3_run0 :=
  box27029_3_gram3_run0_eq

def box27029_3_gram3 : Tree 12 := .close 2 0xb175b781
private theorem box27029_3_gram3_checked : box27029_3_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram3_run (by decide +kernel)

private theorem box27029_3_gram4_run : box27029_3_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_3_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_3_gram2_right

private def box27029_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram2_right 0 0 3 11 (-143094906321507) false).map Grid.toRows)
private def box27029_3_gram4_left : Option (Grid 12) := box27029_3_gram4_leftRows.map Grid.ofRows
private theorem box27029_3_gram4_left_eq : splitChild? row27029Orientation.signs box27029_3_gram2_right 0 0 3 11 (-143094906321507) false = box27029_3_gram4_left := by decide +kernel

private def box27029_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram2_right 0 0 3 11 (-143094906321507) true).map Grid.toRows)
private def box27029_3_gram4_right : Option (Grid 12) := box27029_3_gram4_rightRows.map Grid.ofRows
private theorem box27029_3_gram4_right_eq : splitChild? row27029Orientation.signs box27029_3_gram2_right 0 0 3 11 (-143094906321507) true = box27029_3_gram4_right := by decide +kernel

private def box27029_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_3_gram5_run0 : Option (Grid 12) := box27029_3_gram5_run0Rows.map Grid.ofRows
private theorem box27029_3_gram5_run0_eq : (box27029_3_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_3_gram5_run0 := by decide +kernel

private theorem box27029_3_gram5_run : box27029_3_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_3_gram5_run0 :=
  box27029_3_gram5_run0_eq

def box27029_3_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_3_gram5_checked : box27029_3_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram5_run (by decide +kernel)

private def box27029_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram4_right.bind (run row27029Orientation.signs 8 0xb041b4a0a153a053b041a3b8b043b431))).map Grid.toRows)
private def box27029_3_gram6_run0 : Option (Grid 12) := box27029_3_gram6_run0Rows.map Grid.ofRows
private theorem box27029_3_gram6_run0_eq : (box27029_3_gram4_right.bind (run row27029Orientation.signs 8 0xb041b4a0a153a053b041a3b8b043b431)) = box27029_3_gram6_run0 := by decide +kernel

private theorem box27029_3_gram6_run : box27029_3_gram4_right.bind (run row27029Orientation.signs 8 0xb041b4a0a153a053b041a3b8b043b431) = box27029_3_gram6_run0 :=
  box27029_3_gram6_run0_eq

private def box27029_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram6_run0 0 0 1 11 (92776083902887) false).map Grid.toRows)
private def box27029_3_gram6_left : Option (Grid 12) := box27029_3_gram6_leftRows.map Grid.ofRows
private theorem box27029_3_gram6_left_eq : splitChild? row27029Orientation.signs box27029_3_gram6_run0 0 0 1 11 (92776083902887) false = box27029_3_gram6_left := by decide +kernel

private def box27029_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram6_run0 0 0 1 11 (92776083902887) true).map Grid.toRows)
private def box27029_3_gram6_right : Option (Grid 12) := box27029_3_gram6_rightRows.map Grid.ofRows
private theorem box27029_3_gram6_right_eq : splitChild? row27029Orientation.signs box27029_3_gram6_run0 0 0 1 11 (92776083902887) true = box27029_3_gram6_right := by decide +kernel

private def box27029_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram6_left.bind (run row27029Orientation.signs 12 0x41a3a143a341a4b0a3b8a1b8ba75a0b1b781b751b431b031))).map Grid.toRows)
private def box27029_3_gram7_run0 : Option (Grid 12) := box27029_3_gram7_run0Rows.map Grid.ofRows
private theorem box27029_3_gram7_run0_eq : (box27029_3_gram6_left.bind (run row27029Orientation.signs 12 0x41a3a143a341a4b0a3b8a1b8ba75a0b1b781b751b431b031)) = box27029_3_gram7_run0 := by decide +kernel

private theorem box27029_3_gram7_run : box27029_3_gram6_left.bind (run row27029Orientation.signs 12 0x41a3a143a341a4b0a3b8a1b8ba75a0b1b781b751b431b031) = box27029_3_gram7_run0 :=
  box27029_3_gram7_run0_eq

def box27029_3_gram7 : Tree 12 := .close 12 0x41a3a143a341a4b0a3b8a1b8ba75a0b1b781b751b431b031
private theorem box27029_3_gram7_checked : box27029_3_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram7_run (by decide +kernel)

private def box27029_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram6_right.bind (run row27029Orientation.signs 5 0xa143a341a4b884b3b431))).map Grid.toRows)
private def box27029_3_gram8_run0 : Option (Grid 12) := box27029_3_gram8_run0Rows.map Grid.ofRows
private theorem box27029_3_gram8_run0_eq : (box27029_3_gram6_right.bind (run row27029Orientation.signs 5 0xa143a341a4b884b3b431)) = box27029_3_gram8_run0 := by decide +kernel

private theorem box27029_3_gram8_run : box27029_3_gram6_right.bind (run row27029Orientation.signs 5 0xa143a341a4b884b3b431) = box27029_3_gram8_run0 :=
  box27029_3_gram8_run0_eq

def box27029_3_gram8 : Tree 12 := .close 5 0xa143a341a4b884b3b431
private theorem box27029_3_gram8_checked : box27029_3_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram8_run (by decide +kernel)

def box27029_3_gram6 : Tree 12 := .split 8 0xb041b4a0a153a053b041a3b8b043b431 1 11 (92776083902887) box27029_3_gram7 box27029_3_gram8
private theorem box27029_3_gram6_checked : box27029_3_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram6_run box27029_3_gram6_left_eq box27029_3_gram6_right_eq box27029_3_gram7_checked box27029_3_gram8_checked

def box27029_3_gram4 : Tree 12 := .split 0 0x0 3 11 (-143094906321507) box27029_3_gram5 box27029_3_gram6
private theorem box27029_3_gram4_checked : box27029_3_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram4_run box27029_3_gram4_left_eq box27029_3_gram4_right_eq box27029_3_gram5_checked box27029_3_gram6_checked

def box27029_3_gram2 : Tree 12 := .split 2 0xa3b5b483 1 11 (70278175330216) box27029_3_gram3 box27029_3_gram4
private theorem box27029_3_gram2_checked : box27029_3_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram2_run box27029_3_gram2_left_eq box27029_3_gram2_right_eq box27029_3_gram3_checked box27029_3_gram4_checked

private theorem box27029_3_gram9_run : box27029_3_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_3_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_3_gram1_right

private def box27029_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram1_right 0 0 1 11 (70278175330216) false).map Grid.toRows)
private def box27029_3_gram9_left : Option (Grid 12) := box27029_3_gram9_leftRows.map Grid.ofRows
private theorem box27029_3_gram9_left_eq : splitChild? row27029Orientation.signs box27029_3_gram1_right 0 0 1 11 (70278175330216) false = box27029_3_gram9_left := by decide +kernel

private def box27029_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram1_right 0 0 1 11 (70278175330216) true).map Grid.toRows)
private def box27029_3_gram9_right : Option (Grid 12) := box27029_3_gram9_rightRows.map Grid.ofRows
private theorem box27029_3_gram9_right_eq : splitChild? row27029Orientation.signs box27029_3_gram1_right 0 0 1 11 (70278175330216) true = box27029_3_gram9_right := by decide +kernel

private def box27029_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram9_left.bind (run row27029Orientation.signs 2 0xb175b781))).map Grid.toRows)
private def box27029_3_gram10_run0 : Option (Grid 12) := box27029_3_gram10_run0Rows.map Grid.ofRows
private theorem box27029_3_gram10_run0_eq : (box27029_3_gram9_left.bind (run row27029Orientation.signs 2 0xb175b781)) = box27029_3_gram10_run0 := by decide +kernel

private theorem box27029_3_gram10_run : box27029_3_gram9_left.bind (run row27029Orientation.signs 2 0xb175b781) = box27029_3_gram10_run0 :=
  box27029_3_gram10_run0_eq

def box27029_3_gram10 : Tree 12 := .close 2 0xb175b781
private theorem box27029_3_gram10_checked : box27029_3_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram10_run (by decide +kernel)

private def box27029_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram9_right.bind (run row27029Orientation.signs 2 0xb451b051))).map Grid.toRows)
private def box27029_3_gram11_run0 : Option (Grid 12) := box27029_3_gram11_run0Rows.map Grid.ofRows
private theorem box27029_3_gram11_run0_eq : (box27029_3_gram9_right.bind (run row27029Orientation.signs 2 0xb451b051)) = box27029_3_gram11_run0 := by decide +kernel

private theorem box27029_3_gram11_run : box27029_3_gram9_right.bind (run row27029Orientation.signs 2 0xb451b051) = box27029_3_gram11_run0 :=
  box27029_3_gram11_run0_eq

private def box27029_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram11_run0 0 0 3 11 (-58917145544931) false).map Grid.toRows)
private def box27029_3_gram11_left : Option (Grid 12) := box27029_3_gram11_leftRows.map Grid.ofRows
private theorem box27029_3_gram11_left_eq : splitChild? row27029Orientation.signs box27029_3_gram11_run0 0 0 3 11 (-58917145544931) false = box27029_3_gram11_left := by decide +kernel

private def box27029_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram11_run0 0 0 3 11 (-58917145544931) true).map Grid.toRows)
private def box27029_3_gram11_right : Option (Grid 12) := box27029_3_gram11_rightRows.map Grid.ofRows
private theorem box27029_3_gram11_right_eq : splitChild? row27029Orientation.signs box27029_3_gram11_run0 0 0 3 11 (-58917145544931) true = box27029_3_gram11_right := by decide +kernel

private def box27029_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram11_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_3_gram12_run0 : Option (Grid 12) := box27029_3_gram12_run0Rows.map Grid.ofRows
private theorem box27029_3_gram12_run0_eq : (box27029_3_gram11_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_3_gram12_run0 := by decide +kernel

private theorem box27029_3_gram12_run : box27029_3_gram11_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_3_gram12_run0 :=
  box27029_3_gram12_run0_eq

private def box27029_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram12_run0 0 0 1 11 (92776083902887) false).map Grid.toRows)
private def box27029_3_gram12_left : Option (Grid 12) := box27029_3_gram12_leftRows.map Grid.ofRows
private theorem box27029_3_gram12_left_eq : splitChild? row27029Orientation.signs box27029_3_gram12_run0 0 0 1 11 (92776083902887) false = box27029_3_gram12_left := by decide +kernel

private def box27029_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram12_run0 0 0 1 11 (92776083902887) true).map Grid.toRows)
private def box27029_3_gram12_right : Option (Grid 12) := box27029_3_gram12_rightRows.map Grid.ofRows
private theorem box27029_3_gram12_right_eq : splitChild? row27029Orientation.signs box27029_3_gram12_run0 0 0 1 11 (92776083902887) true = box27029_3_gram12_right := by decide +kernel

private def box27029_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram12_left.bind (run row27029Orientation.signs 27 0x41737451743154a0743074a573a570a550a3a043a341a041a43154a1a451a341a3b873b8ba75a175b751a451a1b871b5ba75b781b751))).map Grid.toRows)
private def box27029_3_gram13_run0 : Option (Grid 12) := box27029_3_gram13_run0Rows.map Grid.ofRows
private theorem box27029_3_gram13_run0_eq : (box27029_3_gram12_left.bind (run row27029Orientation.signs 27 0x41737451743154a0743074a573a570a550a3a043a341a041a43154a1a451a341a3b873b8ba75a175b751a451a1b871b5ba75b781b751)) = box27029_3_gram13_run0 := by decide +kernel

private theorem box27029_3_gram13_run : box27029_3_gram12_left.bind (run row27029Orientation.signs 27 0x41737451743154a0743074a573a570a550a3a043a341a041a43154a1a451a341a3b873b8ba75a175b751a451a1b871b5ba75b781b751) = box27029_3_gram13_run0 :=
  box27029_3_gram13_run0_eq

def box27029_3_gram13 : Tree 12 := .close 27 0x41737451743154a0743074a573a570a550a3a043a341a041a43154a1a451a341a3b873b8ba75a175b751a451a1b871b5ba75b781b751
private theorem box27029_3_gram13_checked : box27029_3_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram13_run (by decide +kernel)

private def box27029_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram12_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_3_gram14_run0 : Option (Grid 12) := box27029_3_gram14_run0Rows.map Grid.ofRows
private theorem box27029_3_gram14_run0_eq : (box27029_3_gram12_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_3_gram14_run0 := by decide +kernel

private theorem box27029_3_gram14_run : box27029_3_gram12_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_3_gram14_run0 :=
  box27029_3_gram14_run0_eq

private def box27029_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram14_run0 0 0 3 11 (-79961585739075) false).map Grid.toRows)
private def box27029_3_gram14_left : Option (Grid 12) := box27029_3_gram14_leftRows.map Grid.ofRows
private theorem box27029_3_gram14_left_eq : splitChild? row27029Orientation.signs box27029_3_gram14_run0 0 0 3 11 (-79961585739075) false = box27029_3_gram14_left := by decide +kernel

private def box27029_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram14_run0 0 0 3 11 (-79961585739075) true).map Grid.toRows)
private def box27029_3_gram14_right : Option (Grid 12) := box27029_3_gram14_rightRows.map Grid.ofRows
private theorem box27029_3_gram14_right_eq : splitChild? row27029Orientation.signs box27029_3_gram14_run0 0 0 3 11 (-79961585739075) true = box27029_3_gram14_right := by decide +kernel

private def box27029_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram14_left.bind (run row27029Orientation.signs 15 0xb1a5ba43a143a341a4b884b3b4a0a053a0b1a051a3b8b48350b1b431b031))).map Grid.toRows)
private def box27029_3_gram15_run0 : Option (Grid 12) := box27029_3_gram15_run0Rows.map Grid.ofRows
private theorem box27029_3_gram15_run0_eq : (box27029_3_gram14_left.bind (run row27029Orientation.signs 15 0xb1a5ba43a143a341a4b884b3b4a0a053a0b1a051a3b8b48350b1b431b031)) = box27029_3_gram15_run0 := by decide +kernel

private theorem box27029_3_gram15_run : box27029_3_gram14_left.bind (run row27029Orientation.signs 15 0xb1a5ba43a143a341a4b884b3b4a0a053a0b1a051a3b8b48350b1b431b031) = box27029_3_gram15_run0 :=
  box27029_3_gram15_run0_eq

def box27029_3_gram15 : Tree 12 := .close 15 0xb1a5ba43a143a341a4b884b3b4a0a053a0b1a051a3b8b48350b1b431b031
private theorem box27029_3_gram15_checked : box27029_3_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram15_run (by decide +kernel)

private def box27029_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram14_right.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_3_gram16_run0 : Option (Grid 12) := box27029_3_gram16_run0Rows.map Grid.ofRows
private theorem box27029_3_gram16_run0_eq : (box27029_3_gram14_right.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_3_gram16_run0 := by decide +kernel

private theorem box27029_3_gram16_run : box27029_3_gram14_right.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_3_gram16_run0 :=
  box27029_3_gram16_run0_eq

private def box27029_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram16_run0 0 0 1 11 (104025038189223) false).map Grid.toRows)
private def box27029_3_gram16_left : Option (Grid 12) := box27029_3_gram16_leftRows.map Grid.ofRows
private theorem box27029_3_gram16_left_eq : splitChild? row27029Orientation.signs box27029_3_gram16_run0 0 0 1 11 (104025038189223) false = box27029_3_gram16_left := by decide +kernel

private def box27029_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram16_run0 0 0 1 11 (104025038189223) true).map Grid.toRows)
private def box27029_3_gram16_right : Option (Grid 12) := box27029_3_gram16_rightRows.map Grid.ofRows
private theorem box27029_3_gram16_right_eq : splitChild? row27029Orientation.signs box27029_3_gram16_run0 0 0 1 11 (104025038189223) true = box27029_3_gram16_right := by decide +kernel

private def box27029_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram16_left.bind (run row27029Orientation.signs 32 0x974174319721213073b892b697a591a571a5329593a491a4a4b3b9a395a3b753b2539253a143a3417341a431321074baa3b871b574a5ba7593b4a4b374b37483a143b781a481b751a451a341b43121b0a480b4105410a3b873b8a1b871b5ba7584b381b380b3b253a05353b1a0b150b1b781b751b451b431b031))).map Grid.toRows)
private def box27029_3_gram17_run0 : Option (Grid 12) := box27029_3_gram17_run0Rows.map Grid.ofRows
private theorem box27029_3_gram17_run0_eq : (box27029_3_gram16_left.bind (run row27029Orientation.signs 32 0x974174319721213073b892b697a591a571a5329593a491a4a4b3b9a395a3b753b2539253a143a3417341a431321074baa3b871b574a5ba7593b4a4b374b37483a143b781a481b751a451a341b43121b0a480b4105410a3b873b8a1b871b5ba7584b381b380b3b253a05353b1a0b150b1b781b751b451b431b031)) = box27029_3_gram17_run0 := by decide +kernel

private def box27029_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram17_run0.bind (run row27029Orientation.signs 29 0x974174319721213073b892b697a591a571a5329593a491a4a4b3b9a395a3b753b2539253a143a3417341a431321074baa3b871b574a5ba7593b4))).map Grid.toRows)
private def box27029_3_gram17_run32 : Option (Grid 12) := box27029_3_gram17_run32Rows.map Grid.ofRows
private theorem box27029_3_gram17_run32_eq : (box27029_3_gram17_run0.bind (run row27029Orientation.signs 29 0x974174319721213073b892b697a591a571a5329593a491a4a4b3b9a395a3b753b2539253a143a3417341a431321074baa3b871b574a5ba7593b4)) = box27029_3_gram17_run32 := by decide +kernel

private theorem box27029_3_gram17_run : box27029_3_gram16_left.bind (run row27029Orientation.signs 61 0x974174319721213073b892b697a591a571a5329593a491a4a4b3b9a395a3b753b2539253a143a3417341a431321074baa3b871b574a5ba7593b4a4b374b37483a143b781a481b751a451a341b43121b0a480b4105410a3b873b8a1b871b5ba7584b381b380b3b253a05353b1a0b150b1b781b751b451b431b031) = box27029_3_gram17_run32 :=
  run_from_eq row27029Orientation.signs 32 29 0x974174319721213073b892b697a591a571a5329593a491a4a4b3b9a395a3b753b2539253a143a3417341a431321074baa3b871b574a5ba7593b4a4b374b37483a143b781a481b751a451a341b43121b0a480b4105410a3b873b8a1b871b5ba7584b381b380b3b253a05353b1a0b150b1b781b751b451b431b031 box27029_3_gram17_run0_eq (box27029_3_gram17_run32_eq)

def box27029_3_gram17 : Tree 12 := .close 61 0x974174319721213073b892b697a591a571a5329593a491a4a4b3b9a395a3b753b2539253a143a3417341a431321074baa3b871b574a5ba7593b4a4b374b37483a143b781a481b751a451a341b43121b0a480b4105410a3b873b8a1b871b5ba7584b381b380b3b253a05353b1a0b150b1b781b751b451b431b031
private theorem box27029_3_gram17_checked : box27029_3_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram17_run (by decide +kernel)

private def box27029_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram16_right.bind (run row27029Orientation.signs 22 0xa05454a3a043a0b154a1a3b8a3b4a4b3ba43a143a3415410a4b884b350b1b431b031b410b05353b150b1b031))).map Grid.toRows)
private def box27029_3_gram18_run0 : Option (Grid 12) := box27029_3_gram18_run0Rows.map Grid.ofRows
private theorem box27029_3_gram18_run0_eq : (box27029_3_gram16_right.bind (run row27029Orientation.signs 22 0xa05454a3a043a0b154a1a3b8a3b4a4b3ba43a143a3415410a4b884b350b1b431b031b410b05353b150b1b031)) = box27029_3_gram18_run0 := by decide +kernel

private theorem box27029_3_gram18_run : box27029_3_gram16_right.bind (run row27029Orientation.signs 22 0xa05454a3a043a0b154a1a3b8a3b4a4b3ba43a143a3415410a4b884b350b1b431b031b410b05353b150b1b031) = box27029_3_gram18_run0 :=
  box27029_3_gram18_run0_eq

def box27029_3_gram18 : Tree 12 := .close 22 0xa05454a3a043a0b154a1a3b8a3b4a4b3ba43a143a3415410a4b884b350b1b431b031b410b05353b150b1b031
private theorem box27029_3_gram18_checked : box27029_3_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram18_run (by decide +kernel)

def box27029_3_gram16 : Tree 12 := .split 1 0xa3b8 1 11 (104025038189223) box27029_3_gram17 box27029_3_gram18
private theorem box27029_3_gram16_checked : box27029_3_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram16_run box27029_3_gram16_left_eq box27029_3_gram16_right_eq box27029_3_gram17_checked box27029_3_gram18_checked

def box27029_3_gram14 : Tree 12 := .split 1 0xb051 3 11 (-79961585739075) box27029_3_gram15 box27029_3_gram16
private theorem box27029_3_gram14_checked : box27029_3_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram14_run box27029_3_gram14_left_eq box27029_3_gram14_right_eq box27029_3_gram15_checked box27029_3_gram16_checked

def box27029_3_gram12 : Tree 12 := .split 1 0xa3b5 1 11 (92776083902887) box27029_3_gram13 box27029_3_gram14
private theorem box27029_3_gram12_checked : box27029_3_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram12_run box27029_3_gram12_left_eq box27029_3_gram12_right_eq box27029_3_gram13_checked box27029_3_gram14_checked

private theorem box27029_3_gram19_run : box27029_3_gram11_right.bind (run row27029Orientation.signs 0 0x0) = box27029_3_gram11_right :=
  run_from_zero row27029Orientation.signs 0 box27029_3_gram11_right

private def box27029_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram11_right 0 0 1 11 (92776083902887) false).map Grid.toRows)
private def box27029_3_gram19_left : Option (Grid 12) := box27029_3_gram19_leftRows.map Grid.ofRows
private theorem box27029_3_gram19_left_eq : splitChild? row27029Orientation.signs box27029_3_gram11_right 0 0 1 11 (92776083902887) false = box27029_3_gram19_left := by decide +kernel

private def box27029_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram11_right 0 0 1 11 (92776083902887) true).map Grid.toRows)
private def box27029_3_gram19_right : Option (Grid 12) := box27029_3_gram19_rightRows.map Grid.ofRows
private theorem box27029_3_gram19_right_eq : splitChild? row27029Orientation.signs box27029_3_gram11_right 0 0 1 11 (92776083902887) true = box27029_3_gram19_right := by decide +kernel

private def box27029_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram19_left.bind (run row27029Orientation.signs 32 0x42b6423142302130321064a9a6b3a3b132b1a4512130632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b563b4605250b1b781b751b051b431b031))).map Grid.toRows)
private def box27029_3_gram20_run0 : Option (Grid 12) := box27029_3_gram20_run0Rows.map Grid.ofRows
private theorem box27029_3_gram20_run0_eq : (box27029_3_gram19_left.bind (run row27029Orientation.signs 32 0x42b6423142302130321064a9a6b3a3b132b1a4512130632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b563b4605250b1b781b751b051b431b031)) = box27029_3_gram20_run0 := by decide +kernel

private def box27029_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram20_run0.bind (run row27029Orientation.signs 1 0x42b6))).map Grid.toRows)
private def box27029_3_gram20_run32 : Option (Grid 12) := box27029_3_gram20_run32Rows.map Grid.ofRows
private theorem box27029_3_gram20_run32_eq : (box27029_3_gram20_run0.bind (run row27029Orientation.signs 1 0x42b6)) = box27029_3_gram20_run32 := by decide +kernel

private theorem box27029_3_gram20_run : box27029_3_gram19_left.bind (run row27029Orientation.signs 33 0x42b6423142302130321064a9a6b3a3b132b1a4512130632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b563b4605250b1b781b751b051b431b031) = box27029_3_gram20_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x42b6423142302130321064a9a6b3a3b132b1a4512130632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b563b4605250b1b781b751b051b431b031 box27029_3_gram20_run0_eq (box27029_3_gram20_run32_eq)

def box27029_3_gram20 : Tree 12 := .close 33 0x42b6423142302130321064a9a6b3a3b132b1a4512130632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b563b4605250b1b781b751b051b431b031
private theorem box27029_3_gram20_checked : box27029_3_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram20_run (by decide +kernel)

private def box27029_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram19_right.bind (run row27029Orientation.signs 4 0xb430b03161b5b051))).map Grid.toRows)
private def box27029_3_gram21_run0 : Option (Grid 12) := box27029_3_gram21_run0Rows.map Grid.ofRows
private theorem box27029_3_gram21_run0_eq : (box27029_3_gram19_right.bind (run row27029Orientation.signs 4 0xb430b03161b5b051)) = box27029_3_gram21_run0 := by decide +kernel

private theorem box27029_3_gram21_run : box27029_3_gram19_right.bind (run row27029Orientation.signs 4 0xb430b03161b5b051) = box27029_3_gram21_run0 :=
  box27029_3_gram21_run0_eq

private def box27029_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram21_run0 0 0 3 11 (-37872705350787) false).map Grid.toRows)
private def box27029_3_gram21_left : Option (Grid 12) := box27029_3_gram21_leftRows.map Grid.ofRows
private theorem box27029_3_gram21_left_eq : splitChild? row27029Orientation.signs box27029_3_gram21_run0 0 0 3 11 (-37872705350787) false = box27029_3_gram21_left := by decide +kernel

private def box27029_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram21_run0 0 0 3 11 (-37872705350787) true).map Grid.toRows)
private def box27029_3_gram21_right : Option (Grid 12) := box27029_3_gram21_rightRows.map Grid.ofRows
private theorem box27029_3_gram21_right_eq : splitChild? row27029Orientation.signs box27029_3_gram21_run0 0 0 3 11 (-37872705350787) true = box27029_3_gram21_right := by decide +kernel

private def box27029_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram21_left.bind (run row27029Orientation.signs 27 0x8271218082712180a17582712180a3b8a3b773b571b5a3944283804373b1b781827121b0a1b8a3b593b484b381b3b25353b1b431b031))).map Grid.toRows)
private def box27029_3_gram22_run0 : Option (Grid 12) := box27029_3_gram22_run0Rows.map Grid.ofRows
private theorem box27029_3_gram22_run0_eq : (box27029_3_gram21_left.bind (run row27029Orientation.signs 27 0x8271218082712180a17582712180a3b8a3b773b571b5a3944283804373b1b781827121b0a1b8a3b593b484b381b3b25353b1b431b031)) = box27029_3_gram22_run0 := by decide +kernel

private theorem box27029_3_gram22_run : box27029_3_gram21_left.bind (run row27029Orientation.signs 27 0x8271218082712180a17582712180a3b8a3b773b571b5a3944283804373b1b781827121b0a1b8a3b593b484b381b3b25353b1b431b031) = box27029_3_gram22_run0 :=
  box27029_3_gram22_run0_eq

private def box27029_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram22_run0 0 0 1 11 (104025038189223) false).map Grid.toRows)
private def box27029_3_gram22_left : Option (Grid 12) := box27029_3_gram22_leftRows.map Grid.ofRows
private theorem box27029_3_gram22_left_eq : splitChild? row27029Orientation.signs box27029_3_gram22_run0 0 0 1 11 (104025038189223) false = box27029_3_gram22_left := by decide +kernel

private def box27029_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram22_run0 0 0 1 11 (104025038189223) true).map Grid.toRows)
private def box27029_3_gram22_right : Option (Grid 12) := box27029_3_gram22_rightRows.map Grid.ofRows
private theorem box27029_3_gram22_right_eq : splitChild? row27029Orientation.signs box27029_3_gram22_run0 0 0 1 11 (104025038189223) true = box27029_3_gram22_right := by decide +kernel

private def box27029_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram22_left.bind (run row27029Orientation.signs 20 0x539232412140321095ba42a9a4b892b693b4b9a3ba53b253a2539253a3b153b1b431423121803210))).map Grid.toRows)
private def box27029_3_gram23_run0 : Option (Grid 12) := box27029_3_gram23_run0Rows.map Grid.ofRows
private theorem box27029_3_gram23_run0_eq : (box27029_3_gram22_left.bind (run row27029Orientation.signs 20 0x539232412140321095ba42a9a4b892b693b4b9a3ba53b253a2539253a3b153b1b431423121803210)) = box27029_3_gram23_run0 := by decide +kernel

private theorem box27029_3_gram23_run : box27029_3_gram22_left.bind (run row27029Orientation.signs 20 0x539232412140321095ba42a9a4b892b693b4b9a3ba53b253a2539253a3b153b1b431423121803210) = box27029_3_gram23_run0 :=
  box27029_3_gram23_run0_eq

def box27029_3_gram23 : Tree 12 := .close 20 0x539232412140321095ba42a9a4b892b693b4b9a3ba53b253a2539253a3b153b1b431423121803210
private theorem box27029_3_gram23_checked : box27029_3_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram23_run (by decide +kernel)

private def box27029_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram22_right.bind (run row27029Orientation.signs 20 0x43213240214042a992b6b9a3ba53b253a2539253a3b1a3413210a4b893b484b353b1b43142312180))).map Grid.toRows)
private def box27029_3_gram24_run0 : Option (Grid 12) := box27029_3_gram24_run0Rows.map Grid.ofRows
private theorem box27029_3_gram24_run0_eq : (box27029_3_gram22_right.bind (run row27029Orientation.signs 20 0x43213240214042a992b6b9a3ba53b253a2539253a3b1a3413210a4b893b484b353b1b43142312180)) = box27029_3_gram24_run0 := by decide +kernel

private theorem box27029_3_gram24_run : box27029_3_gram22_right.bind (run row27029Orientation.signs 20 0x43213240214042a992b6b9a3ba53b253a2539253a3b1a3413210a4b893b484b353b1b43142312180) = box27029_3_gram24_run0 :=
  box27029_3_gram24_run0_eq

def box27029_3_gram24 : Tree 12 := .close 20 0x43213240214042a992b6b9a3ba53b253a2539253a3b1a3413210a4b893b484b353b1b43142312180
private theorem box27029_3_gram24_checked : box27029_3_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram24_run (by decide +kernel)

def box27029_3_gram22 : Tree 12 := .split 27 0x8271218082712180a17582712180a3b8a3b773b571b5a3944283804373b1b781827121b0a1b8a3b593b484b381b3b25353b1b431b031 1 11 (104025038189223) box27029_3_gram23 box27029_3_gram24
private theorem box27029_3_gram22_checked : box27029_3_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram22_run box27029_3_gram22_left_eq box27029_3_gram22_right_eq box27029_3_gram23_checked box27029_3_gram24_checked

private def box27029_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram21_right.bind (run row27029Orientation.signs 32 0x432132403210429664b39253635242312180321095ba92b665b382b3b94321806320321093b482b3b94332802180321082b34283804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_3_gram25_run0 : Option (Grid 12) := box27029_3_gram25_run0Rows.map Grid.ofRows
private theorem box27029_3_gram25_run0_eq : (box27029_3_gram21_right.bind (run row27029Orientation.signs 32 0x432132403210429664b39253635242312180321095ba92b665b382b3b94321806320321093b482b3b94332802180321082b34283804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031)) = box27029_3_gram25_run0 := by decide +kernel

private def box27029_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram25_run0.bind (run row27029Orientation.signs 10 0x432132403210429664b392536352423121803210))).map Grid.toRows)
private def box27029_3_gram25_run32 : Option (Grid 12) := box27029_3_gram25_run32Rows.map Grid.ofRows
private theorem box27029_3_gram25_run32_eq : (box27029_3_gram25_run0.bind (run row27029Orientation.signs 10 0x432132403210429664b392536352423121803210)) = box27029_3_gram25_run32 := by decide +kernel

private theorem box27029_3_gram25_run : box27029_3_gram21_right.bind (run row27029Orientation.signs 42 0x432132403210429664b39253635242312180321095ba92b665b382b3b94321806320321093b482b3b94332802180321082b34283804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031) = box27029_3_gram25_run32 :=
  run_from_eq row27029Orientation.signs 32 10 0x432132403210429664b39253635242312180321095ba92b665b382b3b94321806320321093b482b3b94332802180321082b34283804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031 box27029_3_gram25_run0_eq (box27029_3_gram25_run32_eq)

def box27029_3_gram25 : Tree 12 := .close 42 0x432132403210429664b39253635242312180321095ba92b665b382b3b94321806320321093b482b3b94332802180321082b34283804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031
private theorem box27029_3_gram25_checked : box27029_3_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram25_run (by decide +kernel)

def box27029_3_gram21 : Tree 12 := .split 4 0xb430b03161b5b051 3 11 (-37872705350787) box27029_3_gram22 box27029_3_gram25
private theorem box27029_3_gram21_checked : box27029_3_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram21_run box27029_3_gram21_left_eq box27029_3_gram21_right_eq box27029_3_gram22_checked box27029_3_gram25_checked

def box27029_3_gram19 : Tree 12 := .split 0 0x0 1 11 (92776083902887) box27029_3_gram20 box27029_3_gram21
private theorem box27029_3_gram19_checked : box27029_3_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram19_run box27029_3_gram19_left_eq box27029_3_gram19_right_eq box27029_3_gram20_checked box27029_3_gram21_checked

def box27029_3_gram11 : Tree 12 := .split 2 0xb451b051 3 11 (-58917145544931) box27029_3_gram12 box27029_3_gram19
private theorem box27029_3_gram11_checked : box27029_3_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram11_run box27029_3_gram11_left_eq box27029_3_gram11_right_eq box27029_3_gram12_checked box27029_3_gram19_checked

def box27029_3_gram9 : Tree 12 := .split 0 0x0 1 11 (70278175330216) box27029_3_gram10 box27029_3_gram11
private theorem box27029_3_gram9_checked : box27029_3_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram9_run box27029_3_gram9_left_eq box27029_3_gram9_right_eq box27029_3_gram10_checked box27029_3_gram11_checked

def box27029_3_gram1 : Tree 12 := .split 2 0xa051a1b8 3 11 (-101006025933219) box27029_3_gram2 box27029_3_gram9
theorem box27029_3_gram1_checked : box27029_3_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram1_run box27029_3_gram1_left_eq box27029_3_gram1_right_eq box27029_3_gram2_checked box27029_3_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
