module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram1_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483))).map Grid.toRows)
private def box27029_15_gram2_run0 : Option (Grid 12) := box27029_15_gram2_run0Rows.map Grid.ofRows
private theorem box27029_15_gram2_run0_eq : (box27029_15_gram1_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483)) = box27029_15_gram2_run0 := by decide +kernel

private theorem box27029_15_gram2_run : box27029_15_gram1_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483) = box27029_15_gram2_run0 :=
  box27029_15_gram2_run0_eq

private def box27029_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram2_run0 0 0 1 11 (89459324577687) false).map Grid.toRows)
private def box27029_15_gram2_left : Option (Grid 12) := box27029_15_gram2_leftRows.map Grid.ofRows
private theorem box27029_15_gram2_left_eq : splitChild? row27029Orientation.signs box27029_15_gram2_run0 0 0 1 11 (89459324577687) false = box27029_15_gram2_left := by decide +kernel

private def box27029_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram2_run0 0 0 1 11 (89459324577687) true).map Grid.toRows)
private def box27029_15_gram2_right : Option (Grid 12) := box27029_15_gram2_rightRows.map Grid.ofRows
private theorem box27029_15_gram2_right_eq : splitChild? row27029Orientation.signs box27029_15_gram2_run0 0 0 1 11 (89459324577687) true = box27029_15_gram2_right := by decide +kernel

private def box27029_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram2_left.bind (run row27029Orientation.signs 5 0xa0515021a1b521b5b781))).map Grid.toRows)
private def box27029_15_gram3_run0 : Option (Grid 12) := box27029_15_gram3_run0Rows.map Grid.ofRows
private theorem box27029_15_gram3_run0_eq : (box27029_15_gram2_left.bind (run row27029Orientation.signs 5 0xa0515021a1b521b5b781)) = box27029_15_gram3_run0 := by decide +kernel

private theorem box27029_15_gram3_run : box27029_15_gram2_left.bind (run row27029Orientation.signs 5 0xa0515021a1b521b5b781) = box27029_15_gram3_run0 :=
  box27029_15_gram3_run0_eq

private def box27029_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram3_run0 0 0 3 11 (-127797540139662) false).map Grid.toRows)
private def box27029_15_gram3_left : Option (Grid 12) := box27029_15_gram3_leftRows.map Grid.ofRows
private theorem box27029_15_gram3_left_eq : splitChild? row27029Orientation.signs box27029_15_gram3_run0 0 0 3 11 (-127797540139662) false = box27029_15_gram3_left := by decide +kernel

private def box27029_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram3_run0 0 0 3 11 (-127797540139662) true).map Grid.toRows)
private def box27029_15_gram3_right : Option (Grid 12) := box27029_15_gram3_rightRows.map Grid.ofRows
private theorem box27029_15_gram3_right_eq : splitChild? row27029Orientation.signs box27029_15_gram3_run0 0 0 3 11 (-127797540139662) true = box27029_15_gram3_right := by decide +kernel

private def box27029_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram3_left.bind (run row27029Orientation.signs 10 0xa143a341a431a4b0a3b8a1b5ba75b753b043b431))).map Grid.toRows)
private def box27029_15_gram4_run0 : Option (Grid 12) := box27029_15_gram4_run0Rows.map Grid.ofRows
private theorem box27029_15_gram4_run0_eq : (box27029_15_gram3_left.bind (run row27029Orientation.signs 10 0xa143a341a431a4b0a3b8a1b5ba75b753b043b431)) = box27029_15_gram4_run0 := by decide +kernel

private theorem box27029_15_gram4_run : box27029_15_gram3_left.bind (run row27029Orientation.signs 10 0xa143a341a431a4b0a3b8a1b5ba75b753b043b431) = box27029_15_gram4_run0 :=
  box27029_15_gram4_run0_eq

def box27029_15_gram4 : Tree 12 := .close 10 0xa143a341a431a4b0a3b8a1b5ba75b753b043b431
private theorem box27029_15_gram4_checked : box27029_15_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram4_run (by decide +kernel)

private theorem box27029_15_gram5_run : box27029_15_gram3_right.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram3_right :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram3_right

private def box27029_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram3_right 0 0 1 11 (69419402399062) false).map Grid.toRows)
private def box27029_15_gram5_left : Option (Grid 12) := box27029_15_gram5_leftRows.map Grid.ofRows
private theorem box27029_15_gram5_left_eq : splitChild? row27029Orientation.signs box27029_15_gram3_right 0 0 1 11 (69419402399062) false = box27029_15_gram5_left := by decide +kernel

private def box27029_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram3_right 0 0 1 11 (69419402399062) true).map Grid.toRows)
private def box27029_15_gram5_right : Option (Grid 12) := box27029_15_gram5_rightRows.map Grid.ofRows
private theorem box27029_15_gram5_right_eq : splitChild? row27029Orientation.signs box27029_15_gram3_right 0 0 1 11 (69419402399062) true = box27029_15_gram5_right := by decide +kernel

private def box27029_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram5_left.bind (run row27029Orientation.signs 25 0xa054a043a4b1a0b154a1a481b47184715471a371a451a3417431a4b0741073b8a1b571b5ba75b175a0b1b781b751b431b031))).map Grid.toRows)
private def box27029_15_gram6_run0 : Option (Grid 12) := box27029_15_gram6_run0Rows.map Grid.ofRows
private theorem box27029_15_gram6_run0_eq : (box27029_15_gram5_left.bind (run row27029Orientation.signs 25 0xa054a043a4b1a0b154a1a481b47184715471a371a451a3417431a4b0741073b8a1b571b5ba75b175a0b1b781b751b431b031)) = box27029_15_gram6_run0 := by decide +kernel

private theorem box27029_15_gram6_run : box27029_15_gram5_left.bind (run row27029Orientation.signs 25 0xa054a043a4b1a0b154a1a481b47184715471a371a451a3417431a4b0741073b8a1b571b5ba75b175a0b1b781b751b431b031) = box27029_15_gram6_run0 :=
  box27029_15_gram6_run0_eq

def box27029_15_gram6 : Tree 12 := .close 25 0xa054a043a4b1a0b154a1a481b47184715471a371a451a3417431a4b0741073b8a1b571b5ba75b175a0b1b781b751b431b031
private theorem box27029_15_gram6_checked : box27029_15_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram6_run (by decide +kernel)

private def box27029_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram5_right.bind (run row27029Orientation.signs 29 0xa05454a3a04354a15471a341a041a431743171a5a143a341a431a45154717431748384b3a341a4b0b4a0a3b873b8a1b5ba75a0b1b751b431b031))).map Grid.toRows)
private def box27029_15_gram7_run0 : Option (Grid 12) := box27029_15_gram7_run0Rows.map Grid.ofRows
private theorem box27029_15_gram7_run0_eq : (box27029_15_gram5_right.bind (run row27029Orientation.signs 29 0xa05454a3a04354a15471a341a041a431743171a5a143a341a431a45154717431748384b3a341a4b0b4a0a3b873b8a1b5ba75a0b1b751b431b031)) = box27029_15_gram7_run0 := by decide +kernel

private theorem box27029_15_gram7_run : box27029_15_gram5_right.bind (run row27029Orientation.signs 29 0xa05454a3a04354a15471a341a041a431743171a5a143a341a431a45154717431748384b3a341a4b0b4a0a3b873b8a1b5ba75a0b1b751b431b031) = box27029_15_gram7_run0 :=
  box27029_15_gram7_run0_eq

def box27029_15_gram7 : Tree 12 := .close 29 0xa05454a3a04354a15471a341a041a431743171a5a143a341a431a45154717431748384b3a341a4b0b4a0a3b873b8a1b5ba75a0b1b751b431b031
private theorem box27029_15_gram7_checked : box27029_15_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram7_run (by decide +kernel)

def box27029_15_gram5 : Tree 12 := .split 0 0x0 1 11 (69419402399062) box27029_15_gram6 box27029_15_gram7
private theorem box27029_15_gram5_checked : box27029_15_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram5_run box27029_15_gram5_left_eq box27029_15_gram5_right_eq box27029_15_gram6_checked box27029_15_gram7_checked

def box27029_15_gram3 : Tree 12 := .split 5 0xa0515021a1b521b5b781 3 11 (-127797540139662) box27029_15_gram4 box27029_15_gram5
private theorem box27029_15_gram3_checked : box27029_15_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram3_run box27029_15_gram3_left_eq box27029_15_gram3_right_eq box27029_15_gram4_checked box27029_15_gram5_checked

private theorem box27029_15_gram8_run : box27029_15_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram2_right

private def box27029_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram2_right 0 0 3 11 (-127797540139662) false).map Grid.toRows)
private def box27029_15_gram8_left : Option (Grid 12) := box27029_15_gram8_leftRows.map Grid.ofRows
private theorem box27029_15_gram8_left_eq : splitChild? row27029Orientation.signs box27029_15_gram2_right 0 0 3 11 (-127797540139662) false = box27029_15_gram8_left := by decide +kernel

private def box27029_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram2_right 0 0 3 11 (-127797540139662) true).map Grid.toRows)
private def box27029_15_gram8_right : Option (Grid 12) := box27029_15_gram8_rightRows.map Grid.ofRows
private theorem box27029_15_gram8_right_eq : splitChild? row27029Orientation.signs box27029_15_gram2_right 0 0 3 11 (-127797540139662) true = box27029_15_gram8_right := by decide +kernel

private def box27029_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram8_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_15_gram9_run0 : Option (Grid 12) := box27029_15_gram9_run0Rows.map Grid.ofRows
private theorem box27029_15_gram9_run0_eq : (box27029_15_gram8_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_15_gram9_run0 := by decide +kernel

private theorem box27029_15_gram9_run : box27029_15_gram8_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_15_gram9_run0 :=
  box27029_15_gram9_run0_eq

def box27029_15_gram9 : Tree 12 := .close 1 0xb031
private theorem box27029_15_gram9_checked : box27029_15_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram9_run (by decide +kernel)

private theorem box27029_15_gram10_run : box27029_15_gram8_right.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram8_right :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram8_right

private def box27029_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram8_right 0 0 1 11 (109499246756312) false).map Grid.toRows)
private def box27029_15_gram10_left : Option (Grid 12) := box27029_15_gram10_leftRows.map Grid.ofRows
private theorem box27029_15_gram10_left_eq : splitChild? row27029Orientation.signs box27029_15_gram8_right 0 0 1 11 (109499246756312) false = box27029_15_gram10_left := by decide +kernel

private def box27029_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram8_right 0 0 1 11 (109499246756312) true).map Grid.toRows)
private def box27029_15_gram10_right : Option (Grid 12) := box27029_15_gram10_rightRows.map Grid.ofRows
private theorem box27029_15_gram10_right_eq : splitChild? row27029Orientation.signs box27029_15_gram8_right 0 0 1 11 (109499246756312) true = box27029_15_gram10_right := by decide +kernel

private def box27029_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram10_left.bind (run row27029Orientation.signs 5 0xa4b0a051a1b5b043b431))).map Grid.toRows)
private def box27029_15_gram11_run0 : Option (Grid 12) := box27029_15_gram11_run0Rows.map Grid.ofRows
private theorem box27029_15_gram11_run0_eq : (box27029_15_gram10_left.bind (run row27029Orientation.signs 5 0xa4b0a051a1b5b043b431)) = box27029_15_gram11_run0 := by decide +kernel

private theorem box27029_15_gram11_run : box27029_15_gram10_left.bind (run row27029Orientation.signs 5 0xa4b0a051a1b5b043b431) = box27029_15_gram11_run0 :=
  box27029_15_gram11_run0_eq

private def box27029_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram11_run0 0 0 3 11 (-111477345441986) false).map Grid.toRows)
private def box27029_15_gram11_left : Option (Grid 12) := box27029_15_gram11_leftRows.map Grid.ofRows
private theorem box27029_15_gram11_left_eq : splitChild? row27029Orientation.signs box27029_15_gram11_run0 0 0 3 11 (-111477345441986) false = box27029_15_gram11_left := by decide +kernel

private def box27029_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram11_run0 0 0 3 11 (-111477345441986) true).map Grid.toRows)
private def box27029_15_gram11_right : Option (Grid 12) := box27029_15_gram11_rightRows.map Grid.ofRows
private theorem box27029_15_gram11_right_eq : splitChild? row27029Orientation.signs box27029_15_gram11_run0 0 0 3 11 (-111477345441986) true = box27029_15_gram11_right := by decide +kernel

private def box27029_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram11_left.bind (run row27029Orientation.signs 5 0xb0a4ba8484b3b431b031))).map Grid.toRows)
private def box27029_15_gram12_run0 : Option (Grid 12) := box27029_15_gram12_run0Rows.map Grid.ofRows
private theorem box27029_15_gram12_run0_eq : (box27029_15_gram11_left.bind (run row27029Orientation.signs 5 0xb0a4ba8484b3b431b031)) = box27029_15_gram12_run0 := by decide +kernel

private theorem box27029_15_gram12_run : box27029_15_gram11_left.bind (run row27029Orientation.signs 5 0xb0a4ba8484b3b431b031) = box27029_15_gram12_run0 :=
  box27029_15_gram12_run0_eq

def box27029_15_gram12 : Tree 12 := .close 5 0xb0a4ba8484b3b431b031
private theorem box27029_15_gram12_checked : box27029_15_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram12_run (by decide +kernel)

private def box27029_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram11_right.bind (run row27029Orientation.signs 5 0x84b350b1a4b0b043b431))).map Grid.toRows)
private def box27029_15_gram13_run0 : Option (Grid 12) := box27029_15_gram13_run0Rows.map Grid.ofRows
private theorem box27029_15_gram13_run0_eq : (box27029_15_gram11_right.bind (run row27029Orientation.signs 5 0x84b350b1a4b0b043b431)) = box27029_15_gram13_run0 := by decide +kernel

private theorem box27029_15_gram13_run : box27029_15_gram11_right.bind (run row27029Orientation.signs 5 0x84b350b1a4b0b043b431) = box27029_15_gram13_run0 :=
  box27029_15_gram13_run0_eq

private def box27029_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram13_run0 0 0 1 11 (99479285666999) false).map Grid.toRows)
private def box27029_15_gram13_left : Option (Grid 12) := box27029_15_gram13_leftRows.map Grid.ofRows
private theorem box27029_15_gram13_left_eq : splitChild? row27029Orientation.signs box27029_15_gram13_run0 0 0 1 11 (99479285666999) false = box27029_15_gram13_left := by decide +kernel

private def box27029_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram13_run0 0 0 1 11 (99479285666999) true).map Grid.toRows)
private def box27029_15_gram13_right : Option (Grid 12) := box27029_15_gram13_rightRows.map Grid.ofRows
private theorem box27029_15_gram13_right_eq : splitChild? row27029Orientation.signs box27029_15_gram13_run0 0 0 1 11 (99479285666999) true = box27029_15_gram13_right := by decide +kernel

private def box27029_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram13_left.bind (run row27029Orientation.signs 17 0xa341a431a3b8a1b5ba43a143a341a4b0b4a0a1b5a0b4b0838043a0b1a051b431b031))).map Grid.toRows)
private def box27029_15_gram14_run0 : Option (Grid 12) := box27029_15_gram14_run0Rows.map Grid.ofRows
private theorem box27029_15_gram14_run0_eq : (box27029_15_gram13_left.bind (run row27029Orientation.signs 17 0xa341a431a3b8a1b5ba43a143a341a4b0b4a0a1b5a0b4b0838043a0b1a051b431b031)) = box27029_15_gram14_run0 := by decide +kernel

private theorem box27029_15_gram14_run : box27029_15_gram13_left.bind (run row27029Orientation.signs 17 0xa341a431a3b8a1b5ba43a143a341a4b0b4a0a1b5a0b4b0838043a0b1a051b431b031) = box27029_15_gram14_run0 :=
  box27029_15_gram14_run0_eq

def box27029_15_gram14 : Tree 12 := .close 17 0xa341a431a3b8a1b5ba43a143a341a4b0b4a0a1b5a0b4b0838043a0b1a051b431b031
private theorem box27029_15_gram14_checked : box27029_15_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram14_run (by decide +kernel)

private def box27029_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram13_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031))).map Grid.toRows)
private def box27029_15_gram15_run0 : Option (Grid 12) := box27029_15_gram15_run0Rows.map Grid.ofRows
private theorem box27029_15_gram15_run0_eq : (box27029_15_gram13_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031)) = box27029_15_gram15_run0 := by decide +kernel

private theorem box27029_15_gram15_run : box27029_15_gram13_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031) = box27029_15_gram15_run0 :=
  box27029_15_gram15_run0_eq

def box27029_15_gram15 : Tree 12 := .close 8 0xba43a341a4b0b4a0a140a0b4b431b031
private theorem box27029_15_gram15_checked : box27029_15_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram15_run (by decide +kernel)

def box27029_15_gram13 : Tree 12 := .split 5 0x84b350b1a4b0b043b431 1 11 (99479285666999) box27029_15_gram14 box27029_15_gram15
private theorem box27029_15_gram13_checked : box27029_15_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram13_run box27029_15_gram13_left_eq box27029_15_gram13_right_eq box27029_15_gram14_checked box27029_15_gram15_checked

def box27029_15_gram11 : Tree 12 := .split 5 0xa4b0a051a1b5b043b431 3 11 (-111477345441986) box27029_15_gram12 box27029_15_gram13
private theorem box27029_15_gram11_checked : box27029_15_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram11_run box27029_15_gram11_left_eq box27029_15_gram11_right_eq box27029_15_gram12_checked box27029_15_gram13_checked

private def box27029_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram10_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_15_gram16_run0 : Option (Grid 12) := box27029_15_gram16_run0Rows.map Grid.ofRows
private theorem box27029_15_gram16_run0_eq : (box27029_15_gram10_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_15_gram16_run0 := by decide +kernel

private theorem box27029_15_gram16_run : box27029_15_gram10_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_15_gram16_run0 :=
  box27029_15_gram16_run0_eq

def box27029_15_gram16 : Tree 12 := .close 1 0xb031
private theorem box27029_15_gram16_checked : box27029_15_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram16_run (by decide +kernel)

def box27029_15_gram10 : Tree 12 := .split 0 0x0 1 11 (109499246756312) box27029_15_gram11 box27029_15_gram16
private theorem box27029_15_gram10_checked : box27029_15_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram10_run box27029_15_gram10_left_eq box27029_15_gram10_right_eq box27029_15_gram11_checked box27029_15_gram16_checked

def box27029_15_gram8 : Tree 12 := .split 0 0x0 3 11 (-127797540139662) box27029_15_gram9 box27029_15_gram10
private theorem box27029_15_gram8_checked : box27029_15_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram8_run box27029_15_gram8_left_eq box27029_15_gram8_right_eq box27029_15_gram9_checked box27029_15_gram10_checked

def box27029_15_gram2 : Tree 12 := .split 3 0xa053a3b8b483 1 11 (89459324577687) box27029_15_gram3 box27029_15_gram8
theorem box27029_15_gram2_checked : box27029_15_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram2_run box27029_15_gram2_left_eq box27029_15_gram2_right_eq box27029_15_gram3_checked box27029_15_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
