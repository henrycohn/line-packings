module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

/-! # Gram checks for row 23072 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram50_right.bind (run row23072Orientation.signs 4 0x65b2b253b351b251))).map Grid.toRows)
private def box23072_11_gram72_run0 : Option (Grid 12) := box23072_11_gram72_run0Rows.map Grid.ofRows
private theorem box23072_11_gram72_run0_eq : (box23072_11_gram50_right.bind (run row23072Orientation.signs 4 0x65b2b253b351b251)) = box23072_11_gram72_run0 := by decide +kernel

private theorem box23072_11_gram72_run : box23072_11_gram50_right.bind (run row23072Orientation.signs 4 0x65b2b253b351b251) = box23072_11_gram72_run0 :=
  box23072_11_gram72_run0_eq

private def box23072_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram72_run0 0 0 0 5 (165254104200589) false).map Grid.toRows)
private def box23072_11_gram72_left : Option (Grid 12) := box23072_11_gram72_leftRows.map Grid.ofRows
private theorem box23072_11_gram72_left_eq : splitChild? row23072Orientation.signs box23072_11_gram72_run0 0 0 0 5 (165254104200589) false = box23072_11_gram72_left := by decide +kernel

private def box23072_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram72_run0 0 0 0 5 (165254104200589) true).map Grid.toRows)
private def box23072_11_gram72_right : Option (Grid 12) := box23072_11_gram72_rightRows.map Grid.ofRows
private theorem box23072_11_gram72_right_eq : splitChild? row23072Orientation.signs box23072_11_gram72_run0 0 0 0 5 (165254104200589) true = box23072_11_gram72_right := by decide +kernel

private def box23072_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram72_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310))).map Grid.toRows)
private def box23072_11_gram73_run0 : Option (Grid 12) := box23072_11_gram73_run0Rows.map Grid.ofRows
private theorem box23072_11_gram73_run0_eq : (box23072_11_gram72_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310)) = box23072_11_gram73_run0 := by decide +kernel

private theorem box23072_11_gram73_run : box23072_11_gram72_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310) = box23072_11_gram73_run0 :=
  box23072_11_gram73_run0_eq

def box23072_11_gram73 : Tree 12 := .close 6 0x521021b6b253615221505310
private theorem box23072_11_gram73_checked : box23072_11_gram73.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram73_run (by decide +kernel)

private def box23072_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram72_right.bind (run row23072Orientation.signs 19 0x74bab490b9607064b253768132b0b06286b174ba61b5b753b253b4607385b351b05171205310))).map Grid.toRows)
private def box23072_11_gram74_run0 : Option (Grid 12) := box23072_11_gram74_run0Rows.map Grid.ofRows
private theorem box23072_11_gram74_run0_eq : (box23072_11_gram72_right.bind (run row23072Orientation.signs 19 0x74bab490b9607064b253768132b0b06286b174ba61b5b753b253b4607385b351b05171205310)) = box23072_11_gram74_run0 := by decide +kernel

private theorem box23072_11_gram74_run : box23072_11_gram72_right.bind (run row23072Orientation.signs 19 0x74bab490b9607064b253768132b0b06286b174ba61b5b753b253b4607385b351b05171205310) = box23072_11_gram74_run0 :=
  box23072_11_gram74_run0_eq

private def box23072_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram74_run0 0 0 1 11 (181527676640251) false).map Grid.toRows)
private def box23072_11_gram74_left : Option (Grid 12) := box23072_11_gram74_leftRows.map Grid.ofRows
private theorem box23072_11_gram74_left_eq : splitChild? row23072Orientation.signs box23072_11_gram74_run0 0 0 1 11 (181527676640251) false = box23072_11_gram74_left := by decide +kernel

private def box23072_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram74_run0 0 0 1 11 (181527676640251) true).map Grid.toRows)
private def box23072_11_gram74_right : Option (Grid 12) := box23072_11_gram74_rightRows.map Grid.ofRows
private theorem box23072_11_gram74_right_eq : splitChild? row23072Orientation.signs box23072_11_gram74_run0 0 0 1 11 (181527676640251) true = box23072_11_gram74_right := by decide +kernel

private def box23072_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram74_left.bind (run row23072Orientation.signs 32 0x764074bab781b45164907160547661b5706490b365b2b06260527681b32164907460712074ba76b861b521b57064b253215365b2605286b1b7817681b261b321b490b9607120321021b661b57064b253215365b2b0627681b05132b0b2607120))).map Grid.toRows)
private def box23072_11_gram75_run0 : Option (Grid 12) := box23072_11_gram75_run0Rows.map Grid.ofRows
private theorem box23072_11_gram75_run0_eq : (box23072_11_gram74_left.bind (run row23072Orientation.signs 32 0x764074bab781b45164907160547661b5706490b365b2b06260527681b32164907460712074ba76b861b521b57064b253215365b2605286b1b7817681b261b321b490b9607120321021b661b57064b253215365b2b0627681b05132b0b2607120)) = box23072_11_gram75_run0 := by decide +kernel

private def box23072_11_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram75_run0.bind (run row23072Orientation.signs 16 0x764074bab781b45164907160547661b5706490b365b2b06260527681b3216490))).map Grid.toRows)
private def box23072_11_gram75_run32 : Option (Grid 12) := box23072_11_gram75_run32Rows.map Grid.ofRows
private theorem box23072_11_gram75_run32_eq : (box23072_11_gram75_run0.bind (run row23072Orientation.signs 16 0x764074bab781b45164907160547661b5706490b365b2b06260527681b3216490)) = box23072_11_gram75_run32 := by decide +kernel

private theorem box23072_11_gram75_run : box23072_11_gram74_left.bind (run row23072Orientation.signs 48 0x764074bab781b45164907160547661b5706490b365b2b06260527681b32164907460712074ba76b861b521b57064b253215365b2605286b1b7817681b261b321b490b9607120321021b661b57064b253215365b2b0627681b05132b0b2607120) = box23072_11_gram75_run32 :=
  run_from_eq row23072Orientation.signs 32 16 0x764074bab781b45164907160547661b5706490b365b2b06260527681b32164907460712074ba76b861b521b57064b253215365b2605286b1b7817681b261b321b490b9607120321021b661b57064b253215365b2b0627681b05132b0b2607120 box23072_11_gram75_run0_eq (box23072_11_gram75_run32_eq)

def box23072_11_gram75 : Tree 12 := .close 48 0x764074bab781b45164907160547661b5706490b365b2b06260527681b32164907460712074ba76b861b521b57064b253215365b2605286b1b7817681b261b321b490b9607120321021b661b57064b253215365b2b0627681b05132b0b2607120
private theorem box23072_11_gram75_checked : box23072_11_gram75.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram75_run (by decide +kernel)

private def box23072_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram74_right.bind (run row23072Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23072_11_gram76_run0 : Option (Grid 12) := box23072_11_gram76_run0Rows.map Grid.ofRows
private theorem box23072_11_gram76_run0_eq : (box23072_11_gram74_right.bind (run row23072Orientation.signs 1 0xb031)) = box23072_11_gram76_run0 := by decide +kernel

private theorem box23072_11_gram76_run : box23072_11_gram74_right.bind (run row23072Orientation.signs 1 0xb031) = box23072_11_gram76_run0 :=
  box23072_11_gram76_run0_eq

def box23072_11_gram76 : Tree 12 := .close 1 0xb031
private theorem box23072_11_gram76_checked : box23072_11_gram76.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram76_run (by decide +kernel)

def box23072_11_gram74 : Tree 12 := .split 19 0x74bab490b9607064b253768132b0b06286b174ba61b5b753b253b4607385b351b05171205310 1 11 (181527676640251) box23072_11_gram75 box23072_11_gram76
private theorem box23072_11_gram74_checked : box23072_11_gram74.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram74_run box23072_11_gram74_left_eq box23072_11_gram74_right_eq box23072_11_gram75_checked box23072_11_gram76_checked

def box23072_11_gram72 : Tree 12 := .split 4 0x65b2b253b351b251 0 5 (165254104200589) box23072_11_gram73 box23072_11_gram74
theorem box23072_11_gram72_checked : box23072_11_gram72.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram72_run box23072_11_gram72_left_eq box23072_11_gram72_right_eq box23072_11_gram73_checked box23072_11_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
