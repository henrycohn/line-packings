module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram204_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram226_run0 : Option (Grid 12) := box30328_27_gram226_run0Rows.map Grid.ofRows
private theorem box30328_27_gram226_run0_eq : (box30328_27_gram204_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_27_gram226_run0 := by decide +kernel

private theorem box30328_27_gram226_run : box30328_27_gram204_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_27_gram226_run0 :=
  box30328_27_gram226_run0_eq

private def box30328_27_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram226_run0 0 0 0 5 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram226_left : Option (Grid 12) := box30328_27_gram226_leftRows.map Grid.ofRows
private theorem box30328_27_gram226_left_eq : splitChild? row30328Orientation.signs box30328_27_gram226_run0 0 0 0 5 (141186272924059) false = box30328_27_gram226_left := by decide +kernel

private def box30328_27_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram226_run0 0 0 0 5 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram226_right : Option (Grid 12) := box30328_27_gram226_rightRows.map Grid.ofRows
private theorem box30328_27_gram226_right_eq : splitChild? row30328Orientation.signs box30328_27_gram226_run0 0 0 0 5 (141186272924059) true = box30328_27_gram226_right := by decide +kernel

private def box30328_27_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram226_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_27_gram227_run0 : Option (Grid 12) := box30328_27_gram227_run0Rows.map Grid.ofRows
private theorem box30328_27_gram227_run0_eq : (box30328_27_gram226_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_27_gram227_run0 := by decide +kernel

private theorem box30328_27_gram227_run : box30328_27_gram226_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_27_gram227_run0 :=
  box30328_27_gram227_run0_eq

private def box30328_27_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram227_run0 0 0 0 7 (50821322375375) false).map Grid.toRows)
private def box30328_27_gram227_left : Option (Grid 12) := box30328_27_gram227_leftRows.map Grid.ofRows
private theorem box30328_27_gram227_left_eq : splitChild? row30328Orientation.signs box30328_27_gram227_run0 0 0 0 7 (50821322375375) false = box30328_27_gram227_left := by decide +kernel

private def box30328_27_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram227_run0 0 0 0 7 (50821322375375) true).map Grid.toRows)
private def box30328_27_gram227_right : Option (Grid 12) := box30328_27_gram227_rightRows.map Grid.ofRows
private theorem box30328_27_gram227_right_eq : splitChild? row30328Orientation.signs box30328_27_gram227_run0 0 0 0 7 (50821322375375) true = box30328_27_gram227_right := by decide +kernel

private def box30328_27_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram227_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072))).map Grid.toRows)
private def box30328_27_gram228_run0 : Option (Grid 12) := box30328_27_gram228_run0Rows.map Grid.ofRows
private theorem box30328_27_gram228_run0_eq : (box30328_27_gram227_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072)) = box30328_27_gram228_run0 := by decide +kernel

private theorem box30328_27_gram228_run : box30328_27_gram227_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072) = box30328_27_gram228_run0 :=
  box30328_27_gram228_run0_eq

def box30328_27_gram228 : Tree 12 := .close 7 0x70a5a075a051a120a0b7b0a7a072
private theorem box30328_27_gram228_checked : box30328_27_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram227_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram228_run (by decide +kernel)

private theorem box30328_27_gram229_run : box30328_27_gram227_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram227_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram227_right

private def box30328_27_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram227_right 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram229_left : Option (Grid 12) := box30328_27_gram229_leftRows.map Grid.ofRows
private theorem box30328_27_gram229_left_eq : splitChild? row30328Orientation.signs box30328_27_gram227_right 0 0 5 7 (-148230337958779) false = box30328_27_gram229_left := by decide +kernel

private def box30328_27_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram227_right 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram229_right : Option (Grid 12) := box30328_27_gram229_rightRows.map Grid.ofRows
private theorem box30328_27_gram229_right_eq : splitChild? row30328Orientation.signs box30328_27_gram227_right 0 0 5 7 (-148230337958779) true = box30328_27_gram229_right := by decide +kernel

private def box30328_27_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram229_left.bind (run row30328Orientation.signs 13 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_27_gram230_run0 : Option (Grid 12) := box30328_27_gram230_run0Rows.map Grid.ofRows
private theorem box30328_27_gram230_run0_eq : (box30328_27_gram229_left.bind (run row30328Orientation.signs 13 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75)) = box30328_27_gram230_run0 := by decide +kernel

private theorem box30328_27_gram230_run : box30328_27_gram229_left.bind (run row30328Orientation.signs 13 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75) = box30328_27_gram230_run0 :=
  box30328_27_gram230_run0_eq

def box30328_27_gram230 : Tree 12 := .close 13 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_27_gram230_checked : box30328_27_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram229_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram230_run (by decide +kernel)

private def box30328_27_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram229_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_27_gram231_run0 : Option (Grid 12) := box30328_27_gram231_run0Rows.map Grid.ofRows
private theorem box30328_27_gram231_run0_eq : (box30328_27_gram229_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75)) = box30328_27_gram231_run0 := by decide +kernel

private theorem box30328_27_gram231_run : box30328_27_gram229_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75) = box30328_27_gram231_run0 :=
  box30328_27_gram231_run0_eq

def box30328_27_gram231 : Tree 12 := .close 7 0x50717150712072b5b2a571a5ba75
private theorem box30328_27_gram231_checked : box30328_27_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram229_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram231_run (by decide +kernel)

def box30328_27_gram229 : Tree 12 := .split 0 0x0 5 7 (-148230337958779) box30328_27_gram230 box30328_27_gram231
private theorem box30328_27_gram229_checked : box30328_27_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram227_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram229_run box30328_27_gram229_left_eq box30328_27_gram229_right_eq box30328_27_gram230_checked box30328_27_gram231_checked

def box30328_27_gram227 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (50821322375375) box30328_27_gram228 box30328_27_gram229
private theorem box30328_27_gram227_checked : box30328_27_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram226_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram227_run box30328_27_gram227_left_eq box30328_27_gram227_right_eq box30328_27_gram228_checked box30328_27_gram229_checked

private def box30328_27_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram226_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram232_run0 : Option (Grid 12) := box30328_27_gram232_run0Rows.map Grid.ofRows
private theorem box30328_27_gram232_run0_eq : (box30328_27_gram226_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram232_run0 := by decide +kernel

private theorem box30328_27_gram232_run : box30328_27_gram226_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram232_run0 :=
  box30328_27_gram232_run0_eq

private def box30328_27_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram232_run0 0 0 0 7 (50821322375375) false).map Grid.toRows)
private def box30328_27_gram232_left : Option (Grid 12) := box30328_27_gram232_leftRows.map Grid.ofRows
private theorem box30328_27_gram232_left_eq : splitChild? row30328Orientation.signs box30328_27_gram232_run0 0 0 0 7 (50821322375375) false = box30328_27_gram232_left := by decide +kernel

private def box30328_27_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram232_run0 0 0 0 7 (50821322375375) true).map Grid.toRows)
private def box30328_27_gram232_right : Option (Grid 12) := box30328_27_gram232_rightRows.map Grid.ofRows
private theorem box30328_27_gram232_right_eq : splitChild? row30328Orientation.signs box30328_27_gram232_run0 0 0 0 7 (50821322375375) true = box30328_27_gram232_right := by decide +kernel

private def box30328_27_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram232_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_27_gram233_run0 : Option (Grid 12) := box30328_27_gram233_run0Rows.map Grid.ofRows
private theorem box30328_27_gram233_run0_eq : (box30328_27_gram232_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_27_gram233_run0 := by decide +kernel

private theorem box30328_27_gram233_run : box30328_27_gram232_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_27_gram233_run0 :=
  box30328_27_gram233_run0_eq

private def box30328_27_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram233_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram233_left : Option (Grid 12) := box30328_27_gram233_leftRows.map Grid.ofRows
private theorem box30328_27_gram233_left_eq : splitChild? row30328Orientation.signs box30328_27_gram233_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram233_left := by decide +kernel

private def box30328_27_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram233_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram233_right : Option (Grid 12) := box30328_27_gram233_rightRows.map Grid.ofRows
private theorem box30328_27_gram233_right_eq : splitChild? row30328Orientation.signs box30328_27_gram233_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram233_right := by decide +kernel

private def box30328_27_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram233_left.bind (run row30328Orientation.signs 11 0x71a2a1722170725071507120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_27_gram234_run0 : Option (Grid 12) := box30328_27_gram234_run0Rows.map Grid.ofRows
private theorem box30328_27_gram234_run0_eq : (box30328_27_gram233_left.bind (run row30328Orientation.signs 11 0x71a2a1722170725071507120721072b5b2a571a5ba75)) = box30328_27_gram234_run0 := by decide +kernel

private theorem box30328_27_gram234_run : box30328_27_gram233_left.bind (run row30328Orientation.signs 11 0x71a2a1722170725071507120721072b5b2a571a5ba75) = box30328_27_gram234_run0 :=
  box30328_27_gram234_run0_eq

def box30328_27_gram234 : Tree 12 := .close 11 0x71a2a1722170725071507120721072b5b2a571a5ba75
private theorem box30328_27_gram234_checked : box30328_27_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram233_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram234_run (by decide +kernel)

private def box30328_27_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram233_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_27_gram235_run0 : Option (Grid 12) := box30328_27_gram235_run0Rows.map Grid.ofRows
private theorem box30328_27_gram235_run0_eq : (box30328_27_gram233_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_27_gram235_run0 := by decide +kernel

private theorem box30328_27_gram235_run : box30328_27_gram233_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_27_gram235_run0 :=
  box30328_27_gram235_run0_eq

def box30328_27_gram235 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_27_gram235_checked : box30328_27_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram233_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram235_run (by decide +kernel)

def box30328_27_gram233 : Tree 12 := .split 1 0x7120 5 7 (-148230337958779) box30328_27_gram234 box30328_27_gram235
private theorem box30328_27_gram233_checked : box30328_27_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram233_run box30328_27_gram233_left_eq box30328_27_gram233_right_eq box30328_27_gram234_checked box30328_27_gram235_checked

private theorem box30328_27_gram236_run : box30328_27_gram232_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram232_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram232_right

private def box30328_27_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram232_right 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram236_left : Option (Grid 12) := box30328_27_gram236_leftRows.map Grid.ofRows
private theorem box30328_27_gram236_left_eq : splitChild? row30328Orientation.signs box30328_27_gram232_right 0 0 5 7 (-148230337958779) false = box30328_27_gram236_left := by decide +kernel

private def box30328_27_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram232_right 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram236_right : Option (Grid 12) := box30328_27_gram236_rightRows.map Grid.ofRows
private theorem box30328_27_gram236_right_eq : splitChild? row30328Orientation.signs box30328_27_gram232_right 0 0 5 7 (-148230337958779) true = box30328_27_gram236_right := by decide +kernel

private def box30328_27_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram236_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram237_run0 : Option (Grid 12) := box30328_27_gram237_run0Rows.map Grid.ofRows
private theorem box30328_27_gram237_run0_eq : (box30328_27_gram236_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_27_gram237_run0 := by decide +kernel

private theorem box30328_27_gram237_run : box30328_27_gram236_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_27_gram237_run0 :=
  box30328_27_gram237_run0_eq

def box30328_27_gram237 : Tree 12 := .close 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_27_gram237_checked : box30328_27_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram237_run (by decide +kernel)

private def box30328_27_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram236_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75))).map Grid.toRows)
private def box30328_27_gram238_run0 : Option (Grid 12) := box30328_27_gram238_run0Rows.map Grid.ofRows
private theorem box30328_27_gram238_run0_eq : (box30328_27_gram236_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75)) = box30328_27_gram238_run0 := by decide +kernel

private theorem box30328_27_gram238_run : box30328_27_gram236_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75) = box30328_27_gram238_run0 :=
  box30328_27_gram238_run0_eq

def box30328_27_gram238 : Tree 12 := .close 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75
private theorem box30328_27_gram238_checked : box30328_27_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram236_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram238_run (by decide +kernel)

def box30328_27_gram236 : Tree 12 := .split 0 0x0 5 7 (-148230337958779) box30328_27_gram237 box30328_27_gram238
private theorem box30328_27_gram236_checked : box30328_27_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram232_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram236_run box30328_27_gram236_left_eq box30328_27_gram236_right_eq box30328_27_gram237_checked box30328_27_gram238_checked

def box30328_27_gram232 : Tree 12 := .split 1 0x2150 0 7 (50821322375375) box30328_27_gram233 box30328_27_gram236
private theorem box30328_27_gram232_checked : box30328_27_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram226_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram232_run box30328_27_gram232_left_eq box30328_27_gram232_right_eq box30328_27_gram233_checked box30328_27_gram236_checked

def box30328_27_gram226 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (141186272924059) box30328_27_gram227 box30328_27_gram232
theorem box30328_27_gram226_checked : box30328_27_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram204_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram226_run box30328_27_gram226_left_eq box30328_27_gram226_right_eq box30328_27_gram227_checked box30328_27_gram232_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
