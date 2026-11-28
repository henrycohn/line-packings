module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

/-! # Gram checks for row 27758 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram94_right.bind (run row27758Orientation.signs 2 0x43966194))).map Grid.toRows)
private def box27758_12_gram126_run0 : Option (Grid 12) := box27758_12_gram126_run0Rows.map Grid.ofRows
private theorem box27758_12_gram126_run0_eq : (box27758_12_gram94_right.bind (run row27758Orientation.signs 2 0x43966194)) = box27758_12_gram126_run0 := by decide +kernel

private theorem box27758_12_gram126_run : box27758_12_gram94_right.bind (run row27758Orientation.signs 2 0x43966194) = box27758_12_gram126_run0 :=
  box27758_12_gram126_run0_eq

private def box27758_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram126_run0 0 0 1 9 (170255231025964) false).map Grid.toRows)
private def box27758_12_gram126_left : Option (Grid 12) := box27758_12_gram126_leftRows.map Grid.ofRows
private theorem box27758_12_gram126_left_eq : splitChild? row27758Orientation.signs box27758_12_gram126_run0 0 0 1 9 (170255231025964) false = box27758_12_gram126_left := by decide +kernel

private def box27758_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram126_run0 0 0 1 9 (170255231025964) true).map Grid.toRows)
private def box27758_12_gram126_right : Option (Grid 12) := box27758_12_gram126_rightRows.map Grid.ofRows
private theorem box27758_12_gram126_right_eq : splitChild? row27758Orientation.signs box27758_12_gram126_run0 0 0 1 9 (170255231025964) true = box27758_12_gram126_right := by decide +kernel

private def box27758_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram126_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_12_gram127_run0 : Option (Grid 12) := box27758_12_gram127_run0Rows.map Grid.ofRows
private theorem box27758_12_gram127_run0_eq : (box27758_12_gram126_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_12_gram127_run0 := by decide +kernel

private theorem box27758_12_gram127_run : box27758_12_gram126_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_12_gram127_run0 :=
  box27758_12_gram127_run0_eq

private def box27758_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram127_run0 0 0 4 6 (-52894859058627) false).map Grid.toRows)
private def box27758_12_gram127_left : Option (Grid 12) := box27758_12_gram127_leftRows.map Grid.ofRows
private theorem box27758_12_gram127_left_eq : splitChild? row27758Orientation.signs box27758_12_gram127_run0 0 0 4 6 (-52894859058627) false = box27758_12_gram127_left := by decide +kernel

private def box27758_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram127_run0 0 0 4 6 (-52894859058627) true).map Grid.toRows)
private def box27758_12_gram127_right : Option (Grid 12) := box27758_12_gram127_rightRows.map Grid.ofRows
private theorem box27758_12_gram127_right_eq : splitChild? row27758Orientation.signs box27758_12_gram127_run0 0 0 4 6 (-52894859058627) true = box27758_12_gram127_right := by decide +kernel

private def box27758_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram127_left.bind (run row27758Orientation.signs 1 0x5341))).map Grid.toRows)
private def box27758_12_gram128_run0 : Option (Grid 12) := box27758_12_gram128_run0Rows.map Grid.ofRows
private theorem box27758_12_gram128_run0_eq : (box27758_12_gram127_left.bind (run row27758Orientation.signs 1 0x5341)) = box27758_12_gram128_run0 := by decide +kernel

private theorem box27758_12_gram128_run : box27758_12_gram127_left.bind (run row27758Orientation.signs 1 0x5341) = box27758_12_gram128_run0 :=
  box27758_12_gram128_run0_eq

private def box27758_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram128_run0 0 0 1 9 (151087571574626) false).map Grid.toRows)
private def box27758_12_gram128_left : Option (Grid 12) := box27758_12_gram128_leftRows.map Grid.ofRows
private theorem box27758_12_gram128_left_eq : splitChild? row27758Orientation.signs box27758_12_gram128_run0 0 0 1 9 (151087571574626) false = box27758_12_gram128_left := by decide +kernel

private def box27758_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram128_run0 0 0 1 9 (151087571574626) true).map Grid.toRows)
private def box27758_12_gram128_right : Option (Grid 12) := box27758_12_gram128_rightRows.map Grid.ofRows
private theorem box27758_12_gram128_right_eq : splitChild? row27758Orientation.signs box27758_12_gram128_run0 0 0 1 9 (151087571574626) true = box27758_12_gram128_right := by decide +kernel

private def box27758_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram128_left.bind (run row27758Orientation.signs 11 0x61846593849387418641534161948193439150919541))).map Grid.toRows)
private def box27758_12_gram129_run0 : Option (Grid 12) := box27758_12_gram129_run0Rows.map Grid.ofRows
private theorem box27758_12_gram129_run0_eq : (box27758_12_gram128_left.bind (run row27758Orientation.signs 11 0x61846593849387418641534161948193439150919541)) = box27758_12_gram129_run0 := by decide +kernel

private theorem box27758_12_gram129_run : box27758_12_gram128_left.bind (run row27758Orientation.signs 11 0x61846593849387418641534161948193439150919541) = box27758_12_gram129_run0 :=
  box27758_12_gram129_run0_eq

private def box27758_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram129_run0 0 0 4 6 (-64015979835057) false).map Grid.toRows)
private def box27758_12_gram129_left : Option (Grid 12) := box27758_12_gram129_leftRows.map Grid.ofRows
private theorem box27758_12_gram129_left_eq : splitChild? row27758Orientation.signs box27758_12_gram129_run0 0 0 4 6 (-64015979835057) false = box27758_12_gram129_left := by decide +kernel

private def box27758_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram129_run0 0 0 4 6 (-64015979835057) true).map Grid.toRows)
private def box27758_12_gram129_right : Option (Grid 12) := box27758_12_gram129_rightRows.map Grid.ofRows
private theorem box27758_12_gram129_right_eq : splitChild? row27758Orientation.signs box27758_12_gram129_run0 0 0 4 6 (-64015979835057) true = box27758_12_gram129_right := by decide +kernel

private def box27758_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram129_left.bind (run row27758Orientation.signs 32 0x9054958390535031539885a686a58593a861a84085a6a16565938043a871a461a06186416541534160314396a1656394609461848493864165414031439663946194))).map Grid.toRows)
private def box27758_12_gram130_run0 : Option (Grid 12) := box27758_12_gram130_run0Rows.map Grid.ofRows
private theorem box27758_12_gram130_run0_eq : (box27758_12_gram129_left.bind (run row27758Orientation.signs 32 0x9054958390535031539885a686a58593a861a84085a6a16565938043a871a461a06186416541534160314396a1656394609461848493864165414031439663946194)) = box27758_12_gram130_run0 := by decide +kernel

private def box27758_12_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram130_run0.bind (run row27758Orientation.signs 1 0x9054))).map Grid.toRows)
private def box27758_12_gram130_run32 : Option (Grid 12) := box27758_12_gram130_run32Rows.map Grid.ofRows
private theorem box27758_12_gram130_run32_eq : (box27758_12_gram130_run0.bind (run row27758Orientation.signs 1 0x9054)) = box27758_12_gram130_run32 := by decide +kernel

private theorem box27758_12_gram130_run : box27758_12_gram129_left.bind (run row27758Orientation.signs 33 0x9054958390535031539885a686a58593a861a84085a6a16565938043a871a461a06186416541534160314396a1656394609461848493864165414031439663946194) = box27758_12_gram130_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x9054958390535031539885a686a58593a861a84085a6a16565938043a871a461a06186416541534160314396a1656394609461848493864165414031439663946194 box27758_12_gram130_run0_eq (box27758_12_gram130_run32_eq)

def box27758_12_gram130 : Tree 12 := .close 33 0x9054958390535031539885a686a58593a861a84085a6a16565938043a871a461a06186416541534160314396a1656394609461848493864165414031439663946194
private theorem box27758_12_gram130_checked : box27758_12_gram130.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram129_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram130_run (by decide +kernel)

private def box27758_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram129_right.bind (run row27758Orientation.signs 20 0x81a6a186a165869461846593849381939143a871654153414396a165639471946194618497646541))).map Grid.toRows)
private def box27758_12_gram131_run0 : Option (Grid 12) := box27758_12_gram131_run0Rows.map Grid.ofRows
private theorem box27758_12_gram131_run0_eq : (box27758_12_gram129_right.bind (run row27758Orientation.signs 20 0x81a6a186a165869461846593849381939143a871654153414396a165639471946194618497646541)) = box27758_12_gram131_run0 := by decide +kernel

private theorem box27758_12_gram131_run : box27758_12_gram129_right.bind (run row27758Orientation.signs 20 0x81a6a186a165869461846593849381939143a871654153414396a165639471946194618497646541) = box27758_12_gram131_run0 :=
  box27758_12_gram131_run0_eq

def box27758_12_gram131 : Tree 12 := .close 20 0x81a6a186a165869461846593849381939143a871654153414396a165639471946194618497646541
private theorem box27758_12_gram131_checked : box27758_12_gram131.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram129_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram131_run (by decide +kernel)

def box27758_12_gram129 : Tree 12 := .split 11 0x61846593849387418641534161948193439150919541 4 6 (-64015979835057) box27758_12_gram130 box27758_12_gram131
private theorem box27758_12_gram129_checked : box27758_12_gram129.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram128_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram129_run box27758_12_gram129_left_eq box27758_12_gram129_right_eq box27758_12_gram130_checked box27758_12_gram131_checked

private def box27758_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram128_right.bind (run row27758Orientation.signs 17 0x85a685936593a841864165415341a495a16561946184659384938193654343919541))).map Grid.toRows)
private def box27758_12_gram132_run0 : Option (Grid 12) := box27758_12_gram132_run0Rows.map Grid.ofRows
private theorem box27758_12_gram132_run0_eq : (box27758_12_gram128_right.bind (run row27758Orientation.signs 17 0x85a685936593a841864165415341a495a16561946184659384938193654343919541)) = box27758_12_gram132_run0 := by decide +kernel

private theorem box27758_12_gram132_run : box27758_12_gram128_right.bind (run row27758Orientation.signs 17 0x85a685936593a841864165415341a495a16561946184659384938193654343919541) = box27758_12_gram132_run0 :=
  box27758_12_gram132_run0_eq

def box27758_12_gram132 : Tree 12 := .close 17 0x85a685936593a841864165415341a495a16561946184659384938193654343919541
private theorem box27758_12_gram132_checked : box27758_12_gram132.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram132_run (by decide +kernel)

def box27758_12_gram128 : Tree 12 := .split 1 0x5341 1 9 (151087571574626) box27758_12_gram129 box27758_12_gram132
private theorem box27758_12_gram128_checked : box27758_12_gram128.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram127_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram128_run box27758_12_gram128_left_eq box27758_12_gram128_right_eq box27758_12_gram129_checked box27758_12_gram132_checked

private def box27758_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram127_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_12_gram133_run0 : Option (Grid 12) := box27758_12_gram133_run0Rows.map Grid.ofRows
private theorem box27758_12_gram133_run0_eq : (box27758_12_gram127_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_12_gram133_run0 := by decide +kernel

private theorem box27758_12_gram133_run : box27758_12_gram127_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_12_gram133_run0 :=
  box27758_12_gram133_run0_eq

def box27758_12_gram133 : Tree 12 := .close 2 0x94314396
private theorem box27758_12_gram133_checked : box27758_12_gram133.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram127_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram133_run (by decide +kernel)

def box27758_12_gram127 : Tree 12 := .split 1 0x4391 4 6 (-52894859058627) box27758_12_gram128 box27758_12_gram133
private theorem box27758_12_gram127_checked : box27758_12_gram127.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram126_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram127_run box27758_12_gram127_left_eq box27758_12_gram127_right_eq box27758_12_gram128_checked box27758_12_gram133_checked

private def box27758_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram126_right.bind (run row27758Orientation.signs 5 0x10966184819391434391))).map Grid.toRows)
private def box27758_12_gram134_run0 : Option (Grid 12) := box27758_12_gram134_run0Rows.map Grid.ofRows
private theorem box27758_12_gram134_run0_eq : (box27758_12_gram126_right.bind (run row27758Orientation.signs 5 0x10966184819391434391)) = box27758_12_gram134_run0 := by decide +kernel

private theorem box27758_12_gram134_run : box27758_12_gram126_right.bind (run row27758Orientation.signs 5 0x10966184819391434391) = box27758_12_gram134_run0 :=
  box27758_12_gram134_run0_eq

def box27758_12_gram134 : Tree 12 := .close 5 0x10966184819391434391
private theorem box27758_12_gram134_checked : box27758_12_gram134.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram126_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram134_run (by decide +kernel)

def box27758_12_gram126 : Tree 12 := .split 2 0x43966194 1 9 (170255231025964) box27758_12_gram127 box27758_12_gram134
theorem box27758_12_gram126_checked : box27758_12_gram126.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram126_run box27758_12_gram126_left_eq box27758_12_gram126_right_eq box27758_12_gram127_checked box27758_12_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
