module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

/-! # Gram checks for row 26365 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_8_gram84_run : box26365_8_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram0_right

private def box26365_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram0_right 0 0 2 4 (-108905586880380) false).map Grid.toRows)
private def box26365_8_gram84_left : Option (Grid 12) := box26365_8_gram84_leftRows.map Grid.ofRows
private theorem box26365_8_gram84_left_eq : splitChild? row26365Orientation.signs box26365_8_gram0_right 0 0 2 4 (-108905586880380) false = box26365_8_gram84_left := by decide +kernel

private def box26365_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram0_right 0 0 2 4 (-108905586880380) true).map Grid.toRows)
private def box26365_8_gram84_right : Option (Grid 12) := box26365_8_gram84_rightRows.map Grid.ofRows
private theorem box26365_8_gram84_right_eq : splitChild? row26365Orientation.signs box26365_8_gram0_right 0 0 2 4 (-108905586880380) true = box26365_8_gram84_right := by decide +kernel

private def box26365_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram84_left.bind (run row26365Orientation.signs 11 0xa186a821a16590419042843291324231924032402140))).map Grid.toRows)
private def box26365_8_gram85_run0 : Option (Grid 12) := box26365_8_gram85_run0Rows.map Grid.ofRows
private theorem box26365_8_gram85_run0_eq : (box26365_8_gram84_left.bind (run row26365Orientation.signs 11 0xa186a821a16590419042843291324231924032402140)) = box26365_8_gram85_run0 := by decide +kernel

private theorem box26365_8_gram85_run : box26365_8_gram84_left.bind (run row26365Orientation.signs 11 0xa186a821a16590419042843291324231924032402140) = box26365_8_gram85_run0 :=
  box26365_8_gram85_run0_eq

private def box26365_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram85_run0 0 0 2 9 (-73710482988819) false).map Grid.toRows)
private def box26365_8_gram85_left : Option (Grid 12) := box26365_8_gram85_leftRows.map Grid.ofRows
private theorem box26365_8_gram85_left_eq : splitChild? row26365Orientation.signs box26365_8_gram85_run0 0 0 2 9 (-73710482988819) false = box26365_8_gram85_left := by decide +kernel

private def box26365_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram85_run0 0 0 2 9 (-73710482988819) true).map Grid.toRows)
private def box26365_8_gram85_right : Option (Grid 12) := box26365_8_gram85_rightRows.map Grid.ofRows
private theorem box26365_8_gram85_right_eq : splitChild? row26365Orientation.signs box26365_8_gram85_run0 0 0 2 9 (-73710482988819) true = box26365_8_gram85_right := by decide +kernel

private theorem box26365_8_gram86_run : box26365_8_gram85_left.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram85_left :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram85_left

private def box26365_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram85_left 0 0 2 4 (-143245745537621) false).map Grid.toRows)
private def box26365_8_gram86_left : Option (Grid 12) := box26365_8_gram86_leftRows.map Grid.ofRows
private theorem box26365_8_gram86_left_eq : splitChild? row26365Orientation.signs box26365_8_gram85_left 0 0 2 4 (-143245745537621) false = box26365_8_gram86_left := by decide +kernel

private def box26365_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram85_left 0 0 2 4 (-143245745537621) true).map Grid.toRows)
private def box26365_8_gram86_right : Option (Grid 12) := box26365_8_gram86_rightRows.map Grid.ofRows
private theorem box26365_8_gram86_right_eq : splitChild? row26365Orientation.signs box26365_8_gram85_left 0 0 2 4 (-143245745537621) true = box26365_8_gram86_right := by decide +kernel

private def box26365_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram86_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_8_gram87_run0 : Option (Grid 12) := box26365_8_gram87_run0Rows.map Grid.ofRows
private theorem box26365_8_gram87_run0_eq : (box26365_8_gram86_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_8_gram87_run0 := by decide +kernel

private theorem box26365_8_gram87_run : box26365_8_gram86_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_8_gram87_run0 :=
  box26365_8_gram87_run0_eq

def box26365_8_gram87 : Tree 12 := .close 1 0x4120
private theorem box26365_8_gram87_checked : box26365_8_gram87.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram86_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram87_run (by decide +kernel)

private def box26365_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram86_right.bind (run row26365Orientation.signs 20 0xa16565a1a261a186a821a16565a1a261a186a8219640a16563942194986460929642904265a1a261))).map Grid.toRows)
private def box26365_8_gram88_run0 : Option (Grid 12) := box26365_8_gram88_run0Rows.map Grid.ofRows
private theorem box26365_8_gram88_run0_eq : (box26365_8_gram86_right.bind (run row26365Orientation.signs 20 0xa16565a1a261a186a821a16565a1a261a186a8219640a16563942194986460929642904265a1a261)) = box26365_8_gram88_run0 := by decide +kernel

private theorem box26365_8_gram88_run : box26365_8_gram86_right.bind (run row26365Orientation.signs 20 0xa16565a1a261a186a821a16565a1a261a186a8219640a16563942194986460929642904265a1a261) = box26365_8_gram88_run0 :=
  box26365_8_gram88_run0_eq

private def box26365_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram88_run0 0 0 2 9 (-94191201669160) false).map Grid.toRows)
private def box26365_8_gram88_left : Option (Grid 12) := box26365_8_gram88_leftRows.map Grid.ofRows
private theorem box26365_8_gram88_left_eq : splitChild? row26365Orientation.signs box26365_8_gram88_run0 0 0 2 9 (-94191201669160) false = box26365_8_gram88_left := by decide +kernel

private def box26365_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram88_run0 0 0 2 9 (-94191201669160) true).map Grid.toRows)
private def box26365_8_gram88_right : Option (Grid 12) := box26365_8_gram88_rightRows.map Grid.ofRows
private theorem box26365_8_gram88_right_eq : splitChild? row26365Orientation.signs box26365_8_gram88_run0 0 0 2 9 (-94191201669160) true = box26365_8_gram88_right := by decide +kernel

private def box26365_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram88_left.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a165529365a1a951a251329063409140a18652939072a821329070929072a2517096a186529376929642a8213290))).map Grid.toRows)
private def box26365_8_gram89_run0 : Option (Grid 12) := box26365_8_gram89_run0Rows.map Grid.ofRows
private theorem box26365_8_gram89_run0_eq : (box26365_8_gram88_left.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a165529365a1a951a251329063409140a18652939072a821329070929072a2517096a186529376929642a8213290)) = box26365_8_gram89_run0 := by decide +kernel

private def box26365_8_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram89_run0.bind (run row26365Orientation.signs 20 0xa186a16565a1a251a821a186a16565a1a821a186a16565a1a251a821a186a16565a1a251a821a186))).map Grid.toRows)
private def box26365_8_gram89_run32 : Option (Grid 12) := box26365_8_gram89_run32Rows.map Grid.ofRows
private theorem box26365_8_gram89_run32_eq : (box26365_8_gram89_run0.bind (run row26365Orientation.signs 20 0xa186a16565a1a251a821a186a16565a1a821a186a16565a1a251a821a186a16565a1a251a821a186)) = box26365_8_gram89_run32 := by decide +kernel

private theorem box26365_8_gram89_run : box26365_8_gram88_left.bind (run row26365Orientation.signs 52 0xa186a16565a1a251a821a186a16565a1a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a165529365a1a951a251329063409140a18652939072a821329070929072a2517096a186529376929642a8213290) = box26365_8_gram89_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0xa186a16565a1a251a821a186a16565a1a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a165529365a1a951a251329063409140a18652939072a821329070929072a2517096a186529376929642a8213290 box26365_8_gram89_run0_eq (box26365_8_gram89_run32_eq)

private def box26365_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram89_run32 0 0 2 4 (-126075666209001) false).map Grid.toRows)
private def box26365_8_gram89_left : Option (Grid 12) := box26365_8_gram89_leftRows.map Grid.ofRows
private theorem box26365_8_gram89_left_eq : splitChild? row26365Orientation.signs box26365_8_gram89_run32 0 0 2 4 (-126075666209001) false = box26365_8_gram89_left := by decide +kernel

private def box26365_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram89_run32 0 0 2 4 (-126075666209001) true).map Grid.toRows)
private def box26365_8_gram89_right : Option (Grid 12) := box26365_8_gram89_rightRows.map Grid.ofRows
private theorem box26365_8_gram89_right_eq : splitChild? row26365Orientation.signs box26365_8_gram89_run32 0 0 2 4 (-126075666209001) true = box26365_8_gram89_right := by decide +kernel

private def box26365_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram89_left.bind (run row26365Orientation.signs 17 0x98319821932198409140841081a691a5a1958043a962964290428432a251a8212140))).map Grid.toRows)
private def box26365_8_gram90_run0 : Option (Grid 12) := box26365_8_gram90_run0Rows.map Grid.ofRows
private theorem box26365_8_gram90_run0_eq : (box26365_8_gram89_left.bind (run row26365Orientation.signs 17 0x98319821932198409140841081a691a5a1958043a962964290428432a251a8212140)) = box26365_8_gram90_run0 := by decide +kernel

private theorem box26365_8_gram90_run : box26365_8_gram89_left.bind (run row26365Orientation.signs 17 0x98319821932198409140841081a691a5a1958043a962964290428432a251a8212140) = box26365_8_gram90_run0 :=
  box26365_8_gram90_run0_eq

def box26365_8_gram90 : Tree 12 := .close 17 0x98319821932198409140841081a691a5a1958043a962964290428432a251a8212140
private theorem box26365_8_gram90_checked : box26365_8_gram90.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram89_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram90_run (by decide +kernel)

private def box26365_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram89_right.bind (run row26365Orientation.signs 26 0x86a1a861a821614081a6a186a195a953a9626042a251a8215321914061402140a386a186a165219460929642904265a1a251a821))).map Grid.toRows)
private def box26365_8_gram91_run0 : Option (Grid 12) := box26365_8_gram91_run0Rows.map Grid.ofRows
private theorem box26365_8_gram91_run0_eq : (box26365_8_gram89_right.bind (run row26365Orientation.signs 26 0x86a1a861a821614081a6a186a195a953a9626042a251a8215321914061402140a386a186a165219460929642904265a1a251a821)) = box26365_8_gram91_run0 := by decide +kernel

private theorem box26365_8_gram91_run : box26365_8_gram89_right.bind (run row26365Orientation.signs 26 0x86a1a861a821614081a6a186a195a953a9626042a251a8215321914061402140a386a186a165219460929642904265a1a251a821) = box26365_8_gram91_run0 :=
  box26365_8_gram91_run0_eq

def box26365_8_gram91 : Tree 12 := .close 26 0x86a1a861a821614081a6a186a195a953a9626042a251a8215321914061402140a386a186a165219460929642904265a1a251a821
private theorem box26365_8_gram91_checked : box26365_8_gram91.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram89_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram91_run (by decide +kernel)

def box26365_8_gram89 : Tree 12 := .split 52 0xa186a16565a1a251a821a186a16565a1a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a165529365a1a951a251329063409140a18652939072a821329070929072a2517096a186529376929642a8213290 2 4 (-126075666209001) box26365_8_gram90 box26365_8_gram91
private theorem box26365_8_gram89_checked : box26365_8_gram89.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram88_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram89_run box26365_8_gram89_left_eq box26365_8_gram89_right_eq box26365_8_gram90_checked box26365_8_gram91_checked

private def box26365_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram88_right.bind (run row26365Orientation.signs 31 0x843181a6a1958463a962a951a251a8216140a186a19552936092a962a951a251a82132909640634091406140a186219452936092964290429132a8213290))).map Grid.toRows)
private def box26365_8_gram92_run0 : Option (Grid 12) := box26365_8_gram92_run0Rows.map Grid.ofRows
private theorem box26365_8_gram92_run0_eq : (box26365_8_gram88_right.bind (run row26365Orientation.signs 31 0x843181a6a1958463a962a951a251a8216140a186a19552936092a962a951a251a82132909640634091406140a186219452936092964290429132a8213290)) = box26365_8_gram92_run0 := by decide +kernel

private theorem box26365_8_gram92_run : box26365_8_gram88_right.bind (run row26365Orientation.signs 31 0x843181a6a1958463a962a951a251a8216140a186a19552936092a962a951a251a82132909640634091406140a186219452936092964290429132a8213290) = box26365_8_gram92_run0 :=
  box26365_8_gram92_run0_eq

def box26365_8_gram92 : Tree 12 := .close 31 0x843181a6a1958463a962a951a251a8216140a186a19552936092a962a951a251a82132909640634091406140a186219452936092964290429132a8213290
private theorem box26365_8_gram92_checked : box26365_8_gram92.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram88_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram92_run (by decide +kernel)

def box26365_8_gram88 : Tree 12 := .split 20 0xa16565a1a261a186a821a16565a1a261a186a8219640a16563942194986460929642904265a1a261 2 9 (-94191201669160) box26365_8_gram89 box26365_8_gram92
private theorem box26365_8_gram88_checked : box26365_8_gram88.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram86_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram88_run box26365_8_gram88_left_eq box26365_8_gram88_right_eq box26365_8_gram89_checked box26365_8_gram92_checked

def box26365_8_gram86 : Tree 12 := .split 0 0x0 2 4 (-143245745537621) box26365_8_gram87 box26365_8_gram88
private theorem box26365_8_gram86_checked : box26365_8_gram86.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram85_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram86_run box26365_8_gram86_left_eq box26365_8_gram86_right_eq box26365_8_gram87_checked box26365_8_gram88_checked

private def box26365_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram85_right.bind (run row26365Orientation.signs 32 0xa186a1958143a962a821964061402196a1656593a2938463a9536092a3629042a951429096409340634091406140a386a18660929042a821429096406340a1656394329460929642904265a1a2614290))).map Grid.toRows)
private def box26365_8_gram93_run0 : Option (Grid 12) := box26365_8_gram93_run0Rows.map Grid.ofRows
private theorem box26365_8_gram93_run0_eq : (box26365_8_gram85_right.bind (run row26365Orientation.signs 32 0xa186a1958143a962a821964061402196a1656593a2938463a9536092a3629042a951429096409340634091406140a386a18660929042a821429096406340a1656394329460929642904265a1a2614290)) = box26365_8_gram93_run0 := by decide +kernel

private def box26365_8_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram93_run0.bind (run row26365Orientation.signs 8 0xa186a1958143a962a821964061402196))).map Grid.toRows)
private def box26365_8_gram93_run32 : Option (Grid 12) := box26365_8_gram93_run32Rows.map Grid.ofRows
private theorem box26365_8_gram93_run32_eq : (box26365_8_gram93_run0.bind (run row26365Orientation.signs 8 0xa186a1958143a962a821964061402196)) = box26365_8_gram93_run32 := by decide +kernel

private theorem box26365_8_gram93_run : box26365_8_gram85_right.bind (run row26365Orientation.signs 40 0xa186a1958143a962a821964061402196a1656593a2938463a9536092a3629042a951429096409340634091406140a386a18660929042a821429096406340a1656394329460929642904265a1a2614290) = box26365_8_gram93_run32 :=
  run_from_eq row26365Orientation.signs 32 8 0xa186a1958143a962a821964061402196a1656593a2938463a9536092a3629042a951429096409340634091406140a386a18660929042a821429096406340a1656394329460929642904265a1a2614290 box26365_8_gram93_run0_eq (box26365_8_gram93_run32_eq)

def box26365_8_gram93 : Tree 12 := .close 40 0xa186a1958143a962a821964061402196a1656593a2938463a9536092a3629042a951429096409340634091406140a386a18660929042a821429096406340a1656394329460929642904265a1a2614290
private theorem box26365_8_gram93_checked : box26365_8_gram93.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram85_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram93_run (by decide +kernel)

def box26365_8_gram85 : Tree 12 := .split 11 0xa186a821a16590419042843291324231924032402140 2 9 (-73710482988819) box26365_8_gram86 box26365_8_gram93
private theorem box26365_8_gram85_checked : box26365_8_gram85.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram85_run box26365_8_gram85_left_eq box26365_8_gram85_right_eq box26365_8_gram86_checked box26365_8_gram93_checked

private def box26365_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram84_right.bind (run row26365Orientation.signs 2 0x32808462))).map Grid.toRows)
private def box26365_8_gram94_run0 : Option (Grid 12) := box26365_8_gram94_run0Rows.map Grid.ofRows
private theorem box26365_8_gram94_run0_eq : (box26365_8_gram84_right.bind (run row26365Orientation.signs 2 0x32808462)) = box26365_8_gram94_run0 := by decide +kernel

private theorem box26365_8_gram94_run : box26365_8_gram84_right.bind (run row26365Orientation.signs 2 0x32808462) = box26365_8_gram94_run0 :=
  box26365_8_gram94_run0_eq

private def box26365_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram94_run0 0 0 2 9 (-68451477373796) false).map Grid.toRows)
private def box26365_8_gram94_left : Option (Grid 12) := box26365_8_gram94_leftRows.map Grid.ofRows
private theorem box26365_8_gram94_left_eq : splitChild? row26365Orientation.signs box26365_8_gram94_run0 0 0 2 9 (-68451477373796) false = box26365_8_gram94_left := by decide +kernel

private def box26365_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram94_run0 0 0 2 9 (-68451477373796) true).map Grid.toRows)
private def box26365_8_gram94_right : Option (Grid 12) := box26365_8_gram94_rightRows.map Grid.ofRows
private theorem box26365_8_gram94_right_eq : splitChild? row26365Orientation.signs box26365_8_gram94_run0 0 0 2 9 (-68451477373796) true = box26365_8_gram94_right := by decide +kernel

private theorem box26365_8_gram95_run : box26365_8_gram94_left.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram94_left :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram94_left

private def box26365_8_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram94_left 0 0 2 4 (-67729913239151) false).map Grid.toRows)
private def box26365_8_gram95_left : Option (Grid 12) := box26365_8_gram95_leftRows.map Grid.ofRows
private theorem box26365_8_gram95_left_eq : splitChild? row26365Orientation.signs box26365_8_gram94_left 0 0 2 4 (-67729913239151) false = box26365_8_gram95_left := by decide +kernel

private def box26365_8_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram94_left 0 0 2 4 (-67729913239151) true).map Grid.toRows)
private def box26365_8_gram95_right : Option (Grid 12) := box26365_8_gram95_rightRows.map Grid.ofRows
private theorem box26365_8_gram95_right_eq : splitChild? row26365Orientation.signs box26365_8_gram94_left 0 0 2 4 (-67729913239151) true = box26365_8_gram95_right := by decide +kernel

private def box26365_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram95_left.bind (run row26365Orientation.signs 2 0x96409042))).map Grid.toRows)
private def box26365_8_gram96_run0 : Option (Grid 12) := box26365_8_gram96_run0Rows.map Grid.ofRows
private theorem box26365_8_gram96_run0_eq : (box26365_8_gram95_left.bind (run row26365Orientation.signs 2 0x96409042)) = box26365_8_gram96_run0 := by decide +kernel

private theorem box26365_8_gram96_run : box26365_8_gram95_left.bind (run row26365Orientation.signs 2 0x96409042) = box26365_8_gram96_run0 :=
  box26365_8_gram96_run0_eq

private def box26365_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram96_run0 0 0 2 9 (-91561698861648) false).map Grid.toRows)
private def box26365_8_gram96_left : Option (Grid 12) := box26365_8_gram96_leftRows.map Grid.ofRows
private theorem box26365_8_gram96_left_eq : splitChild? row26365Orientation.signs box26365_8_gram96_run0 0 0 2 9 (-91561698861648) false = box26365_8_gram96_left := by decide +kernel

private def box26365_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram96_run0 0 0 2 9 (-91561698861648) true).map Grid.toRows)
private def box26365_8_gram96_right : Option (Grid 12) := box26365_8_gram96_rightRows.map Grid.ofRows
private theorem box26365_8_gram96_right_eq : splitChild? row26365Orientation.signs box26365_8_gram96_run0 0 0 2 9 (-91561698861648) true = box26365_8_gram96_right := by decide +kernel

private def box26365_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram96_left.bind (run row26365Orientation.signs 32 0xa794a953a742a342a251a321532193402140213074203210a386a186a1652194529370929072a84284323290216063409140913070966092907263107096706476927492609296429042))).map Grid.toRows)
private def box26365_8_gram97_run0 : Option (Grid 12) := box26365_8_gram97_run0Rows.map Grid.ofRows
private theorem box26365_8_gram97_run0_eq : (box26365_8_gram96_left.bind (run row26365Orientation.signs 32 0xa794a953a742a342a251a321532193402140213074203210a386a186a1652194529370929072a84284323290216063409140913070966092907263107096706476927492609296429042)) = box26365_8_gram97_run0 := by decide +kernel

private def box26365_8_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram97_run0.bind (run row26365Orientation.signs 5 0xa794a953a742a342a251))).map Grid.toRows)
private def box26365_8_gram97_run32 : Option (Grid 12) := box26365_8_gram97_run32Rows.map Grid.ofRows
private theorem box26365_8_gram97_run32_eq : (box26365_8_gram97_run0.bind (run row26365Orientation.signs 5 0xa794a953a742a342a251)) = box26365_8_gram97_run32 := by decide +kernel

private theorem box26365_8_gram97_run : box26365_8_gram96_left.bind (run row26365Orientation.signs 37 0xa794a953a742a342a251a321532193402140213074203210a386a186a1652194529370929072a84284323290216063409140913070966092907263107096706476927492609296429042) = box26365_8_gram97_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xa794a953a742a342a251a321532193402140213074203210a386a186a1652194529370929072a84284323290216063409140913070966092907263107096706476927492609296429042 box26365_8_gram97_run0_eq (box26365_8_gram97_run32_eq)

def box26365_8_gram97 : Tree 12 := .close 37 0xa794a953a742a342a251a321532193402140213074203210a386a186a1652194529370929072a84284323290216063409140913070966092907263107096706476927492609296429042
private theorem box26365_8_gram97_checked : box26365_8_gram97.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram96_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram97_run (by decide +kernel)

private def box26365_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram96_right.bind (run row26365Orientation.signs 30 0xa072a25121303210a186a1655293a8428432813253213240614021402130321021945293609290729132329021609640709676926092906296429042))).map Grid.toRows)
private def box26365_8_gram98_run0 : Option (Grid 12) := box26365_8_gram98_run0Rows.map Grid.ofRows
private theorem box26365_8_gram98_run0_eq : (box26365_8_gram96_right.bind (run row26365Orientation.signs 30 0xa072a25121303210a186a1655293a8428432813253213240614021402130321021945293609290729132329021609640709676926092906296429042)) = box26365_8_gram98_run0 := by decide +kernel

private theorem box26365_8_gram98_run : box26365_8_gram96_right.bind (run row26365Orientation.signs 30 0xa072a25121303210a186a1655293a8428432813253213240614021402130321021945293609290729132329021609640709676926092906296429042) = box26365_8_gram98_run0 :=
  box26365_8_gram98_run0_eq

def box26365_8_gram98 : Tree 12 := .close 30 0xa072a25121303210a186a1655293a8428432813253213240614021402130321021945293609290729132329021609640709676926092906296429042
private theorem box26365_8_gram98_checked : box26365_8_gram98.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram98_run (by decide +kernel)

def box26365_8_gram96 : Tree 12 := .split 2 0x96409042 2 9 (-91561698861648) box26365_8_gram97 box26365_8_gram98
private theorem box26365_8_gram96_checked : box26365_8_gram96.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram95_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram96_run box26365_8_gram96_left_eq box26365_8_gram96_right_eq box26365_8_gram97_checked box26365_8_gram98_checked

private def box26365_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram95_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_8_gram99_run0 : Option (Grid 12) := box26365_8_gram99_run0Rows.map Grid.ofRows
private theorem box26365_8_gram99_run0_eq : (box26365_8_gram95_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_8_gram99_run0 := by decide +kernel

private theorem box26365_8_gram99_run : box26365_8_gram95_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_8_gram99_run0 :=
  box26365_8_gram99_run0_eq

def box26365_8_gram99 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_8_gram99_checked : box26365_8_gram99.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram95_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram99_run (by decide +kernel)

def box26365_8_gram95 : Tree 12 := .split 0 0x0 2 4 (-67729913239151) box26365_8_gram96 box26365_8_gram99
private theorem box26365_8_gram95_checked : box26365_8_gram95.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram94_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram95_run box26365_8_gram95_left_eq box26365_8_gram95_right_eq box26365_8_gram96_checked box26365_8_gram99_checked

private def box26365_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram94_right.bind (run row26365Orientation.signs 32 0xa793a953a792a39273929342a951a251923142319321532121303210a386a18691a5a1955293a97291328132a951a25163403240214021304210a186a165219452936392609296829062a8429832843265a196403240213042103210a186a1652194a842843291329041423132402130421032102194a2649132423132402130321021946092968298329132329098729062))).map Grid.toRows)
private def box26365_8_gram100_run0 : Option (Grid 12) := box26365_8_gram100_run0Rows.map Grid.ofRows
private theorem box26365_8_gram100_run0_eq : (box26365_8_gram94_right.bind (run row26365Orientation.signs 32 0xa793a953a792a39273929342a951a251923142319321532121303210a386a18691a5a1955293a97291328132a951a25163403240214021304210a186a165219452936392609296829062a8429832843265a196403240213042103210a186a1652194a842843291329041423132402130421032102194a2649132423132402130321021946092968298329132329098729062)) = box26365_8_gram100_run0 := by decide +kernel

private def box26365_8_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram100_run0.bind (run row26365Orientation.signs 32 0xa793a953a792a39273929342a951a251923142319321532121303210a386a18691a5a1955293a97291328132a951a25163403240214021304210a186a165219452936392609296829062a8429832843265a1))).map Grid.toRows)
private def box26365_8_gram100_run32 : Option (Grid 12) := box26365_8_gram100_run32Rows.map Grid.ofRows
private theorem box26365_8_gram100_run32_eq : (box26365_8_gram100_run0.bind (run row26365Orientation.signs 32 0xa793a953a792a39273929342a951a251923142319321532121303210a386a18691a5a1955293a97291328132a951a25163403240214021304210a186a165219452936392609296829062a8429832843265a1)) = box26365_8_gram100_run32 := by decide +kernel

private def box26365_8_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram100_run32.bind (run row26365Orientation.signs 9 0xa793a953a792a39273929342a951a2519231))).map Grid.toRows)
private def box26365_8_gram100_run64 : Option (Grid 12) := box26365_8_gram100_run64Rows.map Grid.ofRows
private theorem box26365_8_gram100_run64_eq : (box26365_8_gram100_run32.bind (run row26365Orientation.signs 9 0xa793a953a792a39273929342a951a2519231)) = box26365_8_gram100_run64 := by decide +kernel

private theorem box26365_8_gram100_run : box26365_8_gram94_right.bind (run row26365Orientation.signs 73 0xa793a953a792a39273929342a951a251923142319321532121303210a386a18691a5a1955293a97291328132a951a25163403240214021304210a186a165219452936392609296829062a8429832843265a196403240213042103210a186a1652194a842843291329041423132402130421032102194a2649132423132402130321021946092968298329132329098729062) = box26365_8_gram100_run64 :=
  run_from_eq row26365Orientation.signs 32 41 0xa793a953a792a39273929342a951a251923142319321532121303210a386a18691a5a1955293a97291328132a951a25163403240214021304210a186a165219452936392609296829062a8429832843265a196403240213042103210a186a1652194a842843291329041423132402130421032102194a2649132423132402130321021946092968298329132329098729062 box26365_8_gram100_run0_eq (run_from_eq row26365Orientation.signs 32 9 0xa793a953a792a39273929342a951a251923142319321532121303210a386a18691a5a1955293a97291328132a951a25163403240214021304210a186a165219452936392609296829062a8429832843265a1 box26365_8_gram100_run32_eq (box26365_8_gram100_run64_eq))

def box26365_8_gram100 : Tree 12 := .close 73 0xa793a953a792a39273929342a951a251923142319321532121303210a386a18691a5a1955293a97291328132a951a25163403240214021304210a186a165219452936392609296829062a8429832843265a196403240213042103210a186a1652194a842843291329041423132402130421032102194a2649132423132402130321021946092968298329132329098729062
private theorem box26365_8_gram100_checked : box26365_8_gram100.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram94_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram100_run (by decide +kernel)

def box26365_8_gram94 : Tree 12 := .split 2 0x32808462 2 9 (-68451477373796) box26365_8_gram95 box26365_8_gram100
private theorem box26365_8_gram94_checked : box26365_8_gram94.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram84_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram94_run box26365_8_gram94_left_eq box26365_8_gram94_right_eq box26365_8_gram95_checked box26365_8_gram100_checked

def box26365_8_gram84 : Tree 12 := .split 0 0x0 2 4 (-108905586880380) box26365_8_gram85 box26365_8_gram94
theorem box26365_8_gram84_checked : box26365_8_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram84_run box26365_8_gram84_left_eq box26365_8_gram84_right_eq box26365_8_gram85_checked box26365_8_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
