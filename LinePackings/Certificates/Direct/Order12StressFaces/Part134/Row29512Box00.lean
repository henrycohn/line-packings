module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29512_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box29512_0_start : Option (Grid 12) := box29512_0_startRows.map Grid.ofRows
private theorem box29512_0_start_eq : (some (angleStart row29512Pattern row29512Cuts (203787883138514, 204157319045446))) = box29512_0_start := by decide +kernel

private def box29512_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_start.bind (run row29512Orientation.signs 12 0xa740632054a350a3a1539743a04342703270734071407310))).map Grid.toRows)
private def box29512_0_gram0_run0 : Option (Grid 12) := box29512_0_gram0_run0Rows.map Grid.ofRows
private theorem box29512_0_gram0_run0_eq : (box29512_0_start.bind (run row29512Orientation.signs 12 0xa740632054a350a3a1539743a04342703270734071407310)) = box29512_0_gram0_run0 := by decide +kernel

private theorem box29512_0_gram0_run : box29512_0_start.bind (run row29512Orientation.signs 12 0xa740632054a350a3a1539743a04342703270734071407310) = box29512_0_gram0_run0 :=
  box29512_0_gram0_run0_eq

private def box29512_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram0_run0 0 0 4 8 (-108883598559678) false).map Grid.toRows)
private def box29512_0_gram0_left : Option (Grid 12) := box29512_0_gram0_leftRows.map Grid.ofRows
private theorem box29512_0_gram0_left_eq : splitChild? row29512Orientation.signs box29512_0_gram0_run0 0 0 4 8 (-108883598559678) false = box29512_0_gram0_left := by decide +kernel

private def box29512_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram0_run0 0 0 4 8 (-108883598559678) true).map Grid.toRows)
private def box29512_0_gram0_right : Option (Grid 12) := box29512_0_gram0_rightRows.map Grid.ofRows
private theorem box29512_0_gram0_right_eq : splitChild? row29512Orientation.signs box29512_0_gram0_run0 0 0 4 8 (-108883598559678) true = box29512_0_gram0_right := by decide +kernel

private theorem box29512_0_gram1_run : box29512_0_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram0_left

private def box29512_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram0_left 0 0 0 8 (111320701832466) false).map Grid.toRows)
private def box29512_0_gram1_left : Option (Grid 12) := box29512_0_gram1_leftRows.map Grid.ofRows
private theorem box29512_0_gram1_left_eq : splitChild? row29512Orientation.signs box29512_0_gram0_left 0 0 0 8 (111320701832466) false = box29512_0_gram1_left := by decide +kernel

private def box29512_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram0_left 0 0 0 8 (111320701832466) true).map Grid.toRows)
private def box29512_0_gram1_right : Option (Grid 12) := box29512_0_gram1_rightRows.map Grid.ofRows
private theorem box29512_0_gram1_right_eq : splitChild? row29512Orientation.signs box29512_0_gram0_left 0 0 0 8 (111320701832466) true = box29512_0_gram1_right := by decide +kernel

private def box29512_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram1_left.bind (run row29512Orientation.signs 3 0x608283408720))).map Grid.toRows)
private def box29512_0_gram2_run0 : Option (Grid 12) := box29512_0_gram2_run0Rows.map Grid.ofRows
private theorem box29512_0_gram2_run0_eq : (box29512_0_gram1_left.bind (run row29512Orientation.signs 3 0x608283408720)) = box29512_0_gram2_run0 := by decide +kernel

private theorem box29512_0_gram2_run : box29512_0_gram1_left.bind (run row29512Orientation.signs 3 0x608283408720) = box29512_0_gram2_run0 :=
  box29512_0_gram2_run0_eq

private def box29512_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram2_run0 0 0 4 8 (-156520458802562) false).map Grid.toRows)
private def box29512_0_gram2_left : Option (Grid 12) := box29512_0_gram2_leftRows.map Grid.ofRows
private theorem box29512_0_gram2_left_eq : splitChild? row29512Orientation.signs box29512_0_gram2_run0 0 0 4 8 (-156520458802562) false = box29512_0_gram2_left := by decide +kernel

private def box29512_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram2_run0 0 0 4 8 (-156520458802562) true).map Grid.toRows)
private def box29512_0_gram2_right : Option (Grid 12) := box29512_0_gram2_rightRows.map Grid.ofRows
private theorem box29512_0_gram2_right_eq : splitChild? row29512Orientation.signs box29512_0_gram2_run0 0 0 4 8 (-156520458802562) true = box29512_0_gram2_right := by decide +kernel

private def box29512_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram2_left.bind (run row29512Orientation.signs 20 0x604164706170761064106185608581a485a360a361835083834064308130a685638585a380438340))).map Grid.toRows)
private def box29512_0_gram3_run0 : Option (Grid 12) := box29512_0_gram3_run0Rows.map Grid.ofRows
private theorem box29512_0_gram3_run0_eq : (box29512_0_gram2_left.bind (run row29512Orientation.signs 20 0x604164706170761064106185608581a485a360a361835083834064308130a685638585a380438340)) = box29512_0_gram3_run0 := by decide +kernel

private theorem box29512_0_gram3_run : box29512_0_gram2_left.bind (run row29512Orientation.signs 20 0x604164706170761064106185608581a485a360a361835083834064308130a685638585a380438340) = box29512_0_gram3_run0 :=
  box29512_0_gram3_run0_eq

def box29512_0_gram3 : Tree 12 := .close 20 0x604164706170761064106185608581a485a360a361835083834064308130a685638585a380438340
private theorem box29512_0_gram3_checked : box29512_0_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram3_run (by decide +kernel)

private def box29512_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram2_right.bind (run row29512Orientation.signs 8 0x81a4a184a1408140813081a4a0848074))).map Grid.toRows)
private def box29512_0_gram4_run0 : Option (Grid 12) := box29512_0_gram4_run0Rows.map Grid.ofRows
private theorem box29512_0_gram4_run0_eq : (box29512_0_gram2_right.bind (run row29512Orientation.signs 8 0x81a4a184a1408140813081a4a0848074)) = box29512_0_gram4_run0 := by decide +kernel

private theorem box29512_0_gram4_run : box29512_0_gram2_right.bind (run row29512Orientation.signs 8 0x81a4a184a1408140813081a4a0848074) = box29512_0_gram4_run0 :=
  box29512_0_gram4_run0_eq

def box29512_0_gram4 : Tree 12 := .close 8 0x81a4a184a1408140813081a4a0848074
private theorem box29512_0_gram4_checked : box29512_0_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram4_run (by decide +kernel)

def box29512_0_gram2 : Tree 12 := .split 3 0x608283408720 4 8 (-156520458802562) box29512_0_gram3 box29512_0_gram4
private theorem box29512_0_gram2_checked : box29512_0_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram2_run box29512_0_gram2_left_eq box29512_0_gram2_right_eq box29512_0_gram3_checked box29512_0_gram4_checked

private theorem box29512_0_gram5_run : box29512_0_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram1_right

private def box29512_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram1_right 0 0 4 8 (-156520458802562) false).map Grid.toRows)
private def box29512_0_gram5_left : Option (Grid 12) := box29512_0_gram5_leftRows.map Grid.ofRows
private theorem box29512_0_gram5_left_eq : splitChild? row29512Orientation.signs box29512_0_gram1_right 0 0 4 8 (-156520458802562) false = box29512_0_gram5_left := by decide +kernel

private def box29512_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram1_right 0 0 4 8 (-156520458802562) true).map Grid.toRows)
private def box29512_0_gram5_right : Option (Grid 12) := box29512_0_gram5_rightRows.map Grid.ofRows
private theorem box29512_0_gram5_right_eq : splitChild? row29512Orientation.signs box29512_0_gram1_right 0 0 4 8 (-156520458802562) true = box29512_0_gram5_right := by decide +kernel

private def box29512_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram5_left.bind (run row29512Orientation.signs 32 0x63b996b7b38563858374b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4))).map Grid.toRows)
private def box29512_0_gram6_run0 : Option (Grid 12) := box29512_0_gram6_run0Rows.map Grid.ofRows
private theorem box29512_0_gram6_run0_eq : (box29512_0_gram5_left.bind (run row29512Orientation.signs 32 0x63b996b7b38563858374b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4)) = box29512_0_gram6_run0 := by decide +kernel

private def box29512_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram6_run0.bind (run row29512Orientation.signs 9 0x63b996b7b38563858374b872867287919781))).map Grid.toRows)
private def box29512_0_gram6_run32 : Option (Grid 12) := box29512_0_gram6_run32Rows.map Grid.ofRows
private theorem box29512_0_gram6_run32_eq : (box29512_0_gram6_run0.bind (run row29512Orientation.signs 9 0x63b996b7b38563858374b872867287919781)) = box29512_0_gram6_run32 := by decide +kernel

private theorem box29512_0_gram6_run : box29512_0_gram5_left.bind (run row29512Orientation.signs 41 0x63b996b7b38563858374b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4) = box29512_0_gram6_run32 :=
  run_from_eq row29512Orientation.signs 32 9 0x63b996b7b38563858374b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4 box29512_0_gram6_run0_eq (box29512_0_gram6_run32_eq)

def box29512_0_gram6 : Tree 12 := .close 41 0x63b996b7b38563858374b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4
private theorem box29512_0_gram6_checked : box29512_0_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram6_run (by decide +kernel)

private theorem box29512_0_gram7_run : box29512_0_gram5_right.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram5_right :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram5_right

private def box29512_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram5_right 0 0 0 8 (157739010438956) false).map Grid.toRows)
private def box29512_0_gram7_left : Option (Grid 12) := box29512_0_gram7_leftRows.map Grid.ofRows
private theorem box29512_0_gram7_left_eq : splitChild? row29512Orientation.signs box29512_0_gram5_right 0 0 0 8 (157739010438956) false = box29512_0_gram7_left := by decide +kernel

private def box29512_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram5_right 0 0 0 8 (157739010438956) true).map Grid.toRows)
private def box29512_0_gram7_right : Option (Grid 12) := box29512_0_gram7_rightRows.map Grid.ofRows
private theorem box29512_0_gram7_right_eq : splitChild? row29512Orientation.signs box29512_0_gram5_right 0 0 0 8 (157739010438956) true = box29512_0_gram7_right := by decide +kernel

private theorem box29512_0_gram8_run : box29512_0_gram7_left.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram7_left :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram7_left

private def box29512_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram7_left 0 0 4 8 (-132702028681120) false).map Grid.toRows)
private def box29512_0_gram8_left : Option (Grid 12) := box29512_0_gram8_leftRows.map Grid.ofRows
private theorem box29512_0_gram8_left_eq : splitChild? row29512Orientation.signs box29512_0_gram7_left 0 0 4 8 (-132702028681120) false = box29512_0_gram8_left := by decide +kernel

private def box29512_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram7_left 0 0 4 8 (-132702028681120) true).map Grid.toRows)
private def box29512_0_gram8_right : Option (Grid 12) := box29512_0_gram8_rightRows.map Grid.ofRows
private theorem box29512_0_gram8_right_eq : splitChild? row29512Orientation.signs box29512_0_gram7_left 0 0 4 8 (-132702028681120) true = box29512_0_gram8_right := by decide +kernel

private def box29512_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram8_left.bind (run row29512Orientation.signs 17 0x80a4a0848074a0545043708254818761618581a4a17485a38140813085a4a7848340))).map Grid.toRows)
private def box29512_0_gram9_run0 : Option (Grid 12) := box29512_0_gram9_run0Rows.map Grid.ofRows
private theorem box29512_0_gram9_run0_eq : (box29512_0_gram8_left.bind (run row29512Orientation.signs 17 0x80a4a0848074a0545043708254818761618581a4a17485a38140813085a4a7848340)) = box29512_0_gram9_run0 := by decide +kernel

private theorem box29512_0_gram9_run : box29512_0_gram8_left.bind (run row29512Orientation.signs 17 0x80a4a0848074a0545043708254818761618581a4a17485a38140813085a4a7848340) = box29512_0_gram9_run0 :=
  box29512_0_gram9_run0_eq

def box29512_0_gram9 : Tree 12 := .close 17 0x80a4a0848074a0545043708254818761618581a4a17485a38140813085a4a7848340
private theorem box29512_0_gram9_checked : box29512_0_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram9_run (by decide +kernel)

private def box29512_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram8_right.bind (run row29512Orientation.signs 3 0xa082a2844280))).map Grid.toRows)
private def box29512_0_gram10_run0 : Option (Grid 12) := box29512_0_gram10_run0Rows.map Grid.ofRows
private theorem box29512_0_gram10_run0_eq : (box29512_0_gram8_right.bind (run row29512Orientation.signs 3 0xa082a2844280)) = box29512_0_gram10_run0 := by decide +kernel

private theorem box29512_0_gram10_run : box29512_0_gram8_right.bind (run row29512Orientation.signs 3 0xa082a2844280) = box29512_0_gram10_run0 :=
  box29512_0_gram10_run0_eq

private def box29512_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram10_run0 0 0 0 8 (134529856135711) false).map Grid.toRows)
private def box29512_0_gram10_left : Option (Grid 12) := box29512_0_gram10_leftRows.map Grid.ofRows
private theorem box29512_0_gram10_left_eq : splitChild? row29512Orientation.signs box29512_0_gram10_run0 0 0 0 8 (134529856135711) false = box29512_0_gram10_left := by decide +kernel

private def box29512_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram10_run0 0 0 0 8 (134529856135711) true).map Grid.toRows)
private def box29512_0_gram10_right : Option (Grid 12) := box29512_0_gram10_rightRows.map Grid.ofRows
private theorem box29512_0_gram10_right_eq : splitChild? row29512Orientation.signs box29512_0_gram10_run0 0 0 0 8 (134529856135711) true = box29512_0_gram10_right := by decide +kernel

private def box29512_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram10_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340))).map Grid.toRows)
private def box29512_0_gram11_run0 : Option (Grid 12) := box29512_0_gram11_run0Rows.map Grid.ofRows
private theorem box29512_0_gram11_run0_eq : (box29512_0_gram10_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340)) = box29512_0_gram11_run0 := by decide +kernel

private theorem box29512_0_gram11_run : box29512_0_gram10_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340) = box29512_0_gram11_run0 :=
  box29512_0_gram11_run0_eq

def box29512_0_gram11 : Tree 12 := .close 7 0xa274a283a7804280328087408340
private theorem box29512_0_gram11_checked : box29512_0_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram11_run (by decide +kernel)

private def box29512_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram10_right.bind (run row29512Orientation.signs 10 0xa084a074a082a7808740a2838742428032808340))).map Grid.toRows)
private def box29512_0_gram12_run0 : Option (Grid 12) := box29512_0_gram12_run0Rows.map Grid.ofRows
private theorem box29512_0_gram12_run0_eq : (box29512_0_gram10_right.bind (run row29512Orientation.signs 10 0xa084a074a082a7808740a2838742428032808340)) = box29512_0_gram12_run0 := by decide +kernel

private theorem box29512_0_gram12_run : box29512_0_gram10_right.bind (run row29512Orientation.signs 10 0xa084a074a082a7808740a2838742428032808340) = box29512_0_gram12_run0 :=
  box29512_0_gram12_run0_eq

def box29512_0_gram12 : Tree 12 := .close 10 0xa084a074a082a7808740a2838742428032808340
private theorem box29512_0_gram12_checked : box29512_0_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram12_run (by decide +kernel)

def box29512_0_gram10 : Tree 12 := .split 3 0xa082a2844280 0 8 (134529856135711) box29512_0_gram11 box29512_0_gram12
private theorem box29512_0_gram10_checked : box29512_0_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram10_run box29512_0_gram10_left_eq box29512_0_gram10_right_eq box29512_0_gram11_checked box29512_0_gram12_checked

def box29512_0_gram8 : Tree 12 := .split 0 0x0 4 8 (-132702028681120) box29512_0_gram9 box29512_0_gram10
private theorem box29512_0_gram8_checked : box29512_0_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram8_run box29512_0_gram8_left_eq box29512_0_gram8_right_eq box29512_0_gram9_checked box29512_0_gram10_checked

private def box29512_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram7_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_0_gram13_run0 : Option (Grid 12) := box29512_0_gram13_run0Rows.map Grid.ofRows
private theorem box29512_0_gram13_run0_eq : (box29512_0_gram7_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_0_gram13_run0 := by decide +kernel

private theorem box29512_0_gram13_run : box29512_0_gram7_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_0_gram13_run0 :=
  box29512_0_gram13_run0_eq

private def box29512_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram13_run0 0 0 4 8 (-132702028681120) false).map Grid.toRows)
private def box29512_0_gram13_left : Option (Grid 12) := box29512_0_gram13_leftRows.map Grid.ofRows
private theorem box29512_0_gram13_left_eq : splitChild? row29512Orientation.signs box29512_0_gram13_run0 0 0 4 8 (-132702028681120) false = box29512_0_gram13_left := by decide +kernel

private def box29512_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram13_run0 0 0 4 8 (-132702028681120) true).map Grid.toRows)
private def box29512_0_gram13_right : Option (Grid 12) := box29512_0_gram13_rightRows.map Grid.ofRows
private theorem box29512_0_gram13_right_eq : splitChild? row29512Orientation.signs box29512_0_gram13_run0 0 0 4 8 (-132702028681120) true = box29512_0_gram13_right := by decide +kernel

private def box29512_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram13_left.bind (run row29512Orientation.signs 4 0x85a4a28483748740))).map Grid.toRows)
private def box29512_0_gram14_run0 : Option (Grid 12) := box29512_0_gram14_run0Rows.map Grid.ofRows
private theorem box29512_0_gram14_run0_eq : (box29512_0_gram13_left.bind (run row29512Orientation.signs 4 0x85a4a28483748740)) = box29512_0_gram14_run0 := by decide +kernel

private theorem box29512_0_gram14_run : box29512_0_gram13_left.bind (run row29512Orientation.signs 4 0x85a4a28483748740) = box29512_0_gram14_run0 :=
  box29512_0_gram14_run0_eq

private def box29512_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram14_run0 0 0 0 8 (180948164742201) false).map Grid.toRows)
private def box29512_0_gram14_left : Option (Grid 12) := box29512_0_gram14_leftRows.map Grid.ofRows
private theorem box29512_0_gram14_left_eq : splitChild? row29512Orientation.signs box29512_0_gram14_run0 0 0 0 8 (180948164742201) false = box29512_0_gram14_left := by decide +kernel

private def box29512_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram14_run0 0 0 0 8 (180948164742201) true).map Grid.toRows)
private def box29512_0_gram14_right : Option (Grid 12) := box29512_0_gram14_rightRows.map Grid.ofRows
private theorem box29512_0_gram14_right_eq : splitChild? row29512Orientation.signs box29512_0_gram14_run0 0 0 0 8 (180948164742201) true = box29512_0_gram14_right := by decide +kernel

private def box29512_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram14_left.bind (run row29512Orientation.signs 32 0x6170714076b996b7618585a3604370826082867264728791978176819671876142709740714081306385618581a483747082a132879197819681768187616351974081302130618585a3a2839083948142803280834081408130))).map Grid.toRows)
private def box29512_0_gram15_run0 : Option (Grid 12) := box29512_0_gram15_run0Rows.map Grid.ofRows
private theorem box29512_0_gram15_run0_eq : (box29512_0_gram14_left.bind (run row29512Orientation.signs 32 0x6170714076b996b7618585a3604370826082867264728791978176819671876142709740714081306385618581a483747082a132879197819681768187616351974081302130618585a3a2839083948142803280834081408130)) = box29512_0_gram15_run0 := by decide +kernel

private def box29512_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram15_run0.bind (run row29512Orientation.signs 13 0x6170714076b996b7618585a36043708260828672647287919781))).map Grid.toRows)
private def box29512_0_gram15_run32 : Option (Grid 12) := box29512_0_gram15_run32Rows.map Grid.ofRows
private theorem box29512_0_gram15_run32_eq : (box29512_0_gram15_run0.bind (run row29512Orientation.signs 13 0x6170714076b996b7618585a36043708260828672647287919781)) = box29512_0_gram15_run32 := by decide +kernel

private theorem box29512_0_gram15_run : box29512_0_gram14_left.bind (run row29512Orientation.signs 45 0x6170714076b996b7618585a3604370826082867264728791978176819671876142709740714081306385618581a483747082a132879197819681768187616351974081302130618585a3a2839083948142803280834081408130) = box29512_0_gram15_run32 :=
  run_from_eq row29512Orientation.signs 32 13 0x6170714076b996b7618585a3604370826082867264728791978176819671876142709740714081306385618581a483747082a132879197819681768187616351974081302130618585a3a2839083948142803280834081408130 box29512_0_gram15_run0_eq (box29512_0_gram15_run32_eq)

def box29512_0_gram15 : Tree 12 := .close 45 0x6170714076b996b7618585a3604370826082867264728791978176819671876142709740714081306385618581a483747082a132879197819681768187616351974081302130618585a3a2839083948142803280834081408130
private theorem box29512_0_gram15_checked : box29512_0_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram15_run (by decide +kernel)

private def box29512_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram14_right.bind (run row29512Orientation.signs 32 0x76217140213032106185216585a352a3a283708286726172716281328761526181302130321061852165837485a352a3a283617276818761328061858374218387918761974094308130213061859084837485a39481328087408340814081308320))).map Grid.toRows)
private def box29512_0_gram16_run0 : Option (Grid 12) := box29512_0_gram16_run0Rows.map Grid.ofRows
private theorem box29512_0_gram16_run0_eq : (box29512_0_gram14_right.bind (run row29512Orientation.signs 32 0x76217140213032106185216585a352a3a283708286726172716281328761526181302130321061852165837485a352a3a283617276818761328061858374218387918761974094308130213061859084837485a39481328087408340814081308320)) = box29512_0_gram16_run0 := by decide +kernel

private def box29512_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram16_run0.bind (run row29512Orientation.signs 17 0x76217140213032106185216585a352a3a28370828672617271628132876152618130))).map Grid.toRows)
private def box29512_0_gram16_run32 : Option (Grid 12) := box29512_0_gram16_run32Rows.map Grid.ofRows
private theorem box29512_0_gram16_run32_eq : (box29512_0_gram16_run0.bind (run row29512Orientation.signs 17 0x76217140213032106185216585a352a3a28370828672617271628132876152618130)) = box29512_0_gram16_run32 := by decide +kernel

private theorem box29512_0_gram16_run : box29512_0_gram14_right.bind (run row29512Orientation.signs 49 0x76217140213032106185216585a352a3a283708286726172716281328761526181302130321061852165837485a352a3a283617276818761328061858374218387918761974094308130213061859084837485a39481328087408340814081308320) = box29512_0_gram16_run32 :=
  run_from_eq row29512Orientation.signs 32 17 0x76217140213032106185216585a352a3a283708286726172716281328761526181302130321061852165837485a352a3a283617276818761328061858374218387918761974094308130213061859084837485a39481328087408340814081308320 box29512_0_gram16_run0_eq (box29512_0_gram16_run32_eq)

def box29512_0_gram16 : Tree 12 := .close 49 0x76217140213032106185216585a352a3a283708286726172716281328761526181302130321061852165837485a352a3a283617276818761328061858374218387918761974094308130213061859084837485a39481328087408340814081308320
private theorem box29512_0_gram16_checked : box29512_0_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram16_run (by decide +kernel)

def box29512_0_gram14 : Tree 12 := .split 4 0x85a4a28483748740 0 8 (180948164742201) box29512_0_gram15 box29512_0_gram16
private theorem box29512_0_gram14_checked : box29512_0_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram14_run box29512_0_gram14_left_eq box29512_0_gram14_right_eq box29512_0_gram15_checked box29512_0_gram16_checked

private def box29512_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram13_right.bind (run row29512Orientation.signs 2 0x85a48374))).map Grid.toRows)
private def box29512_0_gram17_run0 : Option (Grid 12) := box29512_0_gram17_run0Rows.map Grid.ofRows
private theorem box29512_0_gram17_run0_eq : (box29512_0_gram13_right.bind (run row29512Orientation.signs 2 0x85a48374)) = box29512_0_gram17_run0 := by decide +kernel

private theorem box29512_0_gram17_run : box29512_0_gram13_right.bind (run row29512Orientation.signs 2 0x85a48374) = box29512_0_gram17_run0 :=
  box29512_0_gram17_run0_eq

private def box29512_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram17_run0 0 0 0 8 (180948164742201) false).map Grid.toRows)
private def box29512_0_gram17_left : Option (Grid 12) := box29512_0_gram17_leftRows.map Grid.ofRows
private theorem box29512_0_gram17_left_eq : splitChild? row29512Orientation.signs box29512_0_gram17_run0 0 0 0 8 (180948164742201) false = box29512_0_gram17_left := by decide +kernel

private def box29512_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram17_run0 0 0 0 8 (180948164742201) true).map Grid.toRows)
private def box29512_0_gram17_right : Option (Grid 12) := box29512_0_gram17_rightRows.map Grid.ofRows
private theorem box29512_0_gram17_right_eq : splitChild? row29512Orientation.signs box29512_0_gram17_run0 0 0 0 8 (180948164742201) true = box29512_0_gram17_right := by decide +kernel

private def box29512_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram17_left.bind (run row29512Orientation.signs 21 0x817661a587a4a6727681a74061a5a685a084a04181a4a184a132a2832130a28442803280834081408130))).map Grid.toRows)
private def box29512_0_gram18_run0 : Option (Grid 12) := box29512_0_gram18_run0Rows.map Grid.ofRows
private theorem box29512_0_gram18_run0_eq : (box29512_0_gram17_left.bind (run row29512Orientation.signs 21 0x817661a587a4a6727681a74061a5a685a084a04181a4a184a132a2832130a28442803280834081408130)) = box29512_0_gram18_run0 := by decide +kernel

private theorem box29512_0_gram18_run : box29512_0_gram17_left.bind (run row29512Orientation.signs 21 0x817661a587a4a6727681a74061a5a685a084a04181a4a184a132a2832130a28442803280834081408130) = box29512_0_gram18_run0 :=
  box29512_0_gram18_run0_eq

def box29512_0_gram18 : Tree 12 := .close 21 0x817661a587a4a6727681a74061a5a685a084a04181a4a184a132a2832130a28442803280834081408130
private theorem box29512_0_gram18_checked : box29512_0_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram18_run (by decide +kernel)

private def box29512_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram17_right.bind (run row29512Orientation.signs 7 0x81306320a2844280328083408320))).map Grid.toRows)
private def box29512_0_gram19_run0 : Option (Grid 12) := box29512_0_gram19_run0Rows.map Grid.ofRows
private theorem box29512_0_gram19_run0_eq : (box29512_0_gram17_right.bind (run row29512Orientation.signs 7 0x81306320a2844280328083408320)) = box29512_0_gram19_run0 := by decide +kernel

private theorem box29512_0_gram19_run : box29512_0_gram17_right.bind (run row29512Orientation.signs 7 0x81306320a2844280328083408320) = box29512_0_gram19_run0 :=
  box29512_0_gram19_run0_eq

private def box29512_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram19_run0 0 0 4 8 (-120792813620399) false).map Grid.toRows)
private def box29512_0_gram19_left : Option (Grid 12) := box29512_0_gram19_leftRows.map Grid.ofRows
private theorem box29512_0_gram19_left_eq : splitChild? row29512Orientation.signs box29512_0_gram19_run0 0 0 4 8 (-120792813620399) false = box29512_0_gram19_left := by decide +kernel

private def box29512_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram19_run0 0 0 4 8 (-120792813620399) true).map Grid.toRows)
private def box29512_0_gram19_right : Option (Grid 12) := box29512_0_gram19_rightRows.map Grid.ofRows
private theorem box29512_0_gram19_right_eq : splitChild? row29512Orientation.signs box29512_0_gram19_run0 0 0 4 8 (-120792813620399) true = box29512_0_gram19_right := by decide +kernel

private def box29512_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram19_left.bind (run row29512Orientation.signs 9 0x6185a13281302130638585a3a28383408140))).map Grid.toRows)
private def box29512_0_gram20_run0 : Option (Grid 12) := box29512_0_gram20_run0Rows.map Grid.ofRows
private theorem box29512_0_gram20_run0_eq : (box29512_0_gram19_left.bind (run row29512Orientation.signs 9 0x6185a13281302130638585a3a28383408140)) = box29512_0_gram20_run0 := by decide +kernel

private theorem box29512_0_gram20_run : box29512_0_gram19_left.bind (run row29512Orientation.signs 9 0x6185a13281302130638585a3a28383408140) = box29512_0_gram20_run0 :=
  box29512_0_gram20_run0_eq

private def box29512_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram20_run0 0 0 0 8 (192552741893823) false).map Grid.toRows)
private def box29512_0_gram20_left : Option (Grid 12) := box29512_0_gram20_leftRows.map Grid.ofRows
private theorem box29512_0_gram20_left_eq : splitChild? row29512Orientation.signs box29512_0_gram20_run0 0 0 0 8 (192552741893823) false = box29512_0_gram20_left := by decide +kernel

private def box29512_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram20_run0 0 0 0 8 (192552741893823) true).map Grid.toRows)
private def box29512_0_gram20_right : Option (Grid 12) := box29512_0_gram20_rightRows.map Grid.ofRows
private theorem box29512_0_gram20_right_eq : splitChild? row29512Orientation.signs box29512_0_gram20_run0 0 0 0 8 (192552741893823) true = box29512_0_gram20_right := by decide +kernel

private def box29512_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram20_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464726432768142808140))).map Grid.toRows)
private def box29512_0_gram21_run0 : Option (Grid 12) := box29512_0_gram21_run0Rows.map Grid.ofRows
private theorem box29512_0_gram21_run0_eq : (box29512_0_gram20_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464726432768142808140)) = box29512_0_gram21_run0 := by decide +kernel

private theorem box29512_0_gram21_run : box29512_0_gram20_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464726432768142808140) = box29512_0_gram21_run0 :=
  box29512_0_gram21_run0_eq

def box29512_0_gram21 : Tree 12 := .close 9 0xa165a684a184618464726432768142808140
private theorem box29512_0_gram21_checked : box29512_0_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram21_run (by decide +kernel)

private def box29512_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram20_right.bind (run row29512Orientation.signs 26 0x70646043708260826472768164816381867187614231872121306185618485a32183647264327681538142803280834081408320))).map Grid.toRows)
private def box29512_0_gram22_run0 : Option (Grid 12) := box29512_0_gram22_run0Rows.map Grid.ofRows
private theorem box29512_0_gram22_run0_eq : (box29512_0_gram20_right.bind (run row29512Orientation.signs 26 0x70646043708260826472768164816381867187614231872121306185618485a32183647264327681538142803280834081408320)) = box29512_0_gram22_run0 := by decide +kernel

private theorem box29512_0_gram22_run : box29512_0_gram20_right.bind (run row29512Orientation.signs 26 0x70646043708260826472768164816381867187614231872121306185618485a32183647264327681538142803280834081408320) = box29512_0_gram22_run0 :=
  box29512_0_gram22_run0_eq

def box29512_0_gram22 : Tree 12 := .close 26 0x70646043708260826472768164816381867187614231872121306185618485a32183647264327681538142803280834081408320
private theorem box29512_0_gram22_checked : box29512_0_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram22_run (by decide +kernel)

def box29512_0_gram20 : Tree 12 := .split 9 0x6185a13281302130638585a3a28383408140 0 8 (192552741893823) box29512_0_gram21 box29512_0_gram22
private theorem box29512_0_gram20_checked : box29512_0_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram20_run box29512_0_gram20_left_eq box29512_0_gram20_right_eq box29512_0_gram21_checked box29512_0_gram22_checked

private def box29512_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram19_right.bind (run row29512Orientation.signs 32 0x619896b797b6817661a5a165a68496b7648797b6978196817681648187406187618587a4a740a08485a3647264326381a04161a5a685a184a1327681213085a4a283428083408140))).map Grid.toRows)
private def box29512_0_gram23_run0 : Option (Grid 12) := box29512_0_gram23_run0Rows.map Grid.ofRows
private theorem box29512_0_gram23_run0_eq : (box29512_0_gram19_right.bind (run row29512Orientation.signs 32 0x619896b797b6817661a5a165a68496b7648797b6978196817681648187406187618587a4a740a08485a3647264326381a04161a5a685a184a1327681213085a4a283428083408140)) = box29512_0_gram23_run0 := by decide +kernel

private def box29512_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram23_run0.bind (run row29512Orientation.signs 4 0x619896b797b68176))).map Grid.toRows)
private def box29512_0_gram23_run32 : Option (Grid 12) := box29512_0_gram23_run32Rows.map Grid.ofRows
private theorem box29512_0_gram23_run32_eq : (box29512_0_gram23_run0.bind (run row29512Orientation.signs 4 0x619896b797b68176)) = box29512_0_gram23_run32 := by decide +kernel

private theorem box29512_0_gram23_run : box29512_0_gram19_right.bind (run row29512Orientation.signs 36 0x619896b797b6817661a5a165a68496b7648797b6978196817681648187406187618587a4a740a08485a3647264326381a04161a5a685a184a1327681213085a4a283428083408140) = box29512_0_gram23_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0x619896b797b6817661a5a165a68496b7648797b6978196817681648187406187618587a4a740a08485a3647264326381a04161a5a685a184a1327681213085a4a283428083408140 box29512_0_gram23_run0_eq (box29512_0_gram23_run32_eq)

def box29512_0_gram23 : Tree 12 := .close 36 0x619896b797b6817661a5a165a68496b7648797b6978196817681648187406187618587a4a740a08485a3647264326381a04161a5a685a184a1327681213085a4a283428083408140
private theorem box29512_0_gram23_checked : box29512_0_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram23_run (by decide +kernel)

def box29512_0_gram19 : Tree 12 := .split 7 0x81306320a2844280328083408320 4 8 (-120792813620399) box29512_0_gram20 box29512_0_gram23
private theorem box29512_0_gram19_checked : box29512_0_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram19_run box29512_0_gram19_left_eq box29512_0_gram19_right_eq box29512_0_gram20_checked box29512_0_gram23_checked

def box29512_0_gram17 : Tree 12 := .split 2 0x85a48374 0 8 (180948164742201) box29512_0_gram18 box29512_0_gram19
private theorem box29512_0_gram17_checked : box29512_0_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram17_run box29512_0_gram17_left_eq box29512_0_gram17_right_eq box29512_0_gram18_checked box29512_0_gram19_checked

def box29512_0_gram13 : Tree 12 := .split 1 0x8320 4 8 (-132702028681120) box29512_0_gram14 box29512_0_gram17
private theorem box29512_0_gram13_checked : box29512_0_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram13_run box29512_0_gram13_left_eq box29512_0_gram13_right_eq box29512_0_gram14_checked box29512_0_gram17_checked

def box29512_0_gram7 : Tree 12 := .split 0 0x0 0 8 (157739010438956) box29512_0_gram8 box29512_0_gram13
private theorem box29512_0_gram7_checked : box29512_0_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram7_run box29512_0_gram7_left_eq box29512_0_gram7_right_eq box29512_0_gram8_checked box29512_0_gram13_checked

def box29512_0_gram5 : Tree 12 := .split 0 0x0 4 8 (-156520458802562) box29512_0_gram6 box29512_0_gram7
private theorem box29512_0_gram5_checked : box29512_0_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram5_run box29512_0_gram5_left_eq box29512_0_gram5_right_eq box29512_0_gram6_checked box29512_0_gram7_checked

def box29512_0_gram1 : Tree 12 := .split 0 0x0 0 8 (111320701832466) box29512_0_gram2 box29512_0_gram5
private theorem box29512_0_gram1_checked : box29512_0_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram1_run box29512_0_gram1_left_eq box29512_0_gram1_right_eq box29512_0_gram2_checked box29512_0_gram5_checked

private theorem box29512_0_gram24_run : box29512_0_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram0_right

private def box29512_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram0_right 0 0 0 8 (111320701832466) false).map Grid.toRows)
private def box29512_0_gram24_left : Option (Grid 12) := box29512_0_gram24_leftRows.map Grid.ofRows
private theorem box29512_0_gram24_left_eq : splitChild? row29512Orientation.signs box29512_0_gram0_right 0 0 0 8 (111320701832466) false = box29512_0_gram24_left := by decide +kernel

private def box29512_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram0_right 0 0 0 8 (111320701832466) true).map Grid.toRows)
private def box29512_0_gram24_right : Option (Grid 12) := box29512_0_gram24_rightRows.map Grid.ofRows
private theorem box29512_0_gram24_right_eq : splitChild? row29512Orientation.signs box29512_0_gram0_right 0 0 0 8 (111320701832466) true = box29512_0_gram24_right := by decide +kernel

private def box29512_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram24_left.bind (run row29512Orientation.signs 17 0x80948093908394738043978183719071978081708740834081308174847083708740))).map Grid.toRows)
private def box29512_0_gram25_run0 : Option (Grid 12) := box29512_0_gram25_run0Rows.map Grid.ofRows
private theorem box29512_0_gram25_run0_eq : (box29512_0_gram24_left.bind (run row29512Orientation.signs 17 0x80948093908394738043978183719071978081708740834081308174847083708740)) = box29512_0_gram25_run0 := by decide +kernel

private theorem box29512_0_gram25_run : box29512_0_gram24_left.bind (run row29512Orientation.signs 17 0x80948093908394738043978183719071978081708740834081308174847083708740) = box29512_0_gram25_run0 :=
  box29512_0_gram25_run0_eq

def box29512_0_gram25 : Tree 12 := .close 17 0x80948093908394738043978183719071978081708740834081308174847083708740
private theorem box29512_0_gram25_checked : box29512_0_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram25_run (by decide +kernel)

private theorem box29512_0_gram26_run : box29512_0_gram24_right.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram24_right :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram24_right

private def box29512_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram24_right 0 0 4 8 (-61246738316794) false).map Grid.toRows)
private def box29512_0_gram26_left : Option (Grid 12) := box29512_0_gram26_leftRows.map Grid.ofRows
private theorem box29512_0_gram26_left_eq : splitChild? row29512Orientation.signs box29512_0_gram24_right 0 0 4 8 (-61246738316794) false = box29512_0_gram26_left := by decide +kernel

private def box29512_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram24_right 0 0 4 8 (-61246738316794) true).map Grid.toRows)
private def box29512_0_gram26_right : Option (Grid 12) := box29512_0_gram26_rightRows.map Grid.ofRows
private theorem box29512_0_gram26_right_eq : splitChild? row29512Orientation.signs box29512_0_gram24_right 0 0 4 8 (-61246738316794) true = box29512_0_gram26_right := by decide +kernel

private def box29512_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram26_left.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_0_gram27_run0 : Option (Grid 12) := box29512_0_gram27_run0Rows.map Grid.ofRows
private theorem box29512_0_gram27_run0_eq : (box29512_0_gram26_left.bind (run row29512Orientation.signs 1 0x8374)) = box29512_0_gram27_run0 := by decide +kernel

private theorem box29512_0_gram27_run : box29512_0_gram26_left.bind (run row29512Orientation.signs 1 0x8374) = box29512_0_gram27_run0 :=
  box29512_0_gram27_run0_eq

private def box29512_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram27_run0 0 0 0 8 (157739010438956) false).map Grid.toRows)
private def box29512_0_gram27_left : Option (Grid 12) := box29512_0_gram27_leftRows.map Grid.ofRows
private theorem box29512_0_gram27_left_eq : splitChild? row29512Orientation.signs box29512_0_gram27_run0 0 0 0 8 (157739010438956) false = box29512_0_gram27_left := by decide +kernel

private def box29512_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram27_run0 0 0 0 8 (157739010438956) true).map Grid.toRows)
private def box29512_0_gram27_right : Option (Grid 12) := box29512_0_gram27_rightRows.map Grid.ofRows
private theorem box29512_0_gram27_right_eq : splitChild? row29512Orientation.signs box29512_0_gram27_run0 0 0 0 8 (157739010438956) true = box29512_0_gram27_right := by decide +kernel

private def box29512_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram27_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_0_gram28_run0 : Option (Grid 12) := box29512_0_gram28_run0Rows.map Grid.ofRows
private theorem box29512_0_gram28_run0_eq : (box29512_0_gram27_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_0_gram28_run0 := by decide +kernel

private theorem box29512_0_gram28_run : box29512_0_gram27_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_0_gram28_run0 :=
  box29512_0_gram28_run0_eq

private def box29512_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram28_run0 0 0 4 8 (-85065168438236) false).map Grid.toRows)
private def box29512_0_gram28_left : Option (Grid 12) := box29512_0_gram28_leftRows.map Grid.ofRows
private theorem box29512_0_gram28_left_eq : splitChild? row29512Orientation.signs box29512_0_gram28_run0 0 0 4 8 (-85065168438236) false = box29512_0_gram28_left := by decide +kernel

private def box29512_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram28_run0 0 0 4 8 (-85065168438236) true).map Grid.toRows)
private def box29512_0_gram28_right : Option (Grid 12) := box29512_0_gram28_rightRows.map Grid.ofRows
private theorem box29512_0_gram28_right_eq : splitChild? row29512Orientation.signs box29512_0_gram28_run0 0 0 4 8 (-85065168438236) true = box29512_0_gram28_right := by decide +kernel

private def box29512_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram28_left.bind (run row29512Orientation.signs 10 0x70a4a784a084a074a7808740873181a483408140))).map Grid.toRows)
private def box29512_0_gram29_run0 : Option (Grid 12) := box29512_0_gram29_run0Rows.map Grid.ofRows
private theorem box29512_0_gram29_run0_eq : (box29512_0_gram28_left.bind (run row29512Orientation.signs 10 0x70a4a784a084a074a7808740873181a483408140)) = box29512_0_gram29_run0 := by decide +kernel

private theorem box29512_0_gram29_run : box29512_0_gram28_left.bind (run row29512Orientation.signs 10 0x70a4a784a084a074a7808740873181a483408140) = box29512_0_gram29_run0 :=
  box29512_0_gram29_run0_eq

def box29512_0_gram29 : Tree 12 := .close 10 0x70a4a784a084a074a7808740873181a483408140
private theorem box29512_0_gram29_checked : box29512_0_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram29_run (by decide +kernel)

private def box29512_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram28_right.bind (run row29512Orientation.signs 5 0x80728740873183408140))).map Grid.toRows)
private def box29512_0_gram30_run0 : Option (Grid 12) := box29512_0_gram30_run0Rows.map Grid.ofRows
private theorem box29512_0_gram30_run0_eq : (box29512_0_gram28_right.bind (run row29512Orientation.signs 5 0x80728740873183408140)) = box29512_0_gram30_run0 := by decide +kernel

private theorem box29512_0_gram30_run : box29512_0_gram28_right.bind (run row29512Orientation.signs 5 0x80728740873183408140) = box29512_0_gram30_run0 :=
  box29512_0_gram30_run0_eq

def box29512_0_gram30 : Tree 12 := .close 5 0x80728740873183408140
private theorem box29512_0_gram30_checked : box29512_0_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram30_run (by decide +kernel)

def box29512_0_gram28 : Tree 12 := .split 1 0x8130 4 8 (-85065168438236) box29512_0_gram29 box29512_0_gram30
private theorem box29512_0_gram28_checked : box29512_0_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram28_run box29512_0_gram28_left_eq box29512_0_gram28_right_eq box29512_0_gram29_checked box29512_0_gram30_checked

private theorem box29512_0_gram31_run : box29512_0_gram27_right.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram27_right :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram27_right

private def box29512_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram27_right 0 0 4 8 (-85065168438236) false).map Grid.toRows)
private def box29512_0_gram31_left : Option (Grid 12) := box29512_0_gram31_leftRows.map Grid.ofRows
private theorem box29512_0_gram31_left_eq : splitChild? row29512Orientation.signs box29512_0_gram27_right 0 0 4 8 (-85065168438236) false = box29512_0_gram31_left := by decide +kernel

private def box29512_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram27_right 0 0 4 8 (-85065168438236) true).map Grid.toRows)
private def box29512_0_gram31_right : Option (Grid 12) := box29512_0_gram31_rightRows.map Grid.ofRows
private theorem box29512_0_gram31_right_eq : splitChild? row29512Orientation.signs box29512_0_gram27_right 0 0 4 8 (-85065168438236) true = box29512_0_gram31_right := by decide +kernel

private theorem box29512_0_gram32_run : box29512_0_gram31_left.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram31_left :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram31_left

private def box29512_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram31_left 0 0 0 8 (180948164742201) false).map Grid.toRows)
private def box29512_0_gram32_left : Option (Grid 12) := box29512_0_gram32_leftRows.map Grid.ofRows
private theorem box29512_0_gram32_left_eq : splitChild? row29512Orientation.signs box29512_0_gram31_left 0 0 0 8 (180948164742201) false = box29512_0_gram32_left := by decide +kernel

private def box29512_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram31_left 0 0 0 8 (180948164742201) true).map Grid.toRows)
private def box29512_0_gram32_right : Option (Grid 12) := box29512_0_gram32_rightRows.map Grid.ofRows
private theorem box29512_0_gram32_right_eq : splitChild? row29512Orientation.signs box29512_0_gram31_left 0 0 0 8 (180948164742201) true = box29512_0_gram32_right := by decide +kernel

private def box29512_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram32_left.bind (run row29512Orientation.signs 20 0x84a1a14081a7718661a5a165a184a084a651a740a1876187a087a784768187408731834081408130))).map Grid.toRows)
private def box29512_0_gram33_run0 : Option (Grid 12) := box29512_0_gram33_run0Rows.map Grid.ofRows
private theorem box29512_0_gram33_run0_eq : (box29512_0_gram32_left.bind (run row29512Orientation.signs 20 0x84a1a14081a7718661a5a165a184a084a651a740a1876187a087a784768187408731834081408130)) = box29512_0_gram33_run0 := by decide +kernel

private theorem box29512_0_gram33_run : box29512_0_gram32_left.bind (run row29512Orientation.signs 20 0x84a1a14081a7718661a5a165a184a084a651a740a1876187a087a784768187408731834081408130) = box29512_0_gram33_run0 :=
  box29512_0_gram33_run0_eq

def box29512_0_gram33 : Tree 12 := .close 20 0x84a1a14081a7718661a5a165a184a084a651a740a1876187a087a784768187408731834081408130
private theorem box29512_0_gram33_checked : box29512_0_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram33_run (by decide +kernel)

private def box29512_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram32_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_0_gram34_run0 : Option (Grid 12) := box29512_0_gram34_run0Rows.map Grid.ofRows
private theorem box29512_0_gram34_run0_eq : (box29512_0_gram32_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_0_gram34_run0 := by decide +kernel

private theorem box29512_0_gram34_run : box29512_0_gram32_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_0_gram34_run0 :=
  box29512_0_gram34_run0_eq

private def box29512_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram34_run0 0 0 4 8 (-96974383498957) false).map Grid.toRows)
private def box29512_0_gram34_left : Option (Grid 12) := box29512_0_gram34_leftRows.map Grid.ofRows
private theorem box29512_0_gram34_left_eq : splitChild? row29512Orientation.signs box29512_0_gram34_run0 0 0 4 8 (-96974383498957) false = box29512_0_gram34_left := by decide +kernel

private def box29512_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram34_run0 0 0 4 8 (-96974383498957) true).map Grid.toRows)
private def box29512_0_gram34_right : Option (Grid 12) := box29512_0_gram34_rightRows.map Grid.ofRows
private theorem box29512_0_gram34_right_eq : splitChild? row29512Orientation.signs box29512_0_gram34_run0 0 0 4 8 (-96974383498957) true = box29512_0_gram34_right := by decide +kernel

private def box29512_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram34_left.bind (run row29512Orientation.signs 5 0x2130a284428032808340))).map Grid.toRows)
private def box29512_0_gram35_run0 : Option (Grid 12) := box29512_0_gram35_run0Rows.map Grid.ofRows
private theorem box29512_0_gram35_run0_eq : (box29512_0_gram34_left.bind (run row29512Orientation.signs 5 0x2130a284428032808340)) = box29512_0_gram35_run0 := by decide +kernel

private theorem box29512_0_gram35_run : box29512_0_gram34_left.bind (run row29512Orientation.signs 5 0x2130a284428032808340) = box29512_0_gram35_run0 :=
  box29512_0_gram35_run0_eq

private def box29512_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram35_run0 0 0 0 8 (192552741893823) false).map Grid.toRows)
private def box29512_0_gram35_left : Option (Grid 12) := box29512_0_gram35_leftRows.map Grid.ofRows
private theorem box29512_0_gram35_left_eq : splitChild? row29512Orientation.signs box29512_0_gram35_run0 0 0 0 8 (192552741893823) false = box29512_0_gram35_left := by decide +kernel

private def box29512_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram35_run0 0 0 0 8 (192552741893823) true).map Grid.toRows)
private def box29512_0_gram35_right : Option (Grid 12) := box29512_0_gram35_rightRows.map Grid.ofRows
private theorem box29512_0_gram35_right_eq : splitChild? row29512Orientation.signs box29512_0_gram35_run0 0 0 0 8 (192552741893823) true = box29512_0_gram35_right := by decide +kernel

private def box29512_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram35_left.bind (run row29512Orientation.signs 13 0xa165a6846481618761a5a18464728742a1327681428032808140))).map Grid.toRows)
private def box29512_0_gram36_run0 : Option (Grid 12) := box29512_0_gram36_run0Rows.map Grid.ofRows
private theorem box29512_0_gram36_run0_eq : (box29512_0_gram35_left.bind (run row29512Orientation.signs 13 0xa165a6846481618761a5a18464728742a1327681428032808140)) = box29512_0_gram36_run0 := by decide +kernel

private theorem box29512_0_gram36_run : box29512_0_gram35_left.bind (run row29512Orientation.signs 13 0xa165a6846481618761a5a18464728742a1327681428032808140) = box29512_0_gram36_run0 :=
  box29512_0_gram36_run0_eq

def box29512_0_gram36 : Tree 12 := .close 13 0xa165a6846481618761a5a18464728742a1327681428032808140
private theorem box29512_0_gram36_checked : box29512_0_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram36_run (by decide +kernel)

private def box29512_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram35_right.bind (run row29512Orientation.signs 15 0xa165a68461846472768164816451618761a5a1848742a132428032808140))).map Grid.toRows)
private def box29512_0_gram37_run0 : Option (Grid 12) := box29512_0_gram37_run0Rows.map Grid.ofRows
private theorem box29512_0_gram37_run0_eq : (box29512_0_gram35_right.bind (run row29512Orientation.signs 15 0xa165a68461846472768164816451618761a5a1848742a132428032808140)) = box29512_0_gram37_run0 := by decide +kernel

private theorem box29512_0_gram37_run : box29512_0_gram35_right.bind (run row29512Orientation.signs 15 0xa165a68461846472768164816451618761a5a1848742a132428032808140) = box29512_0_gram37_run0 :=
  box29512_0_gram37_run0_eq

def box29512_0_gram37 : Tree 12 := .close 15 0xa165a68461846472768164816451618761a5a1848742a132428032808140
private theorem box29512_0_gram37_checked : box29512_0_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram37_run (by decide +kernel)

def box29512_0_gram35 : Tree 12 := .split 5 0x2130a284428032808340 0 8 (192552741893823) box29512_0_gram36 box29512_0_gram37
private theorem box29512_0_gram35_checked : box29512_0_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram35_run box29512_0_gram35_left_eq box29512_0_gram35_right_eq box29512_0_gram36_checked box29512_0_gram37_checked

private def box29512_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram34_right.bind (run row29512Orientation.signs 15 0xa165a684a18464816487a1876187a7846472768187408731428083408140))).map Grid.toRows)
private def box29512_0_gram38_run0 : Option (Grid 12) := box29512_0_gram38_run0Rows.map Grid.ofRows
private theorem box29512_0_gram38_run0_eq : (box29512_0_gram34_right.bind (run row29512Orientation.signs 15 0xa165a684a18464816487a1876187a7846472768187408731428083408140)) = box29512_0_gram38_run0 := by decide +kernel

private theorem box29512_0_gram38_run : box29512_0_gram34_right.bind (run row29512Orientation.signs 15 0xa165a684a18464816487a1876187a7846472768187408731428083408140) = box29512_0_gram38_run0 :=
  box29512_0_gram38_run0_eq

def box29512_0_gram38 : Tree 12 := .close 15 0xa165a684a18464816487a1876187a7846472768187408731428083408140
private theorem box29512_0_gram38_checked : box29512_0_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram38_run (by decide +kernel)

def box29512_0_gram34 : Tree 12 := .split 2 0x81308320 4 8 (-96974383498957) box29512_0_gram35 box29512_0_gram38
private theorem box29512_0_gram34_checked : box29512_0_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram34_run box29512_0_gram34_left_eq box29512_0_gram34_right_eq box29512_0_gram35_checked box29512_0_gram38_checked

def box29512_0_gram32 : Tree 12 := .split 0 0x0 0 8 (180948164742201) box29512_0_gram33 box29512_0_gram34
private theorem box29512_0_gram32_checked : box29512_0_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram32_run box29512_0_gram32_left_eq box29512_0_gram32_right_eq box29512_0_gram33_checked box29512_0_gram34_checked

private theorem box29512_0_gram39_run : box29512_0_gram31_right.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram31_right :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram31_right

private def box29512_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram31_right 0 0 0 8 (180948164742201) false).map Grid.toRows)
private def box29512_0_gram39_left : Option (Grid 12) := box29512_0_gram39_leftRows.map Grid.ofRows
private theorem box29512_0_gram39_left_eq : splitChild? row29512Orientation.signs box29512_0_gram31_right 0 0 0 8 (180948164742201) false = box29512_0_gram39_left := by decide +kernel

private def box29512_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram31_right 0 0 0 8 (180948164742201) true).map Grid.toRows)
private def box29512_0_gram39_right : Option (Grid 12) := box29512_0_gram39_rightRows.map Grid.ofRows
private theorem box29512_0_gram39_right_eq : splitChild? row29512Orientation.signs box29512_0_gram31_right 0 0 0 8 (180948164742201) true = box29512_0_gram39_right := by decide +kernel

private def box29512_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram39_left.bind (run row29512Orientation.signs 32 0xa065506450a3a653607254a163a0a640a3406340a1406487a187a0876087a165a78461847084a6537682647276806480427087406340a68570846084648264728742768187314280834081408130))).map Grid.toRows)
private def box29512_0_gram40_run0 : Option (Grid 12) := box29512_0_gram40_run0Rows.map Grid.ofRows
private theorem box29512_0_gram40_run0_eq : (box29512_0_gram39_left.bind (run row29512Orientation.signs 32 0xa065506450a3a653607254a163a0a640a3406340a1406487a187a0876087a165a78461847084a6537682647276806480427087406340a68570846084648264728742768187314280834081408130)) = box29512_0_gram40_run0 := by decide +kernel

private def box29512_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram40_run0.bind (run row29512Orientation.signs 7 0xa065506450a3a653607254a163a0))).map Grid.toRows)
private def box29512_0_gram40_run32 : Option (Grid 12) := box29512_0_gram40_run32Rows.map Grid.ofRows
private theorem box29512_0_gram40_run32_eq : (box29512_0_gram40_run0.bind (run row29512Orientation.signs 7 0xa065506450a3a653607254a163a0)) = box29512_0_gram40_run32 := by decide +kernel

private theorem box29512_0_gram40_run : box29512_0_gram39_left.bind (run row29512Orientation.signs 39 0xa065506450a3a653607254a163a0a640a3406340a1406487a187a0876087a165a78461847084a6537682647276806480427087406340a68570846084648264728742768187314280834081408130) = box29512_0_gram40_run32 :=
  run_from_eq row29512Orientation.signs 32 7 0xa065506450a3a653607254a163a0a640a3406340a1406487a187a0876087a165a78461847084a6537682647276806480427087406340a68570846084648264728742768187314280834081408130 box29512_0_gram40_run0_eq (box29512_0_gram40_run32_eq)

def box29512_0_gram40 : Tree 12 := .close 39 0xa065506450a3a653607254a163a0a640a3406340a1406487a187a0876087a165a78461847084a6537682647276806480427087406340a68570846084648264728742768187314280834081408130
private theorem box29512_0_gram40_checked : box29512_0_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram40_run (by decide +kernel)

private def box29512_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram39_right.bind (run row29512Orientation.signs 24 0x918797b69681768196b7718661a5a18497817681a651a1876187a7847184874087212130873132808340814081308320))).map Grid.toRows)
private def box29512_0_gram41_run0 : Option (Grid 12) := box29512_0_gram41_run0Rows.map Grid.ofRows
private theorem box29512_0_gram41_run0_eq : (box29512_0_gram39_right.bind (run row29512Orientation.signs 24 0x918797b69681768196b7718661a5a18497817681a651a1876187a7847184874087212130873132808340814081308320)) = box29512_0_gram41_run0 := by decide +kernel

private theorem box29512_0_gram41_run : box29512_0_gram39_right.bind (run row29512Orientation.signs 24 0x918797b69681768196b7718661a5a18497817681a651a1876187a7847184874087212130873132808340814081308320) = box29512_0_gram41_run0 :=
  box29512_0_gram41_run0_eq

def box29512_0_gram41 : Tree 12 := .close 24 0x918797b69681768196b7718661a5a18497817681a651a1876187a7847184874087212130873132808340814081308320
private theorem box29512_0_gram41_checked : box29512_0_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram41_run (by decide +kernel)

def box29512_0_gram39 : Tree 12 := .split 0 0x0 0 8 (180948164742201) box29512_0_gram40 box29512_0_gram41
private theorem box29512_0_gram39_checked : box29512_0_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram39_run box29512_0_gram39_left_eq box29512_0_gram39_right_eq box29512_0_gram40_checked box29512_0_gram41_checked

def box29512_0_gram31 : Tree 12 := .split 0 0x0 4 8 (-85065168438236) box29512_0_gram32 box29512_0_gram39
private theorem box29512_0_gram31_checked : box29512_0_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram31_run box29512_0_gram31_left_eq box29512_0_gram31_right_eq box29512_0_gram32_checked box29512_0_gram39_checked

def box29512_0_gram27 : Tree 12 := .split 1 0x8374 0 8 (157739010438956) box29512_0_gram28 box29512_0_gram31
private theorem box29512_0_gram27_checked : box29512_0_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram27_run box29512_0_gram27_left_eq box29512_0_gram27_right_eq box29512_0_gram28_checked box29512_0_gram31_checked

private theorem box29512_0_gram42_run : box29512_0_gram26_right.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram26_right :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram26_right

private def box29512_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram26_right 0 0 0 8 (157739010438956) false).map Grid.toRows)
private def box29512_0_gram42_left : Option (Grid 12) := box29512_0_gram42_leftRows.map Grid.ofRows
private theorem box29512_0_gram42_left_eq : splitChild? row29512Orientation.signs box29512_0_gram26_right 0 0 0 8 (157739010438956) false = box29512_0_gram42_left := by decide +kernel

private def box29512_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram26_right 0 0 0 8 (157739010438956) true).map Grid.toRows)
private def box29512_0_gram42_right : Option (Grid 12) := box29512_0_gram42_rightRows.map Grid.ofRows
private theorem box29512_0_gram42_right_eq : splitChild? row29512Orientation.signs box29512_0_gram26_right 0 0 0 8 (157739010438956) true = box29512_0_gram42_right := by decide +kernel

private def box29512_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram42_left.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_0_gram43_run0 : Option (Grid 12) := box29512_0_gram43_run0Rows.map Grid.ofRows
private theorem box29512_0_gram43_run0_eq : (box29512_0_gram42_left.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_0_gram43_run0 := by decide +kernel

private theorem box29512_0_gram43_run : box29512_0_gram42_left.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_0_gram43_run0 :=
  box29512_0_gram43_run0_eq

def box29512_0_gram43 : Tree 12 := .close 3 0x847242808740
private theorem box29512_0_gram43_checked : box29512_0_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram43_run (by decide +kernel)

private theorem box29512_0_gram44_run : box29512_0_gram42_right.bind (run row29512Orientation.signs 0 0x0) = box29512_0_gram42_right :=
  run_from_zero row29512Orientation.signs 0 box29512_0_gram42_right

private def box29512_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram42_right 0 0 4 8 (-37428308195352) false).map Grid.toRows)
private def box29512_0_gram44_left : Option (Grid 12) := box29512_0_gram44_leftRows.map Grid.ofRows
private theorem box29512_0_gram44_left_eq : splitChild? row29512Orientation.signs box29512_0_gram42_right 0 0 4 8 (-37428308195352) false = box29512_0_gram44_left := by decide +kernel

private def box29512_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram42_right 0 0 4 8 (-37428308195352) true).map Grid.toRows)
private def box29512_0_gram44_right : Option (Grid 12) := box29512_0_gram44_rightRows.map Grid.ofRows
private theorem box29512_0_gram44_right_eq : splitChild? row29512Orientation.signs box29512_0_gram42_right 0 0 4 8 (-37428308195352) true = box29512_0_gram44_right := by decide +kernel

private def box29512_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram44_left.bind (run row29512Orientation.signs 2 0x87424280))).map Grid.toRows)
private def box29512_0_gram45_run0 : Option (Grid 12) := box29512_0_gram45_run0Rows.map Grid.ofRows
private theorem box29512_0_gram45_run0_eq : (box29512_0_gram44_left.bind (run row29512Orientation.signs 2 0x87424280)) = box29512_0_gram45_run0 := by decide +kernel

private theorem box29512_0_gram45_run : box29512_0_gram44_left.bind (run row29512Orientation.signs 2 0x87424280) = box29512_0_gram45_run0 :=
  box29512_0_gram45_run0_eq

private def box29512_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram45_run0 0 0 0 8 (180948164742201) false).map Grid.toRows)
private def box29512_0_gram45_left : Option (Grid 12) := box29512_0_gram45_leftRows.map Grid.ofRows
private theorem box29512_0_gram45_left_eq : splitChild? row29512Orientation.signs box29512_0_gram45_run0 0 0 0 8 (180948164742201) false = box29512_0_gram45_left := by decide +kernel

private def box29512_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_0_gram45_run0 0 0 0 8 (180948164742201) true).map Grid.toRows)
private def box29512_0_gram45_right : Option (Grid 12) := box29512_0_gram45_rightRows.map Grid.ofRows
private theorem box29512_0_gram45_right_eq : splitChild? row29512Orientation.signs box29512_0_gram45_run0 0 0 0 8 (180948164742201) true = box29512_0_gram45_right := by decide +kernel

private def box29512_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram45_left.bind (run row29512Orientation.signs 2 0x84708740))).map Grid.toRows)
private def box29512_0_gram46_run0 : Option (Grid 12) := box29512_0_gram46_run0Rows.map Grid.ofRows
private theorem box29512_0_gram46_run0_eq : (box29512_0_gram45_left.bind (run row29512Orientation.signs 2 0x84708740)) = box29512_0_gram46_run0 := by decide +kernel

private theorem box29512_0_gram46_run : box29512_0_gram45_left.bind (run row29512Orientation.signs 2 0x84708740) = box29512_0_gram46_run0 :=
  box29512_0_gram46_run0_eq

def box29512_0_gram46 : Tree 12 := .close 2 0x84708740
private theorem box29512_0_gram46_checked : box29512_0_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram45_left = true :=
  Tree.checkToFrom_close_eq box29512_0_gram46_run (by decide +kernel)

private def box29512_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram45_right.bind (run row29512Orientation.signs 27 0x817661a5a1658672a140814076b996b7a1876187a7847184a08480747682a082978184708740a2847084874296814280814081308320))).map Grid.toRows)
private def box29512_0_gram47_run0 : Option (Grid 12) := box29512_0_gram47_run0Rows.map Grid.ofRows
private theorem box29512_0_gram47_run0_eq : (box29512_0_gram45_right.bind (run row29512Orientation.signs 27 0x817661a5a1658672a140814076b996b7a1876187a7847184a08480747682a082978184708740a2847084874296814280814081308320)) = box29512_0_gram47_run0 := by decide +kernel

private theorem box29512_0_gram47_run : box29512_0_gram45_right.bind (run row29512Orientation.signs 27 0x817661a5a1658672a140814076b996b7a1876187a7847184a08480747682a082978184708740a2847084874296814280814081308320) = box29512_0_gram47_run0 :=
  box29512_0_gram47_run0_eq

def box29512_0_gram47 : Tree 12 := .close 27 0x817661a5a1658672a140814076b996b7a1876187a7847184a08480747682a082978184708740a2847084874296814280814081308320
private theorem box29512_0_gram47_checked : box29512_0_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram47_run (by decide +kernel)

def box29512_0_gram45 : Tree 12 := .split 2 0x87424280 0 8 (180948164742201) box29512_0_gram46 box29512_0_gram47
private theorem box29512_0_gram45_checked : box29512_0_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram44_left = true :=
  Tree.checkToFrom_split_eq box29512_0_gram45_run box29512_0_gram45_left_eq box29512_0_gram45_right_eq box29512_0_gram46_checked box29512_0_gram47_checked

private def box29512_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_0_gram44_right.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_0_gram48_run0 : Option (Grid 12) := box29512_0_gram48_run0Rows.map Grid.ofRows
private theorem box29512_0_gram48_run0_eq : (box29512_0_gram44_right.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_0_gram48_run0 := by decide +kernel

private theorem box29512_0_gram48_run : box29512_0_gram44_right.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_0_gram48_run0 :=
  box29512_0_gram48_run0_eq

def box29512_0_gram48 : Tree 12 := .close 3 0x847242808740
private theorem box29512_0_gram48_checked : box29512_0_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box29512_0_gram48_run (by decide +kernel)

def box29512_0_gram44 : Tree 12 := .split 0 0x0 4 8 (-37428308195352) box29512_0_gram45 box29512_0_gram48
private theorem box29512_0_gram44_checked : box29512_0_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram44_run box29512_0_gram44_left_eq box29512_0_gram44_right_eq box29512_0_gram45_checked box29512_0_gram48_checked

def box29512_0_gram42 : Tree 12 := .split 0 0x0 0 8 (157739010438956) box29512_0_gram43 box29512_0_gram44
private theorem box29512_0_gram42_checked : box29512_0_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram42_run box29512_0_gram42_left_eq box29512_0_gram42_right_eq box29512_0_gram43_checked box29512_0_gram44_checked

def box29512_0_gram26 : Tree 12 := .split 0 0x0 4 8 (-61246738316794) box29512_0_gram27 box29512_0_gram42
private theorem box29512_0_gram26_checked : box29512_0_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram26_run box29512_0_gram26_left_eq box29512_0_gram26_right_eq box29512_0_gram27_checked box29512_0_gram42_checked

def box29512_0_gram24 : Tree 12 := .split 0 0x0 0 8 (111320701832466) box29512_0_gram25 box29512_0_gram26
private theorem box29512_0_gram24_checked : box29512_0_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_0_gram24_run box29512_0_gram24_left_eq box29512_0_gram24_right_eq box29512_0_gram25_checked box29512_0_gram26_checked

def box29512_0_gram0 : Tree 12 := .split 12 0xa740632054a350a3a1539743a04342703270734071407310 4 8 (-108883598559678) box29512_0_gram1 box29512_0_gram24
private theorem box29512_0_gram0_checked : box29512_0_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_0_start = true :=
  Tree.checkToFrom_split_eq box29512_0_gram0_run box29512_0_gram0_left_eq box29512_0_gram0_right_eq box29512_0_gram1_checked box29512_0_gram24_checked

def box29512_0 : CoherenceTree 12 := .box box29512_0_gram0

theorem box29512_0_checked : box29512_0.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box29512_0_gram0)
    box29512_0_start_eq box29512_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
