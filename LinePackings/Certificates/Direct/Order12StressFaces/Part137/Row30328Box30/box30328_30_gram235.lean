module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram175_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_30_gram235_run0 : Option (Grid 12) := box30328_30_gram235_run0Rows.map Grid.ofRows
private theorem box30328_30_gram235_run0_eq : (box30328_30_gram175_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_30_gram235_run0 := by decide +kernel

private theorem box30328_30_gram235_run : box30328_30_gram175_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_30_gram235_run0 :=
  box30328_30_gram235_run0_eq

private def box30328_30_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram235_run0 0 0 0 5 (74785813889194) false).map Grid.toRows)
private def box30328_30_gram235_left : Option (Grid 12) := box30328_30_gram235_leftRows.map Grid.ofRows
private theorem box30328_30_gram235_left_eq : splitChild? row30328Orientation.signs box30328_30_gram235_run0 0 0 0 5 (74785813889194) false = box30328_30_gram235_left := by decide +kernel

private def box30328_30_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram235_run0 0 0 0 5 (74785813889194) true).map Grid.toRows)
private def box30328_30_gram235_right : Option (Grid 12) := box30328_30_gram235_rightRows.map Grid.ofRows
private theorem box30328_30_gram235_right_eq : splitChild? row30328Orientation.signs box30328_30_gram235_run0 0 0 0 5 (74785813889194) true = box30328_30_gram235_right := by decide +kernel

private def box30328_30_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram235_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150))).map Grid.toRows)
private def box30328_30_gram236_run0 : Option (Grid 12) := box30328_30_gram236_run0Rows.map Grid.ofRows
private theorem box30328_30_gram236_run0_eq : (box30328_30_gram235_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150)) = box30328_30_gram236_run0 := by decide +kernel

private theorem box30328_30_gram236_run : box30328_30_gram235_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150) = box30328_30_gram236_run0 :=
  box30328_30_gram236_run0_eq

def box30328_30_gram236 : Tree 12 := .close 6 0x205121505021215050212150
private theorem box30328_30_gram236_checked : box30328_30_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram235_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram236_run (by decide +kernel)

private theorem box30328_30_gram237_run : box30328_30_gram235_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram235_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram235_right

private def box30328_30_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram235_right 0 0 0 7 (164604697760379) false).map Grid.toRows)
private def box30328_30_gram237_left : Option (Grid 12) := box30328_30_gram237_leftRows.map Grid.ofRows
private theorem box30328_30_gram237_left_eq : splitChild? row30328Orientation.signs box30328_30_gram235_right 0 0 0 7 (164604697760379) false = box30328_30_gram237_left := by decide +kernel

private def box30328_30_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram235_right 0 0 0 7 (164604697760379) true).map Grid.toRows)
private def box30328_30_gram237_right : Option (Grid 12) := box30328_30_gram237_rightRows.map Grid.ofRows
private theorem box30328_30_gram237_right_eq : splitChild? row30328Orientation.signs box30328_30_gram235_right 0 0 0 7 (164604697760379) true = box30328_30_gram237_right := by decide +kernel

private theorem box30328_30_gram238_run : box30328_30_gram237_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram237_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram237_left

private def box30328_30_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram237_left 0 0 5 7 (-93275503996543) false).map Grid.toRows)
private def box30328_30_gram238_left : Option (Grid 12) := box30328_30_gram238_leftRows.map Grid.ofRows
private theorem box30328_30_gram238_left_eq : splitChild? row30328Orientation.signs box30328_30_gram237_left 0 0 5 7 (-93275503996543) false = box30328_30_gram238_left := by decide +kernel

private def box30328_30_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram237_left 0 0 5 7 (-93275503996543) true).map Grid.toRows)
private def box30328_30_gram238_right : Option (Grid 12) := box30328_30_gram238_rightRows.map Grid.ofRows
private theorem box30328_30_gram238_right_eq : splitChild? row30328Orientation.signs box30328_30_gram237_left 0 0 5 7 (-93275503996543) true = box30328_30_gram238_right := by decide +kernel

private def box30328_30_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram238_left.bind (run row30328Orientation.signs 8 0x32708765807365b7b3a7b2a6ba758765))).map Grid.toRows)
private def box30328_30_gram239_run0 : Option (Grid 12) := box30328_30_gram239_run0Rows.map Grid.ofRows
private theorem box30328_30_gram239_run0_eq : (box30328_30_gram238_left.bind (run row30328Orientation.signs 8 0x32708765807365b7b3a7b2a6ba758765)) = box30328_30_gram239_run0 := by decide +kernel

private theorem box30328_30_gram239_run : box30328_30_gram238_left.bind (run row30328Orientation.signs 8 0x32708765807365b7b3a7b2a6ba758765) = box30328_30_gram239_run0 :=
  box30328_30_gram239_run0_eq

private def box30328_30_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram239_run0 0 0 0 5 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram239_left : Option (Grid 12) := box30328_30_gram239_leftRows.map Grid.ofRows
private theorem box30328_30_gram239_left_eq : splitChild? row30328Orientation.signs box30328_30_gram239_run0 0 0 0 5 (97240534856990) false = box30328_30_gram239_left := by decide +kernel

private def box30328_30_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram239_run0 0 0 0 5 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram239_right : Option (Grid 12) := box30328_30_gram239_rightRows.map Grid.ofRows
private theorem box30328_30_gram239_right_eq : splitChild? row30328Orientation.signs box30328_30_gram239_run0 0 0 0 5 (97240534856990) true = box30328_30_gram239_right := by decide +kernel

private def box30328_30_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram239_left.bind (run row30328Orientation.signs 24 0x765365826372823063205320321060b8b0a782b6a0858073538031808750865081503120a8b78073b052605287502150))).map Grid.toRows)
private def box30328_30_gram240_run0 : Option (Grid 12) := box30328_30_gram240_run0Rows.map Grid.ofRows
private theorem box30328_30_gram240_run0_eq : (box30328_30_gram239_left.bind (run row30328Orientation.signs 24 0x765365826372823063205320321060b8b0a782b6a0858073538031808750865081503120a8b78073b052605287502150)) = box30328_30_gram240_run0 := by decide +kernel

private theorem box30328_30_gram240_run : box30328_30_gram239_left.bind (run row30328Orientation.signs 24 0x765365826372823063205320321060b8b0a782b6a0858073538031808750865081503120a8b78073b052605287502150) = box30328_30_gram240_run0 :=
  box30328_30_gram240_run0_eq

def box30328_30_gram240 : Tree 12 := .close 24 0x765365826372823063205320321060b8b0a782b6a0858073538031808750865081503120a8b78073b052605287502150
private theorem box30328_30_gram240_checked : box30328_30_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram240_run (by decide +kernel)

private def box30328_30_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram239_right.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_30_gram241_run0 : Option (Grid 12) := box30328_30_gram241_run0Rows.map Grid.ofRows
private theorem box30328_30_gram241_run0_eq : (box30328_30_gram239_right.bind (run row30328Orientation.signs 1 0xb052)) = box30328_30_gram241_run0 := by decide +kernel

private theorem box30328_30_gram241_run : box30328_30_gram239_right.bind (run row30328Orientation.signs 1 0xb052) = box30328_30_gram241_run0 :=
  box30328_30_gram241_run0_eq

private def box30328_30_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram241_run0 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram241_left : Option (Grid 12) := box30328_30_gram241_leftRows.map Grid.ofRows
private theorem box30328_30_gram241_left_eq : splitChild? row30328Orientation.signs box30328_30_gram241_run0 0 0 0 7 (142149976792583) false = box30328_30_gram241_left := by decide +kernel

private def box30328_30_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram241_run0 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram241_right : Option (Grid 12) := box30328_30_gram241_rightRows.map Grid.ofRows
private theorem box30328_30_gram241_right_eq : splitChild? row30328Orientation.signs box30328_30_gram241_run0 0 0 0 7 (142149976792583) true = box30328_30_gram241_right := by decide +kernel

private def box30328_30_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram241_left.bind (run row30328Orientation.signs 10 0x852082b686b086508230b0a78073a07260728750))).map Grid.toRows)
private def box30328_30_gram242_run0 : Option (Grid 12) := box30328_30_gram242_run0Rows.map Grid.ofRows
private theorem box30328_30_gram242_run0_eq : (box30328_30_gram241_left.bind (run row30328Orientation.signs 10 0x852082b686b086508230b0a78073a07260728750)) = box30328_30_gram242_run0 := by decide +kernel

private theorem box30328_30_gram242_run : box30328_30_gram241_left.bind (run row30328Orientation.signs 10 0x852082b686b086508230b0a78073a07260728750) = box30328_30_gram242_run0 :=
  box30328_30_gram242_run0_eq

def box30328_30_gram242 : Tree 12 := .close 10 0x852082b686b086508230b0a78073a07260728750
private theorem box30328_30_gram242_checked : box30328_30_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram241_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram242_run (by decide +kernel)

private def box30328_30_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram241_right.bind (run row30328Orientation.signs 13 0x7063763063b8b3a586758753532053a7a3726372607232707230))).map Grid.toRows)
private def box30328_30_gram243_run0 : Option (Grid 12) := box30328_30_gram243_run0Rows.map Grid.ofRows
private theorem box30328_30_gram243_run0_eq : (box30328_30_gram241_right.bind (run row30328Orientation.signs 13 0x7063763063b8b3a586758753532053a7a3726372607232707230)) = box30328_30_gram243_run0 := by decide +kernel

private theorem box30328_30_gram243_run : box30328_30_gram241_right.bind (run row30328Orientation.signs 13 0x7063763063b8b3a586758753532053a7a3726372607232707230) = box30328_30_gram243_run0 :=
  box30328_30_gram243_run0_eq

def box30328_30_gram243 : Tree 12 := .close 13 0x7063763063b8b3a586758753532053a7a3726372607232707230
private theorem box30328_30_gram243_checked : box30328_30_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram241_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram243_run (by decide +kernel)

def box30328_30_gram241 : Tree 12 := .split 1 0xb052 0 7 (142149976792583) box30328_30_gram242 box30328_30_gram243
private theorem box30328_30_gram241_checked : box30328_30_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram239_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram241_run box30328_30_gram241_left_eq box30328_30_gram241_right_eq box30328_30_gram242_checked box30328_30_gram243_checked

def box30328_30_gram239 : Tree 12 := .split 8 0x32708765807365b7b3a7b2a6ba758765 0 5 (97240534856990) box30328_30_gram240 box30328_30_gram241
private theorem box30328_30_gram239_checked : box30328_30_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram238_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram239_run box30328_30_gram239_left_eq box30328_30_gram239_right_eq box30328_30_gram240_checked box30328_30_gram241_checked

private def box30328_30_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram238_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_30_gram244_run0 : Option (Grid 12) := box30328_30_gram244_run0Rows.map Grid.ofRows
private theorem box30328_30_gram244_run0_eq : (box30328_30_gram238_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_30_gram244_run0 := by decide +kernel

private theorem box30328_30_gram244_run : box30328_30_gram238_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_30_gram244_run0 :=
  box30328_30_gram244_run0_eq

def box30328_30_gram244 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_30_gram244_checked : box30328_30_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram238_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram244_run (by decide +kernel)

def box30328_30_gram238 : Tree 12 := .split 0 0x0 5 7 (-93275503996543) box30328_30_gram239 box30328_30_gram244
private theorem box30328_30_gram238_checked : box30328_30_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram237_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram238_run box30328_30_gram238_left_eq box30328_30_gram238_right_eq box30328_30_gram239_checked box30328_30_gram244_checked

private def box30328_30_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram237_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_30_gram245_run0 : Option (Grid 12) := box30328_30_gram245_run0Rows.map Grid.ofRows
private theorem box30328_30_gram245_run0_eq : (box30328_30_gram237_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_30_gram245_run0 := by decide +kernel

private theorem box30328_30_gram245_run : box30328_30_gram237_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_30_gram245_run0 :=
  box30328_30_gram245_run0_eq

def box30328_30_gram245 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_30_gram245_checked : box30328_30_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram237_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram245_run (by decide +kernel)

def box30328_30_gram237 : Tree 12 := .split 0 0x0 0 7 (164604697760379) box30328_30_gram238 box30328_30_gram245
private theorem box30328_30_gram237_checked : box30328_30_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram235_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram237_run box30328_30_gram237_left_eq box30328_30_gram237_right_eq box30328_30_gram238_checked box30328_30_gram245_checked

def box30328_30_gram235 : Tree 12 := .split 1 0x65a7 0 5 (74785813889194) box30328_30_gram236 box30328_30_gram237
theorem box30328_30_gram235_checked : box30328_30_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram175_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram235_run box30328_30_gram235_left_eq box30328_30_gram235_right_eq box30328_30_gram236_checked box30328_30_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
