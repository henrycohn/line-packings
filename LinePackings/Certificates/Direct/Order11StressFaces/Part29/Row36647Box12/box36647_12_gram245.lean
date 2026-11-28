module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram131_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_12_gram245_run0 : Option (Grid 11) := box36647_12_gram245_run0Rows.map Grid.ofRows
private theorem box36647_12_gram245_run0_eq : (box36647_12_gram131_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_12_gram245_run0 := by decide +kernel

private theorem box36647_12_gram245_run : box36647_12_gram131_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_12_gram245_run0 :=
  box36647_12_gram245_run0_eq

private def box36647_12_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram245_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
private def box36647_12_gram245_left : Option (Grid 11) := box36647_12_gram245_leftRows.map Grid.ofRows
private theorem box36647_12_gram245_left_eq : splitChild? row36647Orientation.signs box36647_12_gram245_run0 0 0 5 6 (50680265935300) false = box36647_12_gram245_left := by decide +kernel

private def box36647_12_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram245_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
private def box36647_12_gram245_right : Option (Grid 11) := box36647_12_gram245_rightRows.map Grid.ofRows
private theorem box36647_12_gram245_right_eq : splitChild? row36647Orientation.signs box36647_12_gram245_run0 0 0 5 6 (50680265935300) true = box36647_12_gram245_right := by decide +kernel

private def box36647_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram245_left.bind (run row36647Orientation.signs 8 0x65416194915454616194915465a261a5a2659564))).map Grid.toRows)
private def box36647_12_gram246_run0 : Option (Grid 11) := box36647_12_gram246_run0Rows.map Grid.ofRows
private theorem box36647_12_gram246_run0_eq : (box36647_12_gram245_left.bind (run row36647Orientation.signs 8 0x65416194915454616194915465a261a5a2659564)) = box36647_12_gram246_run0 := by decide +kernel

private def box36647_12_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram246_run0.bind (run row36647Orientation.signs 2 0x65416194))).map Grid.toRows)
private def box36647_12_gram246_run8 : Option (Grid 11) := box36647_12_gram246_run8Rows.map Grid.ofRows
private theorem box36647_12_gram246_run8_eq : (box36647_12_gram246_run0.bind (run row36647Orientation.signs 2 0x65416194)) = box36647_12_gram246_run8 := by decide +kernel

private theorem box36647_12_gram246_run : box36647_12_gram245_left.bind (run row36647Orientation.signs 10 0x65416194915454616194915465a261a5a2659564) = box36647_12_gram246_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x65416194915454616194915465a261a5a2659564 box36647_12_gram246_run0_eq (box36647_12_gram246_run8_eq)

def box36647_12_gram246 : Tree 11 := .close 10 0x65416194915454616194915465a261a5a2659564
private theorem box36647_12_gram246_checked : box36647_12_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram245_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram246_run (by decide +kernel)

private theorem box36647_12_gram247_run : box36647_12_gram245_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram245_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram245_right

private def box36647_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram245_right 0 0 4 5 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram247_left : Option (Grid 11) := box36647_12_gram247_leftRows.map Grid.ofRows
private theorem box36647_12_gram247_left_eq : splitChild? row36647Orientation.signs box36647_12_gram245_right 0 0 4 5 (75534551577465) false = box36647_12_gram247_left := by decide +kernel

private def box36647_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram245_right 0 0 4 5 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram247_right : Option (Grid 11) := box36647_12_gram247_rightRows.map Grid.ofRows
private theorem box36647_12_gram247_right_eq : splitChild? row36647Orientation.signs box36647_12_gram245_right 0 0 4 5 (75534551577465) true = box36647_12_gram247_right := by decide +kernel

private def box36647_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram247_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6a2656194915461526542425121a6619495649154))).map Grid.toRows)
private def box36647_12_gram248_run0 : Option (Grid 11) := box36647_12_gram248_run0Rows.map Grid.ofRows
private theorem box36647_12_gram248_run0_eq : (box36647_12_gram247_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6a2656194915461526542425121a6619495649154)) = box36647_12_gram248_run0 := by decide +kernel

private def box36647_12_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram248_run0.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6a2656194))).map Grid.toRows)
private def box36647_12_gram248_run8 : Option (Grid 11) := box36647_12_gram248_run8Rows.map Grid.ofRows
private theorem box36647_12_gram248_run8_eq : (box36647_12_gram248_run0.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6a2656194)) = box36647_12_gram248_run8 := by decide +kernel

private def box36647_12_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram248_run8.bind (run row36647Orientation.signs 1 0x6154))).map Grid.toRows)
private def box36647_12_gram248_run16 : Option (Grid 11) := box36647_12_gram248_run16Rows.map Grid.ofRows
private theorem box36647_12_gram248_run16_eq : (box36647_12_gram248_run8.bind (run row36647Orientation.signs 1 0x6154)) = box36647_12_gram248_run16 := by decide +kernel

private theorem box36647_12_gram248_run : box36647_12_gram247_left.bind (run row36647Orientation.signs 17 0x61545462645261526542425121a6a2656194915461526542425121a6619495649154) = box36647_12_gram248_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x61545462645261526542425121a6a2656194915461526542425121a6619495649154 box36647_12_gram248_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x61545462645261526542425121a6a2656194 box36647_12_gram248_run8_eq (box36647_12_gram248_run16_eq))

def box36647_12_gram248 : Tree 11 := .close 17 0x61545462645261526542425121a6a2656194915461526542425121a6619495649154
private theorem box36647_12_gram248_checked : box36647_12_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram247_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram248_run (by decide +kernel)

private def box36647_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram247_right.bind (run row36647Orientation.signs 8 0x6152425121a66194915442a69564a451))).map Grid.toRows)
private def box36647_12_gram249_run0 : Option (Grid 11) := box36647_12_gram249_run0Rows.map Grid.ofRows
private theorem box36647_12_gram249_run0_eq : (box36647_12_gram247_right.bind (run row36647Orientation.signs 8 0x6152425121a66194915442a69564a451)) = box36647_12_gram249_run0 := by decide +kernel

private theorem box36647_12_gram249_run : box36647_12_gram247_right.bind (run row36647Orientation.signs 8 0x6152425121a66194915442a69564a451) = box36647_12_gram249_run0 :=
  box36647_12_gram249_run0_eq

private def box36647_12_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram249_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram249_left : Option (Grid 11) := box36647_12_gram249_leftRows.map Grid.ofRows
private theorem box36647_12_gram249_left_eq : splitChild? row36647Orientation.signs box36647_12_gram249_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram249_left := by decide +kernel

private def box36647_12_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram249_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram249_right : Option (Grid 11) := box36647_12_gram249_rightRows.map Grid.ofRows
private theorem box36647_12_gram249_right_eq : splitChild? row36647Orientation.signs box36647_12_gram249_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram249_right := by decide +kernel

private def box36647_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram249_left.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194))).map Grid.toRows)
private def box36647_12_gram250_run0 : Option (Grid 11) := box36647_12_gram250_run0Rows.map Grid.ofRows
private theorem box36647_12_gram250_run0_eq : (box36647_12_gram249_left.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194)) = box36647_12_gram250_run0 := by decide +kernel

private theorem box36647_12_gram250_run : box36647_12_gram249_left.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194) = box36647_12_gram250_run0 :=
  box36647_12_gram250_run0_eq

def box36647_12_gram250 : Tree 11 := .close 6 0x54626542425142a621a66194
private theorem box36647_12_gram250_checked : box36647_12_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram249_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram250_run (by decide +kernel)

private def box36647_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram249_right.bind (run row36647Orientation.signs 4 0x6154546261526542))).map Grid.toRows)
private def box36647_12_gram251_run0 : Option (Grid 11) := box36647_12_gram251_run0Rows.map Grid.ofRows
private theorem box36647_12_gram251_run0_eq : (box36647_12_gram249_right.bind (run row36647Orientation.signs 4 0x6154546261526542)) = box36647_12_gram251_run0 := by decide +kernel

private theorem box36647_12_gram251_run : box36647_12_gram249_right.bind (run row36647Orientation.signs 4 0x6154546261526542) = box36647_12_gram251_run0 :=
  box36647_12_gram251_run0_eq

def box36647_12_gram251 : Tree 11 := .close 4 0x6154546261526542
private theorem box36647_12_gram251_checked : box36647_12_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram249_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram251_run (by decide +kernel)

def box36647_12_gram249 : Tree 11 := .split 8 0x6152425121a66194915442a69564a451 4 6 (-125243122861796) box36647_12_gram250 box36647_12_gram251
private theorem box36647_12_gram249_checked : box36647_12_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram247_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram249_run box36647_12_gram249_left_eq box36647_12_gram249_right_eq box36647_12_gram250_checked box36647_12_gram251_checked

def box36647_12_gram247 : Tree 11 := .split 0 0x0 4 5 (75534551577465) box36647_12_gram248 box36647_12_gram249
private theorem box36647_12_gram247_checked : box36647_12_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram245_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram247_run box36647_12_gram247_left_eq box36647_12_gram247_right_eq box36647_12_gram248_checked box36647_12_gram249_checked

def box36647_12_gram245 : Tree 11 := .split 2 0x42a69564 5 6 (50680265935300) box36647_12_gram246 box36647_12_gram247
theorem box36647_12_gram245_checked : box36647_12_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram131_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram245_run box36647_12_gram245_left_eq box36647_12_gram245_right_eq box36647_12_gram246_checked box36647_12_gram247_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
