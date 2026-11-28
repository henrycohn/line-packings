module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.Bounds

/-! # Gram checks for row 11434 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram1_right.bind (run row11434Orientation.signs 1 0x5392))).map Grid.toRows)
private def box11434_11_gram33_run0 : Option (Grid 12) := box11434_11_gram33_run0Rows.map Grid.ofRows
private theorem box11434_11_gram33_run0_eq : (box11434_11_gram1_right.bind (run row11434Orientation.signs 1 0x5392)) = box11434_11_gram33_run0 := by decide +kernel

private theorem box11434_11_gram33_run : box11434_11_gram1_right.bind (run row11434Orientation.signs 1 0x5392) = box11434_11_gram33_run0 :=
  box11434_11_gram33_run0_eq

private def box11434_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram33_run0 0 0 5 6 (69331178219794) false).map Grid.toRows)
private def box11434_11_gram33_left : Option (Grid 12) := box11434_11_gram33_leftRows.map Grid.ofRows
private theorem box11434_11_gram33_left_eq : splitChild? row11434Orientation.signs box11434_11_gram33_run0 0 0 5 6 (69331178219794) false = box11434_11_gram33_left := by decide +kernel

private def box11434_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram33_run0 0 0 5 6 (69331178219794) true).map Grid.toRows)
private def box11434_11_gram33_right : Option (Grid 12) := box11434_11_gram33_rightRows.map Grid.ofRows
private theorem box11434_11_gram33_right_eq : splitChild? row11434Orientation.signs box11434_11_gram33_run0 0 0 5 6 (69331178219794) true = box11434_11_gram33_right := by decide +kernel

private def box11434_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram33_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box11434_11_gram34_run0 : Option (Grid 12) := box11434_11_gram34_run0Rows.map Grid.ofRows
private theorem box11434_11_gram34_run0_eq : (box11434_11_gram33_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265)) = box11434_11_gram34_run0 := by decide +kernel

private theorem box11434_11_gram34_run : box11434_11_gram33_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265) = box11434_11_gram34_run0 :=
  box11434_11_gram34_run0_eq

def box11434_11_gram34 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box11434_11_gram34_checked : box11434_11_gram34.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram34_run (by decide +kernel)

private def box11434_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram33_right.bind (run row11434Orientation.signs 19 0x97b676b997b6327076b997b676b997b676b997b676b997b670838792937276b982a686959765))).map Grid.toRows)
private def box11434_11_gram35_run0 : Option (Grid 12) := box11434_11_gram35_run0Rows.map Grid.ofRows
private theorem box11434_11_gram35_run0_eq : (box11434_11_gram33_right.bind (run row11434Orientation.signs 19 0x97b676b997b6327076b997b676b997b676b997b676b997b670838792937276b982a686959765)) = box11434_11_gram35_run0 := by decide +kernel

private theorem box11434_11_gram35_run : box11434_11_gram33_right.bind (run row11434Orientation.signs 19 0x97b676b997b6327076b997b676b997b676b997b676b997b670838792937276b982a686959765) = box11434_11_gram35_run0 :=
  box11434_11_gram35_run0_eq

private def box11434_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram35_run0 0 0 5 9 (127719963899306) false).map Grid.toRows)
private def box11434_11_gram35_left : Option (Grid 12) := box11434_11_gram35_leftRows.map Grid.ofRows
private theorem box11434_11_gram35_left_eq : splitChild? row11434Orientation.signs box11434_11_gram35_run0 0 0 5 9 (127719963899306) false = box11434_11_gram35_left := by decide +kernel

private def box11434_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram35_run0 0 0 5 9 (127719963899306) true).map Grid.toRows)
private def box11434_11_gram35_right : Option (Grid 12) := box11434_11_gram35_rightRows.map Grid.ofRows
private theorem box11434_11_gram35_right_eq : splitChild? row11434Orientation.signs box11434_11_gram35_run0 0 0 5 9 (127719963899306) true = box11434_11_gram35_right := by decide +kernel

private theorem box11434_11_gram36_run : box11434_11_gram35_left.bind (run row11434Orientation.signs 0 0x0) = box11434_11_gram35_left :=
  run_from_zero row11434Orientation.signs 0 box11434_11_gram35_left

private def box11434_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram35_left 0 0 5 6 (91248782127142) false).map Grid.toRows)
private def box11434_11_gram36_left : Option (Grid 12) := box11434_11_gram36_leftRows.map Grid.ofRows
private theorem box11434_11_gram36_left_eq : splitChild? row11434Orientation.signs box11434_11_gram35_left 0 0 5 6 (91248782127142) false = box11434_11_gram36_left := by decide +kernel

private def box11434_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram35_left 0 0 5 6 (91248782127142) true).map Grid.toRows)
private def box11434_11_gram36_right : Option (Grid 12) := box11434_11_gram36_rightRows.map Grid.ofRows
private theorem box11434_11_gram36_right_eq : splitChild? row11434Orientation.signs box11434_11_gram35_left 0 0 5 6 (91248782127142) true = box11434_11_gram36_right := by decide +kernel

private def box11434_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram36_left.bind (run row11434Orientation.signs 21 0x403143204031432040314320403143204275403197b69172817282ba76b997b6b276749576b97465a265))).map Grid.toRows)
private def box11434_11_gram37_run0 : Option (Grid 12) := box11434_11_gram37_run0Rows.map Grid.ofRows
private theorem box11434_11_gram37_run0_eq : (box11434_11_gram36_left.bind (run row11434Orientation.signs 21 0x403143204031432040314320403143204275403197b69172817282ba76b997b6b276749576b97465a265)) = box11434_11_gram37_run0 := by decide +kernel

private theorem box11434_11_gram37_run : box11434_11_gram36_left.bind (run row11434Orientation.signs 21 0x403143204031432040314320403143204275403197b69172817282ba76b997b6b276749576b97465a265) = box11434_11_gram37_run0 :=
  box11434_11_gram37_run0_eq

private def box11434_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram37_run0 0 0 5 9 (113847142751995) false).map Grid.toRows)
private def box11434_11_gram37_left : Option (Grid 12) := box11434_11_gram37_leftRows.map Grid.ofRows
private theorem box11434_11_gram37_left_eq : splitChild? row11434Orientation.signs box11434_11_gram37_run0 0 0 5 9 (113847142751995) false = box11434_11_gram37_left := by decide +kernel

private def box11434_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram37_run0 0 0 5 9 (113847142751995) true).map Grid.toRows)
private def box11434_11_gram37_right : Option (Grid 12) := box11434_11_gram37_rightRows.map Grid.ofRows
private theorem box11434_11_gram37_right_eq : splitChild? row11434Orientation.signs box11434_11_gram37_run0 0 0 5 9 (113847142751995) true = box11434_11_gram37_right := by decide +kernel

private def box11434_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram37_left.bind (run row11434Orientation.signs 32 0x705150417031719451949174915451837032975132102185917553947194519491545183432091755394519451834031432091755394519451838152403143209175539451949132324140312130432032414031213043203241403121304320426585923241403121304320749582954295329540314320))).map Grid.toRows)
private def box11434_11_gram38_run0 : Option (Grid 12) := box11434_11_gram38_run0Rows.map Grid.ofRows
private theorem box11434_11_gram38_run0_eq : (box11434_11_gram37_left.bind (run row11434Orientation.signs 32 0x705150417031719451949174915451837032975132102185917553947194519491545183432091755394519451834031432091755394519451838152403143209175539451949132324140312130432032414031213043203241403121304320426585923241403121304320749582954295329540314320)) = box11434_11_gram38_run0 := by decide +kernel

private def box11434_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram38_run0.bind (run row11434Orientation.signs 28 0x7051504170317194519491749154518370329751321021859175539471945194915451834320917553945194518340314320917553945194))).map Grid.toRows)
private def box11434_11_gram38_run32 : Option (Grid 12) := box11434_11_gram38_run32Rows.map Grid.ofRows
private theorem box11434_11_gram38_run32_eq : (box11434_11_gram38_run0.bind (run row11434Orientation.signs 28 0x7051504170317194519491749154518370329751321021859175539471945194915451834320917553945194518340314320917553945194)) = box11434_11_gram38_run32 := by decide +kernel

private theorem box11434_11_gram38_run : box11434_11_gram37_left.bind (run row11434Orientation.signs 60 0x705150417031719451949174915451837032975132102185917553947194519491545183432091755394519451834031432091755394519451838152403143209175539451949132324140312130432032414031213043203241403121304320426585923241403121304320749582954295329540314320) = box11434_11_gram38_run32 :=
  run_from_eq row11434Orientation.signs 32 28 0x705150417031719451949174915451837032975132102185917553947194519491545183432091755394519451834031432091755394519451838152403143209175539451949132324140312130432032414031213043203241403121304320426585923241403121304320749582954295329540314320 box11434_11_gram38_run0_eq (box11434_11_gram38_run32_eq)

def box11434_11_gram38 : Tree 12 := .close 60 0x705150417031719451949174915451837032975132102185917553947194519491545183432091755394519451834031432091755394519451838152403143209175539451949132324140312130432032414031213043203241403121304320426585923241403121304320749582954295329540314320
private theorem box11434_11_gram38_checked : box11434_11_gram38.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram38_run (by decide +kernel)

private def box11434_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram37_right.bind (run row11434Orientation.signs 10 0x932121303210219797b676959154518385925392))).map Grid.toRows)
private def box11434_11_gram39_run0 : Option (Grid 12) := box11434_11_gram39_run0Rows.map Grid.ofRows
private theorem box11434_11_gram39_run0_eq : (box11434_11_gram37_right.bind (run row11434Orientation.signs 10 0x932121303210219797b676959154518385925392)) = box11434_11_gram39_run0 := by decide +kernel

private theorem box11434_11_gram39_run : box11434_11_gram37_right.bind (run row11434Orientation.signs 10 0x932121303210219797b676959154518385925392) = box11434_11_gram39_run0 :=
  box11434_11_gram39_run0_eq

def box11434_11_gram39 : Tree 12 := .close 10 0x932121303210219797b676959154518385925392
private theorem box11434_11_gram39_checked : box11434_11_gram39.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram39_run (by decide +kernel)

def box11434_11_gram37 : Tree 12 := .split 21 0x403143204031432040314320403143204275403197b69172817282ba76b997b6b276749576b97465a265 5 9 (113847142751995) box11434_11_gram38 box11434_11_gram39
private theorem box11434_11_gram37_checked : box11434_11_gram37.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram37_run box11434_11_gram37_left_eq box11434_11_gram37_right_eq box11434_11_gram38_checked box11434_11_gram39_checked

private def box11434_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram36_right.bind (run row11434Orientation.signs 3 0x96b776959765))).map Grid.toRows)
private def box11434_11_gram40_run0 : Option (Grid 12) := box11434_11_gram40_run0Rows.map Grid.ofRows
private theorem box11434_11_gram40_run0_eq : (box11434_11_gram36_right.bind (run row11434Orientation.signs 3 0x96b776959765)) = box11434_11_gram40_run0 := by decide +kernel

private theorem box11434_11_gram40_run : box11434_11_gram36_right.bind (run row11434Orientation.signs 3 0x96b776959765) = box11434_11_gram40_run0 :=
  box11434_11_gram40_run0_eq

def box11434_11_gram40 : Tree 12 := .close 3 0x96b776959765
private theorem box11434_11_gram40_checked : box11434_11_gram40.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram40_run (by decide +kernel)

def box11434_11_gram36 : Tree 12 := .split 0 0x0 5 6 (91248782127142) box11434_11_gram37 box11434_11_gram40
private theorem box11434_11_gram36_checked : box11434_11_gram36.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram36_run box11434_11_gram36_left_eq box11434_11_gram36_right_eq box11434_11_gram37_checked box11434_11_gram40_checked

private def box11434_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram35_right.bind (run row11434Orientation.signs 11 0x91759765519491545183859253929582917281722130))).map Grid.toRows)
private def box11434_11_gram41_run0 : Option (Grid 12) := box11434_11_gram41_run0Rows.map Grid.ofRows
private theorem box11434_11_gram41_run0_eq : (box11434_11_gram35_right.bind (run row11434Orientation.signs 11 0x91759765519491545183859253929582917281722130)) = box11434_11_gram41_run0 := by decide +kernel

private theorem box11434_11_gram41_run : box11434_11_gram35_right.bind (run row11434Orientation.signs 11 0x91759765519491545183859253929582917281722130) = box11434_11_gram41_run0 :=
  box11434_11_gram41_run0_eq

def box11434_11_gram41 : Tree 12 := .close 11 0x91759765519491545183859253929582917281722130
private theorem box11434_11_gram41_checked : box11434_11_gram41.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram41_run (by decide +kernel)

def box11434_11_gram35 : Tree 12 := .split 19 0x97b676b997b6327076b997b676b997b676b997b676b997b670838792937276b982a686959765 5 9 (127719963899306) box11434_11_gram36 box11434_11_gram41
private theorem box11434_11_gram35_checked : box11434_11_gram35.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram35_run box11434_11_gram35_left_eq box11434_11_gram35_right_eq box11434_11_gram36_checked box11434_11_gram41_checked

def box11434_11_gram33 : Tree 12 := .split 1 0x5392 5 6 (69331178219794) box11434_11_gram34 box11434_11_gram35
theorem box11434_11_gram33_checked : box11434_11_gram33.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram33_run box11434_11_gram33_left_eq box11434_11_gram33_right_eq box11434_11_gram34_checked box11434_11_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
