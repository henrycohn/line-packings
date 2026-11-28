module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.Bounds

/-! # Gram checks for row 11434 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram1_right.bind (run row11434Orientation.signs 1 0x8295))).map Grid.toRows)
private def box11434_14_gram33_run0 : Option (Grid 12) := box11434_14_gram33_run0Rows.map Grid.ofRows
private theorem box11434_14_gram33_run0_eq : (box11434_14_gram1_right.bind (run row11434Orientation.signs 1 0x8295)) = box11434_14_gram33_run0 := by decide +kernel

private theorem box11434_14_gram33_run : box11434_14_gram1_right.bind (run row11434Orientation.signs 1 0x8295) = box11434_14_gram33_run0 :=
  box11434_14_gram33_run0_eq

private def box11434_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram33_run0 0 0 5 6 (70345198297967) false).map Grid.toRows)
private def box11434_14_gram33_left : Option (Grid 12) := box11434_14_gram33_leftRows.map Grid.ofRows
private theorem box11434_14_gram33_left_eq : splitChild? row11434Orientation.signs box11434_14_gram33_run0 0 0 5 6 (70345198297967) false = box11434_14_gram33_left := by decide +kernel

private def box11434_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram33_run0 0 0 5 6 (70345198297967) true).map Grid.toRows)
private def box11434_14_gram33_right : Option (Grid 12) := box11434_14_gram33_rightRows.map Grid.ofRows
private theorem box11434_14_gram33_right_eq : splitChild? row11434Orientation.signs box11434_14_gram33_run0 0 0 5 6 (70345198297967) true = box11434_14_gram33_right := by decide +kernel

private def box11434_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram33_left.bind (run row11434Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box11434_14_gram34_run0 : Option (Grid 12) := box11434_14_gram34_run0Rows.map Grid.ofRows
private theorem box11434_14_gram34_run0_eq : (box11434_14_gram33_left.bind (run row11434Orientation.signs 2 0xa652a265)) = box11434_14_gram34_run0 := by decide +kernel

private theorem box11434_14_gram34_run : box11434_14_gram33_left.bind (run row11434Orientation.signs 2 0xa652a265) = box11434_14_gram34_run0 :=
  box11434_14_gram34_run0_eq

def box11434_14_gram34 : Tree 12 := .close 2 0xa652a265
private theorem box11434_14_gram34_checked : box11434_14_gram34.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram34_run (by decide +kernel)

private def box11434_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram33_right.bind (run row11434Orientation.signs 17 0x97b676b997b676b997b676b997b676b997b676b997b676b997b69372437176b99765))).map Grid.toRows)
private def box11434_14_gram35_run0 : Option (Grid 12) := box11434_14_gram35_run0Rows.map Grid.ofRows
private theorem box11434_14_gram35_run0_eq : (box11434_14_gram33_right.bind (run row11434Orientation.signs 17 0x97b676b997b676b997b676b997b676b997b676b997b676b997b69372437176b99765)) = box11434_14_gram35_run0 := by decide +kernel

private theorem box11434_14_gram35_run : box11434_14_gram33_right.bind (run row11434Orientation.signs 17 0x97b676b997b676b997b676b997b676b997b676b997b676b997b69372437176b99765) = box11434_14_gram35_run0 :=
  box11434_14_gram35_run0_eq

private def box11434_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram35_run0 0 0 5 9 (123852795118718) false).map Grid.toRows)
private def box11434_14_gram35_left : Option (Grid 12) := box11434_14_gram35_leftRows.map Grid.ofRows
private theorem box11434_14_gram35_left_eq : splitChild? row11434Orientation.signs box11434_14_gram35_run0 0 0 5 9 (123852795118718) false = box11434_14_gram35_left := by decide +kernel

private def box11434_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram35_run0 0 0 5 9 (123852795118718) true).map Grid.toRows)
private def box11434_14_gram35_right : Option (Grid 12) := box11434_14_gram35_rightRows.map Grid.ofRows
private theorem box11434_14_gram35_right_eq : splitChild? row11434Orientation.signs box11434_14_gram35_run0 0 0 5 9 (123852795118718) true = box11434_14_gram35_right := by decide +kernel

private def box11434_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram35_left.bind (run row11434Orientation.signs 32 0x76b997b642754031432076b997b6749542754031432076b997b6749542754031432076b997b6749542754031432076b94031432097b6749542754031432076b997b6749542754031432076b997b6749542754031432076b997b674954031432076b997b642754031213076b974953295))).map Grid.toRows)
private def box11434_14_gram36_run0 : Option (Grid 12) := box11434_14_gram36_run0Rows.map Grid.ofRows
private theorem box11434_14_gram36_run0_eq : (box11434_14_gram35_left.bind (run row11434Orientation.signs 32 0x76b997b642754031432076b997b6749542754031432076b997b6749542754031432076b997b6749542754031432076b94031432097b6749542754031432076b997b6749542754031432076b997b6749542754031432076b997b674954031432076b997b642754031213076b974953295)) = box11434_14_gram36_run0 := by decide +kernel

private def box11434_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram36_run0.bind (run row11434Orientation.signs 24 0x76b997b642754031432076b997b6749542754031432076b997b6749542754031432076b997b6749542754031432076b9))).map Grid.toRows)
private def box11434_14_gram36_run32 : Option (Grid 12) := box11434_14_gram36_run32Rows.map Grid.ofRows
private theorem box11434_14_gram36_run32_eq : (box11434_14_gram36_run0.bind (run row11434Orientation.signs 24 0x76b997b642754031432076b997b6749542754031432076b997b6749542754031432076b997b6749542754031432076b9)) = box11434_14_gram36_run32 := by decide +kernel

private theorem box11434_14_gram36_run : box11434_14_gram35_left.bind (run row11434Orientation.signs 56 0x76b997b642754031432076b997b6749542754031432076b997b6749542754031432076b997b6749542754031432076b94031432097b6749542754031432076b997b6749542754031432076b997b6749542754031432076b997b674954031432076b997b642754031213076b974953295) = box11434_14_gram36_run32 :=
  run_from_eq row11434Orientation.signs 32 24 0x76b997b642754031432076b997b6749542754031432076b997b6749542754031432076b997b6749542754031432076b94031432097b6749542754031432076b997b6749542754031432076b997b6749542754031432076b997b674954031432076b997b642754031213076b974953295 box11434_14_gram36_run0_eq (box11434_14_gram36_run32_eq)

private def box11434_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram36_run32 0 0 5 6 (90549322799230) false).map Grid.toRows)
private def box11434_14_gram36_left : Option (Grid 12) := box11434_14_gram36_leftRows.map Grid.ofRows
private theorem box11434_14_gram36_left_eq : splitChild? row11434Orientation.signs box11434_14_gram36_run32 0 0 5 6 (90549322799230) false = box11434_14_gram36_left := by decide +kernel

private def box11434_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram36_run32 0 0 5 6 (90549322799230) true).map Grid.toRows)
private def box11434_14_gram36_right : Option (Grid 12) := box11434_14_gram36_rightRows.map Grid.ofRows
private theorem box11434_14_gram36_right_eq : splitChild? row11434Orientation.signs box11434_14_gram36_run32 0 0 5 6 (90549322799230) true = box11434_14_gram36_right := by decide +kernel

private def box11434_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram36_left.bind (run row11434Orientation.signs 32 0x815385925392539192319321213032102198917551949154518381529132932121303210219853945194915451838152913232412130432053945194518391323241403121304320859253928172324140312130432082ba92b68796b27632414031432076b9b2a997b6ba96a965a265426540314320))).map Grid.toRows)
private def box11434_14_gram37_run0 : Option (Grid 12) := box11434_14_gram37_run0Rows.map Grid.ofRows
private theorem box11434_14_gram37_run0_eq : (box11434_14_gram36_left.bind (run row11434Orientation.signs 32 0x815385925392539192319321213032102198917551949154518381529132932121303210219853945194915451838152913232412130432053945194518391323241403121304320859253928172324140312130432082ba92b68796b27632414031432076b9b2a997b6ba96a965a265426540314320)) = box11434_14_gram37_run0 := by decide +kernel

private def box11434_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram37_run0.bind (run row11434Orientation.signs 27 0x815385925392539192319321213032102198917551949154518381529132932121303210219853945194915451838152913232412130))).map Grid.toRows)
private def box11434_14_gram37_run32 : Option (Grid 12) := box11434_14_gram37_run32Rows.map Grid.ofRows
private theorem box11434_14_gram37_run32_eq : (box11434_14_gram37_run0.bind (run row11434Orientation.signs 27 0x815385925392539192319321213032102198917551949154518381529132932121303210219853945194915451838152913232412130)) = box11434_14_gram37_run32 := by decide +kernel

private theorem box11434_14_gram37_run : box11434_14_gram36_left.bind (run row11434Orientation.signs 59 0x815385925392539192319321213032102198917551949154518381529132932121303210219853945194915451838152913232412130432053945194518391323241403121304320859253928172324140312130432082ba92b68796b27632414031432076b9b2a997b6ba96a965a265426540314320) = box11434_14_gram37_run32 :=
  run_from_eq row11434Orientation.signs 32 27 0x815385925392539192319321213032102198917551949154518381529132932121303210219853945194915451838152913232412130432053945194518391323241403121304320859253928172324140312130432082ba92b68796b27632414031432076b9b2a997b6ba96a965a265426540314320 box11434_14_gram37_run0_eq (box11434_14_gram37_run32_eq)

def box11434_14_gram37 : Tree 12 := .close 59 0x815385925392539192319321213032102198917551949154518381529132932121303210219853945194915451838152913232412130432053945194518391323241403121304320859253928172324140312130432082ba92b68796b27632414031432076b9b2a997b6ba96a965a265426540314320
private theorem box11434_14_gram37_checked : box11434_14_gram37.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram37_run (by decide +kernel)

private def box11434_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram36_right.bind (run row11434Orientation.signs 3 0x97b676959765))).map Grid.toRows)
private def box11434_14_gram38_run0 : Option (Grid 12) := box11434_14_gram38_run0Rows.map Grid.ofRows
private theorem box11434_14_gram38_run0_eq : (box11434_14_gram36_right.bind (run row11434Orientation.signs 3 0x97b676959765)) = box11434_14_gram38_run0 := by decide +kernel

private theorem box11434_14_gram38_run : box11434_14_gram36_right.bind (run row11434Orientation.signs 3 0x97b676959765) = box11434_14_gram38_run0 :=
  box11434_14_gram38_run0_eq

def box11434_14_gram38 : Tree 12 := .close 3 0x97b676959765
private theorem box11434_14_gram38_checked : box11434_14_gram38.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram38_run (by decide +kernel)

def box11434_14_gram36 : Tree 12 := .split 56 0x76b997b642754031432076b997b6749542754031432076b997b6749542754031432076b997b6749542754031432076b94031432097b6749542754031432076b997b6749542754031432076b997b6749542754031432076b997b674954031432076b997b642754031213076b974953295 5 6 (90549322799230) box11434_14_gram37 box11434_14_gram38
private theorem box11434_14_gram36_checked : box11434_14_gram36.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram36_run box11434_14_gram36_left_eq box11434_14_gram36_right_eq box11434_14_gram37_checked box11434_14_gram38_checked

private def box11434_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram35_right.bind (run row11434Orientation.signs 1 0x9765))).map Grid.toRows)
private def box11434_14_gram39_run0 : Option (Grid 12) := box11434_14_gram39_run0Rows.map Grid.ofRows
private theorem box11434_14_gram39_run0_eq : (box11434_14_gram35_right.bind (run row11434Orientation.signs 1 0x9765)) = box11434_14_gram39_run0 := by decide +kernel

private theorem box11434_14_gram39_run : box11434_14_gram35_right.bind (run row11434Orientation.signs 1 0x9765) = box11434_14_gram39_run0 :=
  box11434_14_gram39_run0_eq

def box11434_14_gram39 : Tree 12 := .close 1 0x9765
private theorem box11434_14_gram39_checked : box11434_14_gram39.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram39_run (by decide +kernel)

def box11434_14_gram35 : Tree 12 := .split 17 0x97b676b997b676b997b676b997b676b997b676b997b676b997b69372437176b99765 5 9 (123852795118718) box11434_14_gram36 box11434_14_gram39
private theorem box11434_14_gram35_checked : box11434_14_gram35.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram35_run box11434_14_gram35_left_eq box11434_14_gram35_right_eq box11434_14_gram36_checked box11434_14_gram39_checked

def box11434_14_gram33 : Tree 12 := .split 1 0x8295 5 6 (70345198297967) box11434_14_gram34 box11434_14_gram35
theorem box11434_14_gram33_checked : box11434_14_gram33.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram33_run box11434_14_gram33_left_eq box11434_14_gram33_right_eq box11434_14_gram34_checked box11434_14_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
