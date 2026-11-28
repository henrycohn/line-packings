module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13257 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13257_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13257Pattern row13257Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box13257_5_start : Option (Grid 12) := box13257_5_startRows.map Grid.ofRows
private theorem box13257_5_start_eq : (some (angleStart row13257Pattern row13257Cuts (206004498580110, 206373934487043))) = box13257_5_start := by decide +kernel

private def box13257_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_start.bind (run row13257Orientation.signs 6 0x84a9a8b986a597b461a4b674))).map Grid.toRows)
private def box13257_5_gram0_run0 : Option (Grid 12) := box13257_5_gram0_run0Rows.map Grid.ofRows
private theorem box13257_5_gram0_run0_eq : (box13257_5_start.bind (run row13257Orientation.signs 6 0x84a9a8b986a597b461a4b674)) = box13257_5_gram0_run0 := by decide +kernel

private theorem box13257_5_gram0_run : box13257_5_start.bind (run row13257Orientation.signs 6 0x84a9a8b986a597b461a4b674) = box13257_5_gram0_run0 :=
  box13257_5_gram0_run0_eq

private def box13257_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram0_run0 0 0 3 4 (113219021286510) false).map Grid.toRows)
private def box13257_5_gram0_left : Option (Grid 12) := box13257_5_gram0_leftRows.map Grid.ofRows
private theorem box13257_5_gram0_left_eq : splitChild? row13257Orientation.signs box13257_5_gram0_run0 0 0 3 4 (113219021286510) false = box13257_5_gram0_left := by decide +kernel

private def box13257_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram0_run0 0 0 3 4 (113219021286510) true).map Grid.toRows)
private def box13257_5_gram0_right : Option (Grid 12) := box13257_5_gram0_rightRows.map Grid.ofRows
private theorem box13257_5_gram0_right_eq : splitChild? row13257Orientation.signs box13257_5_gram0_run0 0 0 3 4 (113219021286510) true = box13257_5_gram0_right := by decide +kernel

private theorem box13257_5_gram1_run : box13257_5_gram0_left.bind (run row13257Orientation.signs 0 0x0) = box13257_5_gram0_left :=
  run_from_zero row13257Orientation.signs 0 box13257_5_gram0_left

private def box13257_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram0_left 0 0 3 9 (113219021286510) false).map Grid.toRows)
private def box13257_5_gram1_left : Option (Grid 12) := box13257_5_gram1_leftRows.map Grid.ofRows
private theorem box13257_5_gram1_left_eq : splitChild? row13257Orientation.signs box13257_5_gram0_left 0 0 3 9 (113219021286510) false = box13257_5_gram1_left := by decide +kernel

private def box13257_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram0_left 0 0 3 9 (113219021286510) true).map Grid.toRows)
private def box13257_5_gram1_right : Option (Grid 12) := box13257_5_gram1_rightRows.map Grid.ofRows
private theorem box13257_5_gram1_right_eq : splitChild? row13257Orientation.signs box13257_5_gram0_left 0 0 3 9 (113219021286510) true = box13257_5_gram1_right := by decide +kernel

private theorem box13257_5_gram2_run : box13257_5_gram1_left.bind (run row13257Orientation.signs 0 0x0) = box13257_5_gram1_left :=
  run_from_zero row13257Orientation.signs 0 box13257_5_gram1_left

private def box13257_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram1_left 0 0 3 4 (66641564686244) false).map Grid.toRows)
private def box13257_5_gram2_left : Option (Grid 12) := box13257_5_gram2_leftRows.map Grid.ofRows
private theorem box13257_5_gram2_left_eq : splitChild? row13257Orientation.signs box13257_5_gram1_left 0 0 3 4 (66641564686244) false = box13257_5_gram2_left := by decide +kernel

private def box13257_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram1_left 0 0 3 4 (66641564686244) true).map Grid.toRows)
private def box13257_5_gram2_right : Option (Grid 12) := box13257_5_gram2_rightRows.map Grid.ofRows
private theorem box13257_5_gram2_right_eq : splitChild? row13257Orientation.signs box13257_5_gram1_left 0 0 3 4 (66641564686244) true = box13257_5_gram2_right := by decide +kernel

private def box13257_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374))).map Grid.toRows)
private def box13257_5_gram3_run0 : Option (Grid 12) := box13257_5_gram3_run0Rows.map Grid.ofRows
private theorem box13257_5_gram3_run0_eq : (box13257_5_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374)) = box13257_5_gram3_run0 := by decide +kernel

private theorem box13257_5_gram3_run : box13257_5_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374) = box13257_5_gram3_run0 :=
  box13257_5_gram3_run0_eq

def box13257_5_gram3 : Tree 12 := .close 9 0x61b4b694b194917461749764617396436374
private theorem box13257_5_gram3_checked : box13257_5_gram3.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box13257_5_gram3_run (by decide +kernel)

private def box13257_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_gram2_right.bind (run row13257Orientation.signs 11 0x607460848674874084a9a89484909043903191434031))).map Grid.toRows)
private def box13257_5_gram4_run0 : Option (Grid 12) := box13257_5_gram4_run0Rows.map Grid.ofRows
private theorem box13257_5_gram4_run0_eq : (box13257_5_gram2_right.bind (run row13257Orientation.signs 11 0x607460848674874084a9a89484909043903191434031)) = box13257_5_gram4_run0 := by decide +kernel

private theorem box13257_5_gram4_run : box13257_5_gram2_right.bind (run row13257Orientation.signs 11 0x607460848674874084a9a89484909043903191434031) = box13257_5_gram4_run0 :=
  box13257_5_gram4_run0_eq

private def box13257_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram4_run0 0 0 3 9 (66641564686244) false).map Grid.toRows)
private def box13257_5_gram4_left : Option (Grid 12) := box13257_5_gram4_leftRows.map Grid.ofRows
private theorem box13257_5_gram4_left_eq : splitChild? row13257Orientation.signs box13257_5_gram4_run0 0 0 3 9 (66641564686244) false = box13257_5_gram4_left := by decide +kernel

private def box13257_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram4_run0 0 0 3 9 (66641564686244) true).map Grid.toRows)
private def box13257_5_gram4_right : Option (Grid 12) := box13257_5_gram4_rightRows.map Grid.ofRows
private theorem box13257_5_gram4_right_eq : splitChild? row13257Orientation.signs box13257_5_gram4_run0 0 0 3 9 (66641564686244) true = box13257_5_gram4_right := by decide +kernel

private def box13257_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_gram4_left.bind (run row13257Orientation.signs 11 0x4076708460848674876480438740864084a9a8948493))).map Grid.toRows)
private def box13257_5_gram5_run0 : Option (Grid 12) := box13257_5_gram5_run0Rows.map Grid.ofRows
private theorem box13257_5_gram5_run0_eq : (box13257_5_gram4_left.bind (run row13257Orientation.signs 11 0x4076708460848674876480438740864084a9a8948493)) = box13257_5_gram5_run0 := by decide +kernel

private theorem box13257_5_gram5_run : box13257_5_gram4_left.bind (run row13257Orientation.signs 11 0x4076708460848674876480438740864084a9a8948493) = box13257_5_gram5_run0 :=
  box13257_5_gram5_run0_eq

def box13257_5_gram5 : Tree 12 := .close 11 0x4076708460848674876480438740864084a9a8948493
private theorem box13257_5_gram5_checked : box13257_5_gram5.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box13257_5_gram5_run (by decide +kernel)

private def box13257_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_gram4_right.bind (run row13257Orientation.signs 19 0x86408630637460748064706486737043634063ba43ba84a9a3b7b397a894a794b394a3949783))).map Grid.toRows)
private def box13257_5_gram6_run0 : Option (Grid 12) := box13257_5_gram6_run0Rows.map Grid.ofRows
private theorem box13257_5_gram6_run0_eq : (box13257_5_gram4_right.bind (run row13257Orientation.signs 19 0x86408630637460748064706486737043634063ba43ba84a9a3b7b397a894a794b394a3949783)) = box13257_5_gram6_run0 := by decide +kernel

private theorem box13257_5_gram6_run : box13257_5_gram4_right.bind (run row13257Orientation.signs 19 0x86408630637460748064706486737043634063ba43ba84a9a3b7b397a894a794b394a3949783) = box13257_5_gram6_run0 :=
  box13257_5_gram6_run0_eq

def box13257_5_gram6 : Tree 12 := .close 19 0x86408630637460748064706486737043634063ba43ba84a9a3b7b397a894a794b394a3949783
private theorem box13257_5_gram6_checked : box13257_5_gram6.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box13257_5_gram6_run (by decide +kernel)

def box13257_5_gram4 : Tree 12 := .split 11 0x607460848674874084a9a89484909043903191434031 3 9 (66641564686244) box13257_5_gram5 box13257_5_gram6
private theorem box13257_5_gram4_checked : box13257_5_gram4.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box13257_5_gram4_run box13257_5_gram4_left_eq box13257_5_gram4_right_eq box13257_5_gram5_checked box13257_5_gram6_checked

def box13257_5_gram2 : Tree 12 := .split 0 0x0 3 4 (66641564686244) box13257_5_gram3 box13257_5_gram4
private theorem box13257_5_gram2_checked : box13257_5_gram2.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box13257_5_gram2_run box13257_5_gram2_left_eq box13257_5_gram2_right_eq box13257_5_gram3_checked box13257_5_gram4_checked

private theorem box13257_5_gram7_run : box13257_5_gram1_right.bind (run row13257Orientation.signs 0 0x0) = box13257_5_gram1_right :=
  run_from_zero row13257Orientation.signs 0 box13257_5_gram1_right

private def box13257_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram1_right 0 0 3 9 (159796477886776) false).map Grid.toRows)
private def box13257_5_gram7_left : Option (Grid 12) := box13257_5_gram7_leftRows.map Grid.ofRows
private theorem box13257_5_gram7_left_eq : splitChild? row13257Orientation.signs box13257_5_gram1_right 0 0 3 9 (159796477886776) false = box13257_5_gram7_left := by decide +kernel

private def box13257_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram1_right 0 0 3 9 (159796477886776) true).map Grid.toRows)
private def box13257_5_gram7_right : Option (Grid 12) := box13257_5_gram7_rightRows.map Grid.ofRows
private theorem box13257_5_gram7_right_eq : splitChild? row13257Orientation.signs box13257_5_gram1_right 0 0 3 9 (159796477886776) true = box13257_5_gram7_right := by decide +kernel

private theorem box13257_5_gram8_run : box13257_5_gram7_left.bind (run row13257Orientation.signs 0 0x0) = box13257_5_gram7_left :=
  run_from_zero row13257Orientation.signs 0 box13257_5_gram7_left

private def box13257_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram7_left 0 0 3 4 (66641564686244) false).map Grid.toRows)
private def box13257_5_gram8_left : Option (Grid 12) := box13257_5_gram8_leftRows.map Grid.ofRows
private theorem box13257_5_gram8_left_eq : splitChild? row13257Orientation.signs box13257_5_gram7_left 0 0 3 4 (66641564686244) false = box13257_5_gram8_left := by decide +kernel

private def box13257_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram7_left 0 0 3 4 (66641564686244) true).map Grid.toRows)
private def box13257_5_gram8_right : Option (Grid 12) := box13257_5_gram8_rightRows.map Grid.ofRows
private theorem box13257_5_gram8_right_eq : splitChild? row13257Orientation.signs box13257_5_gram7_left 0 0 3 4 (66641564686244) true = box13257_5_gram8_right := by decide +kernel

private def box13257_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_gram8_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143))).map Grid.toRows)
private def box13257_5_gram9_run0 : Option (Grid 12) := box13257_5_gram9_run0Rows.map Grid.ofRows
private theorem box13257_5_gram9_run0_eq : (box13257_5_gram8_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143)) = box13257_5_gram9_run0 := by decide +kernel

private theorem box13257_5_gram9_run : box13257_5_gram8_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143) = box13257_5_gram9_run0 :=
  box13257_5_gram9_run0_eq

def box13257_5_gram9 : Tree 12 := .close 7 0x6194967461746173974163749143
private theorem box13257_5_gram9_checked : box13257_5_gram9.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box13257_5_gram9_run (by decide +kernel)

private def box13257_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_gram8_right.bind (run row13257Orientation.signs 8 0x70437084876474838740864084934031))).map Grid.toRows)
private def box13257_5_gram10_run0 : Option (Grid 12) := box13257_5_gram10_run0Rows.map Grid.ofRows
private theorem box13257_5_gram10_run0_eq : (box13257_5_gram8_right.bind (run row13257Orientation.signs 8 0x70437084876474838740864084934031)) = box13257_5_gram10_run0 := by decide +kernel

private theorem box13257_5_gram10_run : box13257_5_gram8_right.bind (run row13257Orientation.signs 8 0x70437084876474838740864084934031) = box13257_5_gram10_run0 :=
  box13257_5_gram10_run0_eq

def box13257_5_gram10 : Tree 12 := .close 8 0x70437084876474838740864084934031
private theorem box13257_5_gram10_checked : box13257_5_gram10.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box13257_5_gram10_run (by decide +kernel)

def box13257_5_gram8 : Tree 12 := .split 0 0x0 3 4 (66641564686244) box13257_5_gram9 box13257_5_gram10
private theorem box13257_5_gram8_checked : box13257_5_gram8.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box13257_5_gram8_run box13257_5_gram8_left_eq box13257_5_gram8_right_eq box13257_5_gram9_checked box13257_5_gram10_checked

private theorem box13257_5_gram11_run : box13257_5_gram7_right.bind (run row13257Orientation.signs 0 0x0) = box13257_5_gram7_right :=
  run_from_zero row13257Orientation.signs 0 box13257_5_gram7_right

private def box13257_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram7_right 0 0 3 4 (66772298818160) false).map Grid.toRows)
private def box13257_5_gram11_left : Option (Grid 12) := box13257_5_gram11_leftRows.map Grid.ofRows
private theorem box13257_5_gram11_left_eq : splitChild? row13257Orientation.signs box13257_5_gram7_right 0 0 3 4 (66772298818160) false = box13257_5_gram11_left := by decide +kernel

private def box13257_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_5_gram7_right 0 0 3 4 (66772298818160) true).map Grid.toRows)
private def box13257_5_gram11_right : Option (Grid 12) := box13257_5_gram11_rightRows.map Grid.ofRows
private theorem box13257_5_gram11_right_eq : splitChild? row13257Orientation.signs box13257_5_gram7_right 0 0 3 4 (66772298818160) true = box13257_5_gram11_right := by decide +kernel

private def box13257_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_gram11_left.bind (run row13257Orientation.signs 8 0x617461a36173a394a19463749143a341))).map Grid.toRows)
private def box13257_5_gram12_run0 : Option (Grid 12) := box13257_5_gram12_run0Rows.map Grid.ofRows
private theorem box13257_5_gram12_run0_eq : (box13257_5_gram11_left.bind (run row13257Orientation.signs 8 0x617461a36173a394a19463749143a341)) = box13257_5_gram12_run0 := by decide +kernel

private theorem box13257_5_gram12_run : box13257_5_gram11_left.bind (run row13257Orientation.signs 8 0x617461a36173a394a19463749143a341) = box13257_5_gram12_run0 :=
  box13257_5_gram12_run0_eq

def box13257_5_gram12 : Tree 12 := .close 8 0x617461a36173a394a19463749143a341
private theorem box13257_5_gram12_checked : box13257_5_gram12.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box13257_5_gram12_run (by decide +kernel)

private def box13257_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_gram11_right.bind (run row13257Orientation.signs 16 0x8064867384738743804384908470637087408640607484939043704390414031))).map Grid.toRows)
private def box13257_5_gram13_run0 : Option (Grid 12) := box13257_5_gram13_run0Rows.map Grid.ofRows
private theorem box13257_5_gram13_run0_eq : (box13257_5_gram11_right.bind (run row13257Orientation.signs 16 0x8064867384738743804384908470637087408640607484939043704390414031)) = box13257_5_gram13_run0 := by decide +kernel

private theorem box13257_5_gram13_run : box13257_5_gram11_right.bind (run row13257Orientation.signs 16 0x8064867384738743804384908470637087408640607484939043704390414031) = box13257_5_gram13_run0 :=
  box13257_5_gram13_run0_eq

def box13257_5_gram13 : Tree 12 := .close 16 0x8064867384738743804384908470637087408640607484939043704390414031
private theorem box13257_5_gram13_checked : box13257_5_gram13.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box13257_5_gram13_run (by decide +kernel)

def box13257_5_gram11 : Tree 12 := .split 0 0x0 3 4 (66772298818160) box13257_5_gram12 box13257_5_gram13
private theorem box13257_5_gram11_checked : box13257_5_gram11.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box13257_5_gram11_run box13257_5_gram11_left_eq box13257_5_gram11_right_eq box13257_5_gram12_checked box13257_5_gram13_checked

def box13257_5_gram7 : Tree 12 := .split 0 0x0 3 9 (159796477886776) box13257_5_gram8 box13257_5_gram11
private theorem box13257_5_gram7_checked : box13257_5_gram7.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box13257_5_gram7_run box13257_5_gram7_left_eq box13257_5_gram7_right_eq box13257_5_gram8_checked box13257_5_gram11_checked

def box13257_5_gram1 : Tree 12 := .split 0 0x0 3 9 (113219021286510) box13257_5_gram2 box13257_5_gram7
private theorem box13257_5_gram1_checked : box13257_5_gram1.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box13257_5_gram1_run box13257_5_gram1_left_eq box13257_5_gram1_right_eq box13257_5_gram2_checked box13257_5_gram7_checked

private def box13257_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_5_gram0_right.bind (run row13257Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13257_5_gram14_run0 : Option (Grid 12) := box13257_5_gram14_run0Rows.map Grid.ofRows
private theorem box13257_5_gram14_run0_eq : (box13257_5_gram0_right.bind (run row13257Orientation.signs 1 0x3041)) = box13257_5_gram14_run0 := by decide +kernel

private theorem box13257_5_gram14_run : box13257_5_gram0_right.bind (run row13257Orientation.signs 1 0x3041) = box13257_5_gram14_run0 :=
  box13257_5_gram14_run0_eq

def box13257_5_gram14 : Tree 12 := .close 1 0x3041
private theorem box13257_5_gram14_checked : box13257_5_gram14.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box13257_5_gram14_run (by decide +kernel)

def box13257_5_gram0 : Tree 12 := .split 6 0x84a9a8b986a597b461a4b674 3 4 (113219021286510) box13257_5_gram1 box13257_5_gram14
private theorem box13257_5_gram0_checked : box13257_5_gram0.checkToFrom row13257Orientation.signs (fun _ => false) box13257_5_start = true :=
  Tree.checkToFrom_split_eq box13257_5_gram0_run box13257_5_gram0_left_eq box13257_5_gram0_right_eq box13257_5_gram1_checked box13257_5_gram14_checked

def box13257_5 : CoherenceTree 12 := .box box13257_5_gram0

theorem box13257_5_checked : box13257_5.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13257Pattern) (s := row13257Orientation.signs) (cuts := row13257Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13257_5_gram0)
    box13257_5_start_eq box13257_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
