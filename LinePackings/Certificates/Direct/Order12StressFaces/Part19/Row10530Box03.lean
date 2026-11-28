module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10530_3_start : Option (Grid 12) := box10530_3_startRows.map Grid.ofRows
private theorem box10530_3_start_eq : (some (angleStart row10530Pattern row10530Cuts (206743370393976, 207112806300908))) = box10530_3_start := by decide +kernel

private def box10530_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_3_start.bind (run row10530Orientation.signs 3 0x603232606032))).map Grid.toRows)
private def box10530_3_gram0_run0 : Option (Grid 12) := box10530_3_gram0_run0Rows.map Grid.ofRows
private theorem box10530_3_gram0_run0_eq : (box10530_3_start.bind (run row10530Orientation.signs 3 0x603232606032)) = box10530_3_gram0_run0 := by decide +kernel

private theorem box10530_3_gram0_run : box10530_3_start.bind (run row10530Orientation.signs 3 0x603232606032) = box10530_3_gram0_run0 :=
  box10530_3_gram0_run0_eq

private def box10530_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_3_gram0_run0 0 0 3 9 (-114671920349500) false).map Grid.toRows)
private def box10530_3_gram0_left : Option (Grid 12) := box10530_3_gram0_leftRows.map Grid.ofRows
private theorem box10530_3_gram0_left_eq : splitChild? row10530Orientation.signs box10530_3_gram0_run0 0 0 3 9 (-114671920349500) false = box10530_3_gram0_left := by decide +kernel

private def box10530_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_3_gram0_run0 0 0 3 9 (-114671920349500) true).map Grid.toRows)
private def box10530_3_gram0_right : Option (Grid 12) := box10530_3_gram0_rightRows.map Grid.ofRows
private theorem box10530_3_gram0_right_eq : splitChild? row10530Orientation.signs box10530_3_gram0_run0 0 0 3 9 (-114671920349500) true = box10530_3_gram0_right := by decide +kernel

private def box10530_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_3_gram0_left.bind (run row10530Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10530_3_gram1_run0 : Option (Grid 12) := box10530_3_gram1_run0Rows.map Grid.ofRows
private theorem box10530_3_gram1_run0_eq : (box10530_3_gram0_left.bind (run row10530Orientation.signs 1 0x6397)) = box10530_3_gram1_run0 := by decide +kernel

private theorem box10530_3_gram1_run : box10530_3_gram0_left.bind (run row10530Orientation.signs 1 0x6397) = box10530_3_gram1_run0 :=
  box10530_3_gram1_run0_eq

def box10530_3_gram1 : Tree 12 := .close 1 0x6397
private theorem box10530_3_gram1_checked : box10530_3_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box10530_3_gram1_run (by decide +kernel)

private def box10530_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_3_gram0_right.bind (run row10530Orientation.signs 21 0x403143104031438043104031438043104031438043104031438043104031438043104031438043104031))).map Grid.toRows)
private def box10530_3_gram2_run0 : Option (Grid 12) := box10530_3_gram2_run0Rows.map Grid.ofRows
private theorem box10530_3_gram2_run0_eq : (box10530_3_gram0_right.bind (run row10530Orientation.signs 21 0x403143104031438043104031438043104031438043104031438043104031438043104031438043104031)) = box10530_3_gram2_run0 := by decide +kernel

private theorem box10530_3_gram2_run : box10530_3_gram0_right.bind (run row10530Orientation.signs 21 0x403143104031438043104031438043104031438043104031438043104031438043104031438043104031) = box10530_3_gram2_run0 :=
  box10530_3_gram2_run0_eq

private def box10530_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_3_gram2_run0 0 0 3 4 (94565615824648) false).map Grid.toRows)
private def box10530_3_gram2_left : Option (Grid 12) := box10530_3_gram2_leftRows.map Grid.ofRows
private theorem box10530_3_gram2_left_eq : splitChild? row10530Orientation.signs box10530_3_gram2_run0 0 0 3 4 (94565615824648) false = box10530_3_gram2_left := by decide +kernel

private def box10530_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_3_gram2_run0 0 0 3 4 (94565615824648) true).map Grid.toRows)
private def box10530_3_gram2_right : Option (Grid 12) := box10530_3_gram2_rightRows.map Grid.ofRows
private theorem box10530_3_gram2_right_eq : splitChild? row10530Orientation.signs box10530_3_gram2_run0 0 0 3 4 (94565615824648) true = box10530_3_gram2_right := by decide +kernel

private def box10530_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_3_gram2_left.bind (run row10530Orientation.signs 32 0x63b8b3766374b67364737463b6437643769143806470617076b863b8b3766184607464b3b67360737063b64376437691403143806470617087407630b38461846084b3746483706381437043604340314380))).map Grid.toRows)
private def box10530_3_gram3_run0 : Option (Grid 12) := box10530_3_gram3_run0Rows.map Grid.ofRows
private theorem box10530_3_gram3_run0_eq : (box10530_3_gram2_left.bind (run row10530Orientation.signs 32 0x63b8b3766374b67364737463b6437643769143806470617076b863b8b3766184607464b3b67360737063b64376437691403143806470617087407630b38461846084b3746483706381437043604340314380)) = box10530_3_gram3_run0 := by decide +kernel

private def box10530_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_3_gram3_run0.bind (run row10530Orientation.signs 9 0x63b8b3766374b67364737463b64376437691))).map Grid.toRows)
private def box10530_3_gram3_run32 : Option (Grid 12) := box10530_3_gram3_run32Rows.map Grid.ofRows
private theorem box10530_3_gram3_run32_eq : (box10530_3_gram3_run0.bind (run row10530Orientation.signs 9 0x63b8b3766374b67364737463b64376437691)) = box10530_3_gram3_run32 := by decide +kernel

private theorem box10530_3_gram3_run : box10530_3_gram2_left.bind (run row10530Orientation.signs 41 0x63b8b3766374b67364737463b6437643769143806470617076b863b8b3766184607464b3b67360737063b64376437691403143806470617087407630b38461846084b3746483706381437043604340314380) = box10530_3_gram3_run32 :=
  run_from_eq row10530Orientation.signs 32 9 0x63b8b3766374b67364737463b6437643769143806470617076b863b8b3766184607464b3b67360737063b64376437691403143806470617087407630b38461846084b3746483706381437043604340314380 box10530_3_gram3_run0_eq (box10530_3_gram3_run32_eq)

def box10530_3_gram3 : Tree 12 := .close 41 0x63b8b3766374b67364737463b6437643769143806470617076b863b8b3766184607464b3b67360737063b64376437691403143806470617087407630b38461846084b3746483706381437043604340314380
private theorem box10530_3_gram3_checked : box10530_3_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box10530_3_gram3_run (by decide +kernel)

private def box10530_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_3_gram2_right.bind (run row10530Orientation.signs 31 0x431040766074764370436032769164806470617074603260431076b8618471838743b64381438043704360434031647087404310704340314310b3744031))).map Grid.toRows)
private def box10530_3_gram4_run0 : Option (Grid 12) := box10530_3_gram4_run0Rows.map Grid.ofRows
private theorem box10530_3_gram4_run0_eq : (box10530_3_gram2_right.bind (run row10530Orientation.signs 31 0x431040766074764370436032769164806470617074603260431076b8618471838743b64381438043704360434031647087404310704340314310b3744031)) = box10530_3_gram4_run0 := by decide +kernel

private theorem box10530_3_gram4_run : box10530_3_gram2_right.bind (run row10530Orientation.signs 31 0x431040766074764370436032769164806470617074603260431076b8618471838743b64381438043704360434031647087404310704340314310b3744031) = box10530_3_gram4_run0 :=
  box10530_3_gram4_run0_eq

def box10530_3_gram4 : Tree 12 := .close 31 0x431040766074764370436032769164806470617074603260431076b8618471838743b64381438043704360434031647087404310704340314310b3744031
private theorem box10530_3_gram4_checked : box10530_3_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box10530_3_gram4_run (by decide +kernel)

def box10530_3_gram2 : Tree 12 := .split 21 0x403143104031438043104031438043104031438043104031438043104031438043104031438043104031 3 4 (94565615824648) box10530_3_gram3 box10530_3_gram4
private theorem box10530_3_gram2_checked : box10530_3_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_3_gram2_run box10530_3_gram2_left_eq box10530_3_gram2_right_eq box10530_3_gram3_checked box10530_3_gram4_checked

def box10530_3_gram0 : Tree 12 := .split 3 0x603232606032 3 9 (-114671920349500) box10530_3_gram1 box10530_3_gram2
private theorem box10530_3_gram0_checked : box10530_3_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_3_start = true :=
  Tree.checkToFrom_split_eq box10530_3_gram0_run box10530_3_gram0_left_eq box10530_3_gram0_right_eq box10530_3_gram1_checked box10530_3_gram2_checked

def box10530_3 : CoherenceTree 12 := .box box10530_3_gram0

theorem box10530_3_checked : box10530_3.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10530_3_gram0)
    box10530_3_start_eq box10530_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
