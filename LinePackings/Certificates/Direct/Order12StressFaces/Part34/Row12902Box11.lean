module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12902 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12902_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12902Pattern row12902Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12902_11_start : Option (Grid 12) := box12902_11_startRows.map Grid.ofRows
private theorem box12902_11_start_eq : (some (angleStart row12902Pattern row12902Cuts (208959985835573, 209329421742506))) = box12902_11_start := by decide +kernel

private def box12902_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_11_start.bind (run row12902Orientation.signs 20 0x96a496a8a89484a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3a263a063))).map Grid.toRows)
private def box12902_11_gram0_run0 : Option (Grid 12) := box12902_11_gram0_run0Rows.map Grid.ofRows
private theorem box12902_11_gram0_run0_eq : (box12902_11_start.bind (run row12902Orientation.signs 20 0x96a496a8a89484a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3a263a063)) = box12902_11_gram0_run0 := by decide +kernel

private theorem box12902_11_gram0_run : box12902_11_start.bind (run row12902Orientation.signs 20 0x96a496a8a89484a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3a263a063) = box12902_11_gram0_run0 :=
  box12902_11_gram0_run0_eq

private def box12902_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_11_gram0_run0 0 0 3 9 (121447787214235) false).map Grid.toRows)
private def box12902_11_gram0_left : Option (Grid 12) := box12902_11_gram0_leftRows.map Grid.ofRows
private theorem box12902_11_gram0_left_eq : splitChild? row12902Orientation.signs box12902_11_gram0_run0 0 0 3 9 (121447787214235) false = box12902_11_gram0_left := by decide +kernel

private def box12902_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_11_gram0_run0 0 0 3 9 (121447787214235) true).map Grid.toRows)
private def box12902_11_gram0_right : Option (Grid 12) := box12902_11_gram0_rightRows.map Grid.ofRows
private theorem box12902_11_gram0_right_eq : splitChild? row12902Orientation.signs box12902_11_gram0_run0 0 0 3 9 (121447787214235) true = box12902_11_gram0_right := by decide +kernel

private theorem box12902_11_gram1_run : box12902_11_gram0_left.bind (run row12902Orientation.signs 0 0x0) = box12902_11_gram0_left :=
  run_from_zero row12902Orientation.signs 0 box12902_11_gram0_left

private def box12902_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_11_gram0_left 0 0 3 9 (77555544631059) false).map Grid.toRows)
private def box12902_11_gram1_left : Option (Grid 12) := box12902_11_gram1_leftRows.map Grid.ofRows
private theorem box12902_11_gram1_left_eq : splitChild? row12902Orientation.signs box12902_11_gram0_left 0 0 3 9 (77555544631059) false = box12902_11_gram1_left := by decide +kernel

private def box12902_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_11_gram0_left 0 0 3 9 (77555544631059) true).map Grid.toRows)
private def box12902_11_gram1_right : Option (Grid 12) := box12902_11_gram1_rightRows.map Grid.ofRows
private theorem box12902_11_gram1_right_eq : splitChild? row12902Orientation.signs box12902_11_gram0_left 0 0 3 9 (77555544631059) true = box12902_11_gram1_right := by decide +kernel

private def box12902_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_11_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493))).map Grid.toRows)
private def box12902_11_gram2_run0 : Option (Grid 12) := box12902_11_gram2_run0Rows.map Grid.ofRows
private theorem box12902_11_gram2_run0_eq : (box12902_11_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493)) = box12902_11_gram2_run0 := by decide +kernel

private theorem box12902_11_gram2_run : box12902_11_gram1_left.bind (run row12902Orientation.signs 4 0x439884a6a8948493) = box12902_11_gram2_run0 :=
  box12902_11_gram2_run0_eq

def box12902_11_gram2 : Tree 12 := .close 4 0x439884a6a8948493
private theorem box12902_11_gram2_checked : box12902_11_gram2.checkToFrom row12902Orientation.signs (fun _ => false) box12902_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12902_11_gram2_run (by decide +kernel)

private def box12902_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_11_gram1_right.bind (run row12902Orientation.signs 11 0x42a121303260603290316031326061a343a6a3646398))).map Grid.toRows)
private def box12902_11_gram3_run0 : Option (Grid 12) := box12902_11_gram3_run0Rows.map Grid.ofRows
private theorem box12902_11_gram3_run0_eq : (box12902_11_gram1_right.bind (run row12902Orientation.signs 11 0x42a121303260603290316031326061a343a6a3646398)) = box12902_11_gram3_run0 := by decide +kernel

private theorem box12902_11_gram3_run : box12902_11_gram1_right.bind (run row12902Orientation.signs 11 0x42a121303260603290316031326061a343a6a3646398) = box12902_11_gram3_run0 :=
  box12902_11_gram3_run0_eq

private def box12902_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_11_gram3_run0 0 0 3 4 (63529846243858) false).map Grid.toRows)
private def box12902_11_gram3_left : Option (Grid 12) := box12902_11_gram3_leftRows.map Grid.ofRows
private theorem box12902_11_gram3_left_eq : splitChild? row12902Orientation.signs box12902_11_gram3_run0 0 0 3 4 (63529846243858) false = box12902_11_gram3_left := by decide +kernel

private def box12902_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_11_gram3_run0 0 0 3 4 (63529846243858) true).map Grid.toRows)
private def box12902_11_gram3_right : Option (Grid 12) := box12902_11_gram3_rightRows.map Grid.ofRows
private theorem box12902_11_gram3_right_eq : splitChild? row12902Orientation.signs box12902_11_gram3_run0 0 0 3 4 (63529846243858) true = box12902_11_gram3_right := by decide +kernel

private def box12902_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_11_gram3_left.bind (run row12902Orientation.signs 16 0x31606130639464a360436032406132606130639893a4a394a364964360434031))).map Grid.toRows)
private def box12902_11_gram4_run0 : Option (Grid 12) := box12902_11_gram4_run0Rows.map Grid.ofRows
private theorem box12902_11_gram4_run0_eq : (box12902_11_gram3_left.bind (run row12902Orientation.signs 16 0x31606130639464a360436032406132606130639893a4a394a364964360434031)) = box12902_11_gram4_run0 := by decide +kernel

private theorem box12902_11_gram4_run : box12902_11_gram3_left.bind (run row12902Orientation.signs 16 0x31606130639464a360436032406132606130639893a4a394a364964360434031) = box12902_11_gram4_run0 :=
  box12902_11_gram4_run0_eq

def box12902_11_gram4 : Tree 12 := .close 16 0x31606130639464a360436032406132606130639893a4a394a364964360434031
private theorem box12902_11_gram4_checked : box12902_11_gram4.checkToFrom row12902Orientation.signs (fun _ => false) box12902_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12902_11_gram4_run (by decide +kernel)

private def box12902_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_11_gram3_right.bind (run row12902Orientation.signs 10 0x30949364906464a3964390436043603232414031))).map Grid.toRows)
private def box12902_11_gram5_run0 : Option (Grid 12) := box12902_11_gram5_run0Rows.map Grid.ofRows
private theorem box12902_11_gram5_run0_eq : (box12902_11_gram3_right.bind (run row12902Orientation.signs 10 0x30949364906464a3964390436043603232414031)) = box12902_11_gram5_run0 := by decide +kernel

private theorem box12902_11_gram5_run : box12902_11_gram3_right.bind (run row12902Orientation.signs 10 0x30949364906464a3964390436043603232414031) = box12902_11_gram5_run0 :=
  box12902_11_gram5_run0_eq

def box12902_11_gram5 : Tree 12 := .close 10 0x30949364906464a3964390436043603232414031
private theorem box12902_11_gram5_checked : box12902_11_gram5.checkToFrom row12902Orientation.signs (fun _ => false) box12902_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box12902_11_gram5_run (by decide +kernel)

def box12902_11_gram3 : Tree 12 := .split 11 0x42a121303260603290316031326061a343a6a3646398 3 4 (63529846243858) box12902_11_gram4 box12902_11_gram5
private theorem box12902_11_gram3_checked : box12902_11_gram3.checkToFrom row12902Orientation.signs (fun _ => false) box12902_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12902_11_gram3_run box12902_11_gram3_left_eq box12902_11_gram3_right_eq box12902_11_gram4_checked box12902_11_gram5_checked

def box12902_11_gram1 : Tree 12 := .split 0 0x0 3 9 (77555544631059) box12902_11_gram2 box12902_11_gram3
private theorem box12902_11_gram1_checked : box12902_11_gram1.checkToFrom row12902Orientation.signs (fun _ => false) box12902_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12902_11_gram1_run box12902_11_gram1_left_eq box12902_11_gram1_right_eq box12902_11_gram2_checked box12902_11_gram3_checked

private def box12902_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_11_gram0_right.bind (run row12902Orientation.signs 5 0x84a932606084a8646032))).map Grid.toRows)
private def box12902_11_gram6_run0 : Option (Grid 12) := box12902_11_gram6_run0Rows.map Grid.ofRows
private theorem box12902_11_gram6_run0_eq : (box12902_11_gram0_right.bind (run row12902Orientation.signs 5 0x84a932606084a8646032)) = box12902_11_gram6_run0 := by decide +kernel

private theorem box12902_11_gram6_run : box12902_11_gram0_right.bind (run row12902Orientation.signs 5 0x84a932606084a8646032) = box12902_11_gram6_run0 :=
  box12902_11_gram6_run0_eq

private def box12902_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_11_gram6_run0 0 0 3 9 (165388604478370) false).map Grid.toRows)
private def box12902_11_gram6_left : Option (Grid 12) := box12902_11_gram6_leftRows.map Grid.ofRows
private theorem box12902_11_gram6_left_eq : splitChild? row12902Orientation.signs box12902_11_gram6_run0 0 0 3 9 (165388604478370) false = box12902_11_gram6_left := by decide +kernel

private def box12902_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_11_gram6_run0 0 0 3 9 (165388604478370) true).map Grid.toRows)
private def box12902_11_gram6_right : Option (Grid 12) := box12902_11_gram6_rightRows.map Grid.ofRows
private theorem box12902_11_gram6_right_eq : splitChild? row12902Orientation.signs box12902_11_gram6_run0 0 0 3 9 (165388604478370) true = box12902_11_gram6_right := by decide +kernel

private def box12902_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_11_gram6_left.bind (run row12902Orientation.signs 11 0x61306320631060326031326061306031613063986032))).map Grid.toRows)
private def box12902_11_gram7_run0 : Option (Grid 12) := box12902_11_gram7_run0Rows.map Grid.ofRows
private theorem box12902_11_gram7_run0_eq : (box12902_11_gram6_left.bind (run row12902Orientation.signs 11 0x61306320631060326031326061306031613063986032)) = box12902_11_gram7_run0 := by decide +kernel

private theorem box12902_11_gram7_run : box12902_11_gram6_left.bind (run row12902Orientation.signs 11 0x61306320631060326031326061306031613063986032) = box12902_11_gram7_run0 :=
  box12902_11_gram7_run0_eq

def box12902_11_gram7 : Tree 12 := .close 11 0x61306320631060326031326061306031613063986032
private theorem box12902_11_gram7_checked : box12902_11_gram7.checkToFrom row12902Orientation.signs (fun _ => false) box12902_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12902_11_gram7_run (by decide +kernel)

private def box12902_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_11_gram6_right.bind (run row12902Orientation.signs 32 0x106361727162603276a172a132a1a26172a0a2602140a23072306130213032106398a39721a66184608497a396a364a361a3849381937093a263a2438043603293a143a1a39143914091a0319031326084a96398a397a896a194608496a3917360322130))).map Grid.toRows)
private def box12902_11_gram8_run0 : Option (Grid 12) := box12902_11_gram8_run0Rows.map Grid.ofRows
private theorem box12902_11_gram8_run0_eq : (box12902_11_gram6_right.bind (run row12902Orientation.signs 32 0x106361727162603276a172a132a1a26172a0a2602140a23072306130213032106398a39721a66184608497a396a364a361a3849381937093a263a2438043603293a143a1a39143914091a0319031326084a96398a397a896a194608496a3917360322130)) = box12902_11_gram8_run0 := by decide +kernel

private def box12902_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_11_gram8_run0.bind (run row12902Orientation.signs 18 0x106361727162603276a172a132a1a26172a0a2602140a23072306130213032106398a397))).map Grid.toRows)
private def box12902_11_gram8_run32 : Option (Grid 12) := box12902_11_gram8_run32Rows.map Grid.ofRows
private theorem box12902_11_gram8_run32_eq : (box12902_11_gram8_run0.bind (run row12902Orientation.signs 18 0x106361727162603276a172a132a1a26172a0a2602140a23072306130213032106398a397)) = box12902_11_gram8_run32 := by decide +kernel

private theorem box12902_11_gram8_run : box12902_11_gram6_right.bind (run row12902Orientation.signs 50 0x106361727162603276a172a132a1a26172a0a2602140a23072306130213032106398a39721a66184608497a396a364a361a3849381937093a263a2438043603293a143a1a39143914091a0319031326084a96398a397a896a194608496a3917360322130) = box12902_11_gram8_run32 :=
  run_from_eq row12902Orientation.signs 32 18 0x106361727162603276a172a132a1a26172a0a2602140a23072306130213032106398a39721a66184608497a396a364a361a3849381937093a263a2438043603293a143a1a39143914091a0319031326084a96398a397a896a194608496a3917360322130 box12902_11_gram8_run0_eq (box12902_11_gram8_run32_eq)

def box12902_11_gram8 : Tree 12 := .close 50 0x106361727162603276a172a132a1a26172a0a2602140a23072306130213032106398a39721a66184608497a396a364a361a3849381937093a263a2438043603293a143a1a39143914091a0319031326084a96398a397a896a194608496a3917360322130
private theorem box12902_11_gram8_checked : box12902_11_gram8.checkToFrom row12902Orientation.signs (fun _ => false) box12902_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box12902_11_gram8_run (by decide +kernel)

def box12902_11_gram6 : Tree 12 := .split 5 0x84a932606084a8646032 3 9 (165388604478370) box12902_11_gram7 box12902_11_gram8
private theorem box12902_11_gram6_checked : box12902_11_gram6.checkToFrom row12902Orientation.signs (fun _ => false) box12902_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12902_11_gram6_run box12902_11_gram6_left_eq box12902_11_gram6_right_eq box12902_11_gram7_checked box12902_11_gram8_checked

def box12902_11_gram0 : Tree 12 := .split 20 0x96a496a8a89484a9a894a86484a9a894a86484a9a894a864403184a943a661a4a86464a3a263a063 3 9 (121447787214235) box12902_11_gram1 box12902_11_gram6
private theorem box12902_11_gram0_checked : box12902_11_gram0.checkToFrom row12902Orientation.signs (fun _ => false) box12902_11_start = true :=
  Tree.checkToFrom_split_eq box12902_11_gram0_run box12902_11_gram0_left_eq box12902_11_gram0_right_eq box12902_11_gram1_checked box12902_11_gram6_checked

def box12902_11 : CoherenceTree 12 := .box box12902_11_gram0

theorem box12902_11_checked : box12902_11.withAngles row12902Pattern row12902Orientation.signs row12902Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12902Pattern) (s := row12902Orientation.signs) (cuts := row12902Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12902_11_gram0)
    box12902_11_start_eq box12902_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
