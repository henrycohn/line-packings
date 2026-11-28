module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box10530_2_start : Option (Grid 12) := box10530_2_startRows.map Grid.ofRows
private theorem box10530_2_start_eq : (some (angleStart row10530Pattern row10530Cuts (206004498580110, 206743370393976))) = box10530_2_start := by decide +kernel

private theorem box10530_2_gram0_run : box10530_2_start.bind (run row10530Orientation.signs 0 0x0) = box10530_2_start :=
  run_from_zero row10530Orientation.signs 0 box10530_2_start

private def box10530_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_2_start 0 0 3 9 (-113403739239977) false).map Grid.toRows)
private def box10530_2_gram0_left : Option (Grid 12) := box10530_2_gram0_leftRows.map Grid.ofRows
private theorem box10530_2_gram0_left_eq : splitChild? row10530Orientation.signs box10530_2_start 0 0 3 9 (-113403739239977) false = box10530_2_gram0_left := by decide +kernel

private def box10530_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_2_start 0 0 3 9 (-113403739239977) true).map Grid.toRows)
private def box10530_2_gram0_right : Option (Grid 12) := box10530_2_gram0_rightRows.map Grid.ofRows
private theorem box10530_2_gram0_right_eq : splitChild? row10530Orientation.signs box10530_2_start 0 0 3 9 (-113403739239977) true = box10530_2_gram0_right := by decide +kernel

private def box10530_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_2_gram0_left.bind (run row10530Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10530_2_gram1_run0 : Option (Grid 12) := box10530_2_gram1_run0Rows.map Grid.ofRows
private theorem box10530_2_gram1_run0_eq : (box10530_2_gram0_left.bind (run row10530Orientation.signs 1 0x6397)) = box10530_2_gram1_run0 := by decide +kernel

private theorem box10530_2_gram1_run : box10530_2_gram0_left.bind (run row10530Orientation.signs 1 0x6397) = box10530_2_gram1_run0 :=
  box10530_2_gram1_run0_eq

def box10530_2_gram1 : Tree 12 := .close 1 0x6397
private theorem box10530_2_gram1_checked : box10530_2_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box10530_2_gram1_run (by decide +kernel)

private def box10530_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_2_gram0_right.bind (run row10530Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438076934031))).map Grid.toRows)
private def box10530_2_gram2_run0 : Option (Grid 12) := box10530_2_gram2_run0Rows.map Grid.ofRows
private theorem box10530_2_gram2_run0_eq : (box10530_2_gram0_right.bind (run row10530Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438076934031)) = box10530_2_gram2_run0 := by decide +kernel

private theorem box10530_2_gram2_run : box10530_2_gram0_right.bind (run row10530Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438076934031) = box10530_2_gram2_run0 :=
  box10530_2_gram2_run0_eq

private def box10530_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_2_gram2_run0 0 0 3 4 (95747779273459) false).map Grid.toRows)
private def box10530_2_gram2_left : Option (Grid 12) := box10530_2_gram2_leftRows.map Grid.ofRows
private theorem box10530_2_gram2_left_eq : splitChild? row10530Orientation.signs box10530_2_gram2_run0 0 0 3 4 (95747779273459) false = box10530_2_gram2_left := by decide +kernel

private def box10530_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_2_gram2_run0 0 0 3 4 (95747779273459) true).map Grid.toRows)
private def box10530_2_gram2_right : Option (Grid 12) := box10530_2_gram2_rightRows.map Grid.ofRows
private theorem box10530_2_gram2_right_eq : splitChild? row10530Orientation.signs box10530_2_gram2_run0 0 0 3 4 (95747779273459) true = box10530_2_gram2_right := by decide +kernel

private def box10530_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_2_gram2_left.bind (run row10530Orientation.signs 32 0xb386b3766374b67364737463b643764376916470617063b8b3766174607464b3b6737063b64376437043603276914380326063b8b37670b46184608464b3b673b64376438143b043603240314380b37664b3b673b073b6437643403143b8b384b3746483))).map Grid.toRows)
private def box10530_2_gram3_run0 : Option (Grid 12) := box10530_2_gram3_run0Rows.map Grid.ofRows
private theorem box10530_2_gram3_run0_eq : (box10530_2_gram2_left.bind (run row10530Orientation.signs 32 0xb386b3766374b67364737463b643764376916470617063b8b3766174607464b3b6737063b64376437043603276914380326063b8b37670b46184608464b3b673b64376438143b043603240314380b37664b3b673b073b6437643403143b8b384b3746483)) = box10530_2_gram3_run0 := by decide +kernel

private def box10530_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_2_gram3_run0.bind (run row10530Orientation.signs 18 0xb386b3766374b67364737463b643764376916470617063b8b3766174607464b3b6737063))).map Grid.toRows)
private def box10530_2_gram3_run32 : Option (Grid 12) := box10530_2_gram3_run32Rows.map Grid.ofRows
private theorem box10530_2_gram3_run32_eq : (box10530_2_gram3_run0.bind (run row10530Orientation.signs 18 0xb386b3766374b67364737463b643764376916470617063b8b3766174607464b3b6737063)) = box10530_2_gram3_run32 := by decide +kernel

private theorem box10530_2_gram3_run : box10530_2_gram2_left.bind (run row10530Orientation.signs 50 0xb386b3766374b67364737463b643764376916470617063b8b3766174607464b3b6737063b64376437043603276914380326063b8b37670b46184608464b3b673b64376438143b043603240314380b37664b3b673b073b6437643403143b8b384b3746483) = box10530_2_gram3_run32 :=
  run_from_eq row10530Orientation.signs 32 18 0xb386b3766374b67364737463b643764376916470617063b8b3766174607464b3b6737063b64376437043603276914380326063b8b37670b46184608464b3b673b64376438143b043603240314380b37664b3b673b073b6437643403143b8b384b3746483 box10530_2_gram3_run0_eq (box10530_2_gram3_run32_eq)

def box10530_2_gram3 : Tree 12 := .close 50 0xb386b3766374b67364737463b643764376916470617063b8b3766174607464b3b6737063b64376437043603276914380326063b8b37670b46184608464b3b673b64376438143b043603240314380b37664b3b673b073b6437643403143b8b384b3746483
private theorem box10530_2_gram3_checked : box10530_2_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box10530_2_gram3_run (by decide +kernel)

private def box10530_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_2_gram2_right.bind (run row10530Orientation.signs 32 0x216021303210217661746074718374637263874376438143704360327691403164806470617032602130431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310649340314310))).map Grid.toRows)
private def box10530_2_gram4_run0 : Option (Grid 12) := box10530_2_gram4_run0Rows.map Grid.ofRows
private theorem box10530_2_gram4_run0_eq : (box10530_2_gram2_right.bind (run row10530Orientation.signs 32 0x216021303210217661746074718374637263874376438143704360327691403164806470617032602130431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310649340314310)) = box10530_2_gram4_run0 := by decide +kernel

private def box10530_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_2_gram4_run0.bind (run row10530Orientation.signs 14 0x21602130321021766174607471837463726387437643814370436032))).map Grid.toRows)
private def box10530_2_gram4_run32 : Option (Grid 12) := box10530_2_gram4_run32Rows.map Grid.ofRows
private theorem box10530_2_gram4_run32_eq : (box10530_2_gram4_run0.bind (run row10530Orientation.signs 14 0x21602130321021766174607471837463726387437643814370436032)) = box10530_2_gram4_run32 := by decide +kernel

private theorem box10530_2_gram4_run : box10530_2_gram2_right.bind (run row10530Orientation.signs 46 0x216021303210217661746074718374637263874376438143704360327691403164806470617032602130431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310649340314310) = box10530_2_gram4_run32 :=
  run_from_eq row10530Orientation.signs 32 14 0x216021303210217661746074718374637263874376438143704360327691403164806470617032602130431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310649340314310 box10530_2_gram4_run0_eq (box10530_2_gram4_run32_eq)

def box10530_2_gram4 : Tree 12 := .close 46 0x216021303210217661746074718374637263874376438143704360327691403164806470617032602130431076b86184608471838743b643814380437043603240316470326087404310704360436032403132604310649340314310
private theorem box10530_2_gram4_checked : box10530_2_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box10530_2_gram4_run (by decide +kernel)

def box10530_2_gram2 : Tree 12 := .split 16 0x4031438043104031438043104031438043104031438043104031438076934031 3 4 (95747779273459) box10530_2_gram3 box10530_2_gram4
private theorem box10530_2_gram2_checked : box10530_2_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_2_gram2_run box10530_2_gram2_left_eq box10530_2_gram2_right_eq box10530_2_gram3_checked box10530_2_gram4_checked

def box10530_2_gram0 : Tree 12 := .split 0 0x0 3 9 (-113403739239977) box10530_2_gram1 box10530_2_gram2
private theorem box10530_2_gram0_checked : box10530_2_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_2_start = true :=
  Tree.checkToFrom_split_eq box10530_2_gram0_run box10530_2_gram0_left_eq box10530_2_gram0_right_eq box10530_2_gram1_checked box10530_2_gram2_checked

def box10530_2 : CoherenceTree 12 := .box box10530_2_gram0

theorem box10530_2_checked : box10530_2.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box10530_2_gram0)
    box10530_2_start_eq box10530_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
