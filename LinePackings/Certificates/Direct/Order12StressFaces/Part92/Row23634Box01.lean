module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23634 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23634_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23634Pattern row23634Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box23634_1_start : Option (Grid 12) := box23634_1_startRows.map Grid.ofRows
private theorem box23634_1_start_eq : (some (angleStart row23634Pattern row23634Cuts (204526754952379, 205265626766245))) = box23634_1_start := by decide +kernel

private def box23634_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_1_start.bind (run row23634Orientation.signs 32 0x94a77395917597a4975360426490946021602130321094a7739597a49753604253716490946021602130321094a7739597a4975360426490946021602130321094a7739597a497536042649094602130321094a7739597a46042649094602130321094a797a4975360426490216094a7739597a494a797a494a797a4946094a7975373824382648173516420))).map Grid.toRows)
private def box23634_1_gram0_run0 : Option (Grid 12) := box23634_1_gram0_run0Rows.map Grid.ofRows
private theorem box23634_1_gram0_run0_eq : (box23634_1_start.bind (run row23634Orientation.signs 32 0x94a77395917597a4975360426490946021602130321094a7739597a49753604253716490946021602130321094a7739597a4975360426490946021602130321094a7739597a497536042649094602130321094a7739597a46042649094602130321094a797a4975360426490216094a7739597a494a797a494a797a4946094a7975373824382648173516420)) = box23634_1_gram0_run0 := by decide +kernel

private def box23634_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_1_gram0_run0.bind (run row23634Orientation.signs 32 0x94a77395917597a4975360426490946021602130321094a7739597a49753604253716490946021602130321094a7739597a4975360426490946021602130321094a7739597a4975360426490))).map Grid.toRows)
private def box23634_1_gram0_run32 : Option (Grid 12) := box23634_1_gram0_run32Rows.map Grid.ofRows
private theorem box23634_1_gram0_run32_eq : (box23634_1_gram0_run0.bind (run row23634Orientation.signs 32 0x94a77395917597a4975360426490946021602130321094a7739597a49753604253716490946021602130321094a7739597a4975360426490946021602130321094a7739597a4975360426490)) = box23634_1_gram0_run32 := by decide +kernel

private def box23634_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_1_gram0_run32.bind (run row23634Orientation.signs 6 0x94a77395917597a497536042))).map Grid.toRows)
private def box23634_1_gram0_run64 : Option (Grid 12) := box23634_1_gram0_run64Rows.map Grid.ofRows
private theorem box23634_1_gram0_run64_eq : (box23634_1_gram0_run32.bind (run row23634Orientation.signs 6 0x94a77395917597a497536042)) = box23634_1_gram0_run64 := by decide +kernel

private theorem box23634_1_gram0_run : box23634_1_start.bind (run row23634Orientation.signs 70 0x94a77395917597a4975360426490946021602130321094a7739597a49753604253716490946021602130321094a7739597a4975360426490946021602130321094a7739597a497536042649094602130321094a7739597a46042649094602130321094a797a4975360426490216094a7739597a494a797a494a797a4946094a7975373824382648173516420) = box23634_1_gram0_run64 :=
  run_from_eq row23634Orientation.signs 32 38 0x94a77395917597a4975360426490946021602130321094a7739597a49753604253716490946021602130321094a7739597a4975360426490946021602130321094a7739597a497536042649094602130321094a7739597a46042649094602130321094a797a4975360426490216094a7739597a494a797a494a797a4946094a7975373824382648173516420 box23634_1_gram0_run0_eq (run_from_eq row23634Orientation.signs 32 6 0x94a77395917597a4975360426490946021602130321094a7739597a49753604253716490946021602130321094a7739597a4975360426490946021602130321094a7739597a4975360426490 box23634_1_gram0_run32_eq (box23634_1_gram0_run64_eq))

private def box23634_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_1_gram0_run64 0 0 3 10 (110509578345065) false).map Grid.toRows)
private def box23634_1_gram0_left : Option (Grid 12) := box23634_1_gram0_leftRows.map Grid.ofRows
private theorem box23634_1_gram0_left_eq : splitChild? row23634Orientation.signs box23634_1_gram0_run64 0 0 3 10 (110509578345065) false = box23634_1_gram0_left := by decide +kernel

private def box23634_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_1_gram0_run64 0 0 3 10 (110509578345065) true).map Grid.toRows)
private def box23634_1_gram0_right : Option (Grid 12) := box23634_1_gram0_rightRows.map Grid.ofRows
private theorem box23634_1_gram0_right_eq : splitChild? row23634Orientation.signs box23634_1_gram0_run64 0 0 3 10 (110509578345065) true = box23634_1_gram0_right := by decide +kernel

private def box23634_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_1_gram0_left.bind (run row23634Orientation.signs 10 0x312032baa2b3b2a3a3b2b382b2a7b287a2434321))).map Grid.toRows)
private def box23634_1_gram1_run0 : Option (Grid 12) := box23634_1_gram1_run0Rows.map Grid.ofRows
private theorem box23634_1_gram1_run0_eq : (box23634_1_gram0_left.bind (run row23634Orientation.signs 10 0x312032baa2b3b2a3a3b2b382b2a7b287a2434321)) = box23634_1_gram1_run0 := by decide +kernel

private theorem box23634_1_gram1_run : box23634_1_gram0_left.bind (run row23634Orientation.signs 10 0x312032baa2b3b2a3a3b2b382b2a7b287a2434321) = box23634_1_gram1_run0 :=
  box23634_1_gram1_run0_eq

def box23634_1_gram1 : Tree 12 := .close 10 0x312032baa2b3b2a3a3b2b382b2a7b287a2434321
private theorem box23634_1_gram1_checked : box23634_1_gram1.checkToFrom row23634Orientation.signs (fun _ => false) box23634_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box23634_1_gram1_run (by decide +kernel)

private def box23634_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_1_gram0_right.bind (run row23634Orientation.signs 23 0x74a994a797a49753738287b153719460321094a7739597a4b1a4b184a19397536042537164909460216021303210))).map Grid.toRows)
private def box23634_1_gram2_run0 : Option (Grid 12) := box23634_1_gram2_run0Rows.map Grid.ofRows
private theorem box23634_1_gram2_run0_eq : (box23634_1_gram0_right.bind (run row23634Orientation.signs 23 0x74a994a797a49753738287b153719460321094a7739597a4b1a4b184a19397536042537164909460216021303210)) = box23634_1_gram2_run0 := by decide +kernel

private theorem box23634_1_gram2_run : box23634_1_gram0_right.bind (run row23634Orientation.signs 23 0x74a994a797a49753738287b153719460321094a7739597a4b1a4b184a19397536042537164909460216021303210) = box23634_1_gram2_run0 :=
  box23634_1_gram2_run0_eq

def box23634_1_gram2 : Tree 12 := .close 23 0x74a994a797a49753738287b153719460321094a7739597a4b1a4b184a19397536042537164909460216021303210
private theorem box23634_1_gram2_checked : box23634_1_gram2.checkToFrom row23634Orientation.signs (fun _ => false) box23634_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box23634_1_gram2_run (by decide +kernel)

def box23634_1_gram0 : Tree 12 := .split 70 0x94a77395917597a4975360426490946021602130321094a7739597a49753604253716490946021602130321094a7739597a4975360426490946021602130321094a7739597a497536042649094602130321094a7739597a46042649094602130321094a797a4975360426490216094a7739597a494a797a494a797a4946094a7975373824382648173516420 3 10 (110509578345065) box23634_1_gram1 box23634_1_gram2
private theorem box23634_1_gram0_checked : box23634_1_gram0.checkToFrom row23634Orientation.signs (fun _ => false) box23634_1_start = true :=
  Tree.checkToFrom_split_eq box23634_1_gram0_run box23634_1_gram0_left_eq box23634_1_gram0_right_eq box23634_1_gram1_checked box23634_1_gram2_checked

def box23634_1 : CoherenceTree 12 := .box box23634_1_gram0

theorem box23634_1_checked : box23634_1.withAngles row23634Pattern row23634Orientation.signs row23634Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23634Pattern) (s := row23634Orientation.signs) (cuts := row23634Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box23634_1_gram0)
    box23634_1_start_eq box23634_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
