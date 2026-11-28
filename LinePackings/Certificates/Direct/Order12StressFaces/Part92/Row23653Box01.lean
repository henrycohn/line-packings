module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23653 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23653_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23653Pattern row23653Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box23653_1_start : Option (Grid 12) := box23653_1_startRows.map Grid.ofRows
private theorem box23653_1_start_eq : (some (angleStart row23653Pattern row23653Cuts (205265626766245, 206004498580110))) = box23653_1_start := by decide +kernel

private def box23653_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_1_start.bind (run row23653Orientation.signs 25 0x957697a4957365729571769094a760977096738597a4769495726490924094a797a494a797a494a797a494a797a473519460))).map Grid.toRows)
private def box23653_1_gram0_run0 : Option (Grid 12) := box23653_1_gram0_run0Rows.map Grid.ofRows
private theorem box23653_1_gram0_run0_eq : (box23653_1_start.bind (run row23653Orientation.signs 25 0x957697a4957365729571769094a760977096738597a4769495726490924094a797a494a797a494a797a494a797a473519460)) = box23653_1_gram0_run0 := by decide +kernel

private theorem box23653_1_gram0_run : box23653_1_start.bind (run row23653Orientation.signs 25 0x957697a4957365729571769094a760977096738597a4769495726490924094a797a494a797a494a797a494a797a473519460) = box23653_1_gram0_run0 :=
  box23653_1_gram0_run0_eq

def box23653_1_gram0 : Tree 12 := .close 25 0x957697a4957365729571769094a760977096738597a4769495726490924094a797a494a797a494a797a494a797a473519460
private theorem box23653_1_gram0_checked : box23653_1_gram0.checkToFrom row23653Orientation.signs (fun _ => false) box23653_1_start = true :=
  Tree.checkToFrom_close_eq box23653_1_gram0_run (by decide +kernel)

def box23653_1 : CoherenceTree 12 := .box box23653_1_gram0

theorem box23653_1_checked : box23653_1.withAngles row23653Pattern row23653Orientation.signs row23653Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23653Pattern) (s := row23653Orientation.signs) (cuts := row23653Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box23653_1_gram0)
    box23653_1_start_eq box23653_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
