module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30367 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30367_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30367Pattern row30367Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box30367_11_start : Option (Grid 12) := box30367_11_startRows.map Grid.ofRows
private theorem box30367_11_start_eq : (some (angleStart row30367Pattern row30367Cuts (208221114021707, 209698857649439))) = box30367_11_start := by decide +kernel

private def box30367_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_11_start.bind (run row30367Orientation.signs 9 0xba97ba8597ba85baba97ba8597ba85baba97))).map Grid.toRows)
private def box30367_11_gram0_run0 : Option (Grid 12) := box30367_11_gram0_run0Rows.map Grid.ofRows
private theorem box30367_11_gram0_run0_eq : (box30367_11_start.bind (run row30367Orientation.signs 9 0xba97ba8597ba85baba97ba8597ba85baba97)) = box30367_11_gram0_run0 := by decide +kernel

private theorem box30367_11_gram0_run : box30367_11_start.bind (run row30367Orientation.signs 9 0xba97ba8597ba85baba97ba8597ba85baba97) = box30367_11_gram0_run0 :=
  box30367_11_gram0_run0_eq

def box30367_11_gram0 : Tree 12 := .close 9 0xba97ba8597ba85baba97ba8597ba85baba97
private theorem box30367_11_gram0_checked : box30367_11_gram0.checkToFrom row30367Orientation.signs (fun _ => false) box30367_11_start = true :=
  Tree.checkToFrom_close_eq box30367_11_gram0_run (by decide +kernel)

def box30367_11 : CoherenceTree 12 := .box box30367_11_gram0

theorem box30367_11_checked : box30367_11.withAngles row30367Pattern row30367Orientation.signs row30367Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30367Pattern) (s := row30367Orientation.signs) (cuts := row30367Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box30367_11_gram0)
    box30367_11_start_eq box30367_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
