module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30664_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30664_1_start : Option (Grid 12) := box30664_1_startRows.map Grid.ofRows
private theorem box30664_1_start_eq : (some (angleStart row30664Pattern row30664Cuts (205265626766245, 205635062673177))) = box30664_1_start := by decide +kernel

private def box30664_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_1_start.bind (run row30664Orientation.signs 11 0x10424021219021402194409290424291409192412190))).map Grid.toRows)
private def box30664_1_gram0_run0 : Option (Grid 12) := box30664_1_gram0_run0Rows.map Grid.ofRows
private theorem box30664_1_gram0_run0_eq : (box30664_1_start.bind (run row30664Orientation.signs 11 0x10424021219021402194409290424291409192412190)) = box30664_1_gram0_run0 := by decide +kernel

private theorem box30664_1_gram0_run : box30664_1_start.bind (run row30664Orientation.signs 11 0x10424021219021402194409290424291409192412190) = box30664_1_gram0_run0 :=
  box30664_1_gram0_run0_eq

def box30664_1_gram0 : Tree 12 := .close 11 0x10424021219021402194409290424291409192412190
private theorem box30664_1_gram0_checked : box30664_1_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_1_start = true :=
  Tree.checkToFrom_close_eq box30664_1_gram0_run (by decide +kernel)

def box30664_1 : CoherenceTree 12 := .box box30664_1_gram0

theorem box30664_1_checked : box30664_1.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30664_1_gram0)
    box30664_1_start_eq box30664_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
