module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26298 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26298_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26298Pattern row26298Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box26298_2_start : Option (Grid 12) := box26298_2_startRows.map Grid.ofRows
private theorem box26298_2_start_eq : (some (angleStart row26298Pattern row26298Cuts (206004498580110, 206743370393976))) = box26298_2_start := by decide +kernel

private def box26298_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26298_2_start.bind (run row26298Orientation.signs 28 0x2071213032102173703232717321714021307120321021737032213073203210705421737543327021607320705450436072703270313270))).map Grid.toRows)
private def box26298_2_gram0_run0 : Option (Grid 12) := box26298_2_gram0_run0Rows.map Grid.ofRows
private theorem box26298_2_gram0_run0_eq : (box26298_2_start.bind (run row26298Orientation.signs 28 0x2071213032102173703232717321714021307120321021737032213073203210705421737543327021607320705450436072703270313270)) = box26298_2_gram0_run0 := by decide +kernel

private theorem box26298_2_gram0_run : box26298_2_start.bind (run row26298Orientation.signs 28 0x2071213032102173703232717321714021307120321021737032213073203210705421737543327021607320705450436072703270313270) = box26298_2_gram0_run0 :=
  box26298_2_gram0_run0_eq

def box26298_2_gram0 : Tree 12 := .close 28 0x2071213032102173703232717321714021307120321021737032213073203210705421737543327021607320705450436072703270313270
private theorem box26298_2_gram0_checked : box26298_2_gram0.checkToFrom row26298Orientation.signs (fun _ => false) box26298_2_start = true :=
  Tree.checkToFrom_close_eq box26298_2_gram0_run (by decide +kernel)

def box26298_2 : CoherenceTree 12 := .box box26298_2_gram0

theorem box26298_2_checked : box26298_2.withAngles row26298Pattern row26298Orientation.signs row26298Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26298Pattern) (s := row26298Orientation.signs) (cuts := row26298Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box26298_2_gram0)
    box26298_2_start_eq box26298_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
