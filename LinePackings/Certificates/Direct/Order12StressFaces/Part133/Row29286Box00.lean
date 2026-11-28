module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29286 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29286_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29286Pattern row29286Cuts (203787883138514, 206743370393976)))).map Grid.toRows)
private def box29286_0_start : Option (Grid 12) := box29286_0_startRows.map Grid.ofRows
private theorem box29286_0_start_eq : (some (angleStart row29286Pattern row29286Cuts (203787883138514, 206743370393976))) = box29286_0_start := by decide +kernel

private def box29286_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_0_start.bind (run row29286Orientation.signs 12 0xa394a470a0949043431043a9409743a1a490a47094709740))).map Grid.toRows)
private def box29286_0_gram0_run0 : Option (Grid 12) := box29286_0_gram0_run0Rows.map Grid.ofRows
private theorem box29286_0_gram0_run0_eq : (box29286_0_start.bind (run row29286Orientation.signs 12 0xa394a470a0949043431043a9409743a1a490a47094709740)) = box29286_0_gram0_run0 := by decide +kernel

private theorem box29286_0_gram0_run : box29286_0_start.bind (run row29286Orientation.signs 12 0xa394a470a0949043431043a9409743a1a490a47094709740) = box29286_0_gram0_run0 :=
  box29286_0_gram0_run0_eq

def box29286_0_gram0 : Tree 12 := .close 12 0xa394a470a0949043431043a9409743a1a490a47094709740
private theorem box29286_0_gram0_checked : box29286_0_gram0.checkToFrom row29286Orientation.signs (fun _ => false) box29286_0_start = true :=
  Tree.checkToFrom_close_eq box29286_0_gram0_run (by decide +kernel)

def box29286_0 : CoherenceTree 12 := .box box29286_0_gram0

theorem box29286_0_checked : box29286_0.withAngles row29286Pattern row29286Orientation.signs row29286Cuts
    (fun _ _ => false) (203787883138514, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29286Pattern) (s := row29286Orientation.signs) (cuts := row29286Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 206743370393976)) (t := box29286_0_gram0)
    box29286_0_start_eq box29286_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
