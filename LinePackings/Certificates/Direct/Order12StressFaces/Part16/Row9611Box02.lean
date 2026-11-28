module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9611 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9611_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9611Pattern row9611Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box9611_2_start : Option (Grid 12) := box9611_2_startRows.map Grid.ofRows
private theorem box9611_2_start_eq : (some (angleStart row9611Pattern row9611Cuts (205265626766245, 206004498580110))) = box9611_2_start := by decide +kernel

private def box9611_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_2_start.bind (run row9611Orientation.signs 32 0x20616021213060323261213032102163613232616321213032102163326121303210216321303210216332402130431040314310403143104031326043616031))).map Grid.toRows)
private def box9611_2_gram0_run0 : Option (Grid 12) := box9611_2_gram0_run0Rows.map Grid.ofRows
private theorem box9611_2_gram0_run0_eq : (box9611_2_start.bind (run row9611Orientation.signs 32 0x20616021213060323261213032102163613232616321213032102163326121303210216321303210216332402130431040314310403143104031326043616031)) = box9611_2_gram0_run0 := by decide +kernel

private theorem box9611_2_gram0_run : box9611_2_start.bind (run row9611Orientation.signs 32 0x20616021213060323261213032102163613232616321213032102163326121303210216321303210216332402130431040314310403143104031326043616031) = box9611_2_gram0_run0 :=
  box9611_2_gram0_run0_eq

def box9611_2_gram0 : Tree 12 := .close 32 0x20616021213060323261213032102163613232616321213032102163326121303210216321303210216332402130431040314310403143104031326043616031
private theorem box9611_2_gram0_checked : box9611_2_gram0.checkToFrom row9611Orientation.signs (fun _ => false) box9611_2_start = true :=
  Tree.checkToFrom_close_eq box9611_2_gram0_run (by decide +kernel)

def box9611_2 : CoherenceTree 12 := .box box9611_2_gram0

theorem box9611_2_checked : box9611_2.withAngles row9611Pattern row9611Orientation.signs row9611Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9611Pattern) (s := row9611Orientation.signs) (cuts := row9611Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box9611_2_gram0)
    box9611_2_start_eq box9611_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
