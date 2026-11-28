module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9447 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9447_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9447Pattern row9447Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box9447_2_start : Option (Grid 12) := box9447_2_startRows.map Grid.ofRows
private theorem box9447_2_start_eq : (some (angleStart row9447Pattern row9447Cuts (205265626766245, 206004498580110))) = box9447_2_start := by decide +kernel

private def box9447_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_2_start.bind (run row9447Orientation.signs 32 0x20616021213060323261213032102163613232616321213032102163326121303210216321303210216332402130431040314310403143104031326043616031))).map Grid.toRows)
private def box9447_2_gram0_run0 : Option (Grid 12) := box9447_2_gram0_run0Rows.map Grid.ofRows
private theorem box9447_2_gram0_run0_eq : (box9447_2_start.bind (run row9447Orientation.signs 32 0x20616021213060323261213032102163613232616321213032102163326121303210216321303210216332402130431040314310403143104031326043616031)) = box9447_2_gram0_run0 := by decide +kernel

private theorem box9447_2_gram0_run : box9447_2_start.bind (run row9447Orientation.signs 32 0x20616021213060323261213032102163613232616321213032102163326121303210216321303210216332402130431040314310403143104031326043616031) = box9447_2_gram0_run0 :=
  box9447_2_gram0_run0_eq

def box9447_2_gram0 : Tree 12 := .close 32 0x20616021213060323261213032102163613232616321213032102163326121303210216321303210216332402130431040314310403143104031326043616031
private theorem box9447_2_gram0_checked : box9447_2_gram0.checkToFrom row9447Orientation.signs (fun _ => false) box9447_2_start = true :=
  Tree.checkToFrom_close_eq box9447_2_gram0_run (by decide +kernel)

def box9447_2 : CoherenceTree 12 := .box box9447_2_gram0

theorem box9447_2_checked : box9447_2.withAngles row9447Pattern row9447Orientation.signs row9447Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9447Pattern) (s := row9447Orientation.signs) (cuts := row9447Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box9447_2_gram0)
    box9447_2_start_eq box9447_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
