module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box29682_0_start : Option (Grid 12) := box29682_0_startRows.map Grid.ofRows
private theorem box29682_0_start_eq : (some (angleStart row29682Pattern row29682Cuts (203787883138514, 204526754952379))) = box29682_0_start := by decide +kernel

private def box29682_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_0_start.bind (run row29682Orientation.signs 27 0xb0a7b0a550a4b78487424051b7a054ba50ba42b8a4b5b4a5b0a5b0a450a454bab4a054a0b7a9b298a596b0a550a495a39563b092a470))).map Grid.toRows)
private def box29682_0_gram0_run0 : Option (Grid 12) := box29682_0_gram0_run0Rows.map Grid.ofRows
private theorem box29682_0_gram0_run0_eq : (box29682_0_start.bind (run row29682Orientation.signs 27 0xb0a7b0a550a4b78487424051b7a054ba50ba42b8a4b5b4a5b0a5b0a450a454bab4a054a0b7a9b298a596b0a550a495a39563b092a470)) = box29682_0_gram0_run0 := by decide +kernel

private theorem box29682_0_gram0_run : box29682_0_start.bind (run row29682Orientation.signs 27 0xb0a7b0a550a4b78487424051b7a054ba50ba42b8a4b5b4a5b0a5b0a450a454bab4a054a0b7a9b298a596b0a550a495a39563b092a470) = box29682_0_gram0_run0 :=
  box29682_0_gram0_run0_eq

def box29682_0_gram0 : Tree 12 := .close 27 0xb0a7b0a550a4b78487424051b7a054ba50ba42b8a4b5b4a5b0a5b0a450a454bab4a054a0b7a9b298a596b0a550a495a39563b092a470
private theorem box29682_0_gram0_checked : box29682_0_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_0_start = true :=
  Tree.checkToFrom_close_eq box29682_0_gram0_run (by decide +kernel)

def box29682_0 : CoherenceTree 12 := .box box29682_0_gram0

theorem box29682_0_checked : box29682_0.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box29682_0_gram0)
    box29682_0_start_eq box29682_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
