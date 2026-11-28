module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box29682_1_start : Option (Grid 12) := box29682_1_startRows.map Grid.ofRows
private theorem box29682_1_start_eq : (some (angleStart row29682Pattern row29682Cuts (204526754952379, 205265626766245))) = box29682_1_start := by decide +kernel

private def box29682_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_1_start.bind (run row29682Orientation.signs 32 0x70b990b8b0a7b0a4b7849872874270ba42b8a0b7b4a5b0a550a4b7848742b7a054ba42b8b298a4b5b4a554baa4b5b4a554bab4a554a050bab0a4b4a0b0a550a4a5969563b7a995a39063b092a470))).map Grid.toRows)
private def box29682_1_gram0_run0 : Option (Grid 12) := box29682_1_gram0_run0Rows.map Grid.ofRows
private theorem box29682_1_gram0_run0_eq : (box29682_1_start.bind (run row29682Orientation.signs 32 0x70b990b8b0a7b0a4b7849872874270ba42b8a0b7b4a5b0a550a4b7848742b7a054ba42b8b298a4b5b4a554baa4b5b4a554bab4a554a050bab0a4b4a0b0a550a4a5969563b7a995a39063b092a470)) = box29682_1_gram0_run0 := by decide +kernel

private def box29682_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_1_gram0_run0.bind (run row29682Orientation.signs 7 0x70b990b8b0a7b0a4b78498728742))).map Grid.toRows)
private def box29682_1_gram0_run32 : Option (Grid 12) := box29682_1_gram0_run32Rows.map Grid.ofRows
private theorem box29682_1_gram0_run32_eq : (box29682_1_gram0_run0.bind (run row29682Orientation.signs 7 0x70b990b8b0a7b0a4b78498728742)) = box29682_1_gram0_run32 := by decide +kernel

private theorem box29682_1_gram0_run : box29682_1_start.bind (run row29682Orientation.signs 39 0x70b990b8b0a7b0a4b7849872874270ba42b8a0b7b4a5b0a550a4b7848742b7a054ba42b8b298a4b5b4a554baa4b5b4a554bab4a554a050bab0a4b4a0b0a550a4a5969563b7a995a39063b092a470) = box29682_1_gram0_run32 :=
  run_from_eq row29682Orientation.signs 32 7 0x70b990b8b0a7b0a4b7849872874270ba42b8a0b7b4a5b0a550a4b7848742b7a054ba42b8b298a4b5b4a554baa4b5b4a554bab4a554a050bab0a4b4a0b0a550a4a5969563b7a995a39063b092a470 box29682_1_gram0_run0_eq (box29682_1_gram0_run32_eq)

def box29682_1_gram0 : Tree 12 := .close 39 0x70b990b8b0a7b0a4b7849872874270ba42b8a0b7b4a5b0a550a4b7848742b7a054ba42b8b298a4b5b4a554baa4b5b4a554bab4a554a050bab0a4b4a0b0a550a4a5969563b7a995a39063b092a470
private theorem box29682_1_gram0_checked : box29682_1_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_1_start = true :=
  Tree.checkToFrom_close_eq box29682_1_gram0_run (by decide +kernel)

def box29682_1 : CoherenceTree 12 := .box box29682_1_gram0

theorem box29682_1_checked : box29682_1.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box29682_1_gram0)
    box29682_1_start_eq box29682_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
