module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9445 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9445_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9445Pattern row9445Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box9445_0_start : Option (Grid 12) := box9445_0_startRows.map Grid.ofRows
private theorem box9445_0_start_eq : (some (angleStart row9445Pattern row9445Cuts (203787883138514, 205265626766245))) = box9445_0_start := by decide +kernel

private def box9445_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_0_start.bind (run row9445Orientation.signs 32 0x71434372714274323261724143212130321072a442632163a243613232616321432121303210216321303210216321303210217472a4a2858240213040314310321021744031214085ba729472634361))).map Grid.toRows)
private def box9445_0_gram0_run0 : Option (Grid 12) := box9445_0_gram0_run0Rows.map Grid.ofRows
private theorem box9445_0_gram0_run0_eq : (box9445_0_start.bind (run row9445Orientation.signs 32 0x71434372714274323261724143212130321072a442632163a243613232616321432121303210216321303210216321303210217472a4a2858240213040314310321021744031214085ba729472634361)) = box9445_0_gram0_run0 := by decide +kernel

private def box9445_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_0_gram0_run0.bind (run row9445Orientation.signs 8 0x71434372714274323261724143212130))).map Grid.toRows)
private def box9445_0_gram0_run32 : Option (Grid 12) := box9445_0_gram0_run32Rows.map Grid.ofRows
private theorem box9445_0_gram0_run32_eq : (box9445_0_gram0_run0.bind (run row9445Orientation.signs 8 0x71434372714274323261724143212130)) = box9445_0_gram0_run32 := by decide +kernel

private theorem box9445_0_gram0_run : box9445_0_start.bind (run row9445Orientation.signs 40 0x71434372714274323261724143212130321072a442632163a243613232616321432121303210216321303210216321303210217472a4a2858240213040314310321021744031214085ba729472634361) = box9445_0_gram0_run32 :=
  run_from_eq row9445Orientation.signs 32 8 0x71434372714274323261724143212130321072a442632163a243613232616321432121303210216321303210216321303210217472a4a2858240213040314310321021744031214085ba729472634361 box9445_0_gram0_run0_eq (box9445_0_gram0_run32_eq)

def box9445_0_gram0 : Tree 12 := .close 40 0x71434372714274323261724143212130321072a442632163a243613232616321432121303210216321303210216321303210217472a4a2858240213040314310321021744031214085ba729472634361
private theorem box9445_0_gram0_checked : box9445_0_gram0.checkToFrom row9445Orientation.signs (fun _ => false) box9445_0_start = true :=
  Tree.checkToFrom_close_eq box9445_0_gram0_run (by decide +kernel)

def box9445_0 : CoherenceTree 12 := .box box9445_0_gram0

theorem box9445_0_checked : box9445_0.withAngles row9445Pattern row9445Orientation.signs row9445Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9445Pattern) (s := row9445Orientation.signs) (cuts := row9445Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box9445_0_gram0)
    box9445_0_start_eq box9445_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
