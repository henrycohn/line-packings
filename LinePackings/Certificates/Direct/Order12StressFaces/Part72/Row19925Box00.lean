module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19925 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19925_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19925Pattern row19925Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box19925_0_start : Option (Grid 12) := box19925_0_startRows.map Grid.ofRows
private theorem box19925_0_start_eq : (some (angleStart row19925Pattern row19925Cuts (203787883138514, 205265626766245))) = box19925_0_start := by decide +kernel

private def box19925_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_0_start.bind (run row19925Orientation.signs 32 0x432121303210219792a642a6a296647572b376a3a98393b263b292712130321092a643a5a2b372b372a3b253a253215365b221303210b9a863a8a387a9759574a5b3b25321532130321095b8a3b8b2659174857321535471325121303210))).map Grid.toRows)
private def box19925_0_gram0_run0 : Option (Grid 12) := box19925_0_gram0_run0Rows.map Grid.ofRows
private theorem box19925_0_gram0_run0_eq : (box19925_0_start.bind (run row19925Orientation.signs 32 0x432121303210219792a642a6a296647572b376a3a98393b263b292712130321092a643a5a2b372b372a3b253a253215365b221303210b9a863a8a387a9759574a5b3b25321532130321095b8a3b8b2659174857321535471325121303210)) = box19925_0_gram0_run0 := by decide +kernel

private def box19925_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_0_gram0_run0.bind (run row19925Orientation.signs 15 0x432121303210219792a642a6a296647572b376a3a98393b263b292712130))).map Grid.toRows)
private def box19925_0_gram0_run32 : Option (Grid 12) := box19925_0_gram0_run32Rows.map Grid.ofRows
private theorem box19925_0_gram0_run32_eq : (box19925_0_gram0_run0.bind (run row19925Orientation.signs 15 0x432121303210219792a642a6a296647572b376a3a98393b263b292712130)) = box19925_0_gram0_run32 := by decide +kernel

private theorem box19925_0_gram0_run : box19925_0_start.bind (run row19925Orientation.signs 47 0x432121303210219792a642a6a296647572b376a3a98393b263b292712130321092a643a5a2b372b372a3b253a253215365b221303210b9a863a8a387a9759574a5b3b25321532130321095b8a3b8b2659174857321535471325121303210) = box19925_0_gram0_run32 :=
  run_from_eq row19925Orientation.signs 32 15 0x432121303210219792a642a6a296647572b376a3a98393b263b292712130321092a643a5a2b372b372a3b253a253215365b221303210b9a863a8a387a9759574a5b3b25321532130321095b8a3b8b2659174857321535471325121303210 box19925_0_gram0_run0_eq (box19925_0_gram0_run32_eq)

def box19925_0_gram0 : Tree 12 := .close 47 0x432121303210219792a642a6a296647572b376a3a98393b263b292712130321092a643a5a2b372b372a3b253a253215365b221303210b9a863a8a387a9759574a5b3b25321532130321095b8a3b8b2659174857321535471325121303210
private theorem box19925_0_gram0_checked : box19925_0_gram0.checkToFrom row19925Orientation.signs (fun _ => false) box19925_0_start = true :=
  Tree.checkToFrom_close_eq box19925_0_gram0_run (by decide +kernel)

def box19925_0 : CoherenceTree 12 := .box box19925_0_gram0

theorem box19925_0_checked : box19925_0.withAngles row19925Pattern row19925Orientation.signs row19925Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19925Pattern) (s := row19925Orientation.signs) (cuts := row19925Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box19925_0_gram0)
    box19925_0_start_eq box19925_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
