module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18975 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18975_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18975Pattern row18975Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18975_3_start : Option (Grid 12) := box18975_3_startRows.map Grid.ofRows
private theorem box18975_3_start_eq : (some (angleStart row18975Pattern row18975Cuts (206743370393976, 207112806300908))) = box18975_3_start := by decide +kernel

private def box18975_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_3_start.bind (run row18975Orientation.signs 32 0x305153414321502121303210429621747254926372639253504242312130321095ba729642965476b9a57695b97564759375926376539253215365322130321095bab9a5b975937575b421532130321095bab9a5b975215354712130321095bab9a5b97575b493542153547143512130321095ba54b7b97575b49563215321303210))).map Grid.toRows)
private def box18975_3_gram0_run0 : Option (Grid 12) := box18975_3_gram0_run0Rows.map Grid.ofRows
private theorem box18975_3_gram0_run0_eq : (box18975_3_start.bind (run row18975Orientation.signs 32 0x305153414321502121303210429621747254926372639253504242312130321095ba729642965476b9a57695b97564759375926376539253215365322130321095bab9a5b975937575b421532130321095bab9a5b975215354712130321095bab9a5b97575b493542153547143512130321095ba54b7b97575b49563215321303210)) = box18975_3_gram0_run0 := by decide +kernel

private def box18975_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_3_gram0_run0.bind (run row18975Orientation.signs 32 0x305153414321502121303210429621747254926372639253504242312130321095ba729642965476b9a57695b97564759375926376539253215365322130321095ba))).map Grid.toRows)
private def box18975_3_gram0_run32 : Option (Grid 12) := box18975_3_gram0_run32Rows.map Grid.ofRows
private theorem box18975_3_gram0_run32_eq : (box18975_3_gram0_run0.bind (run row18975Orientation.signs 32 0x305153414321502121303210429621747254926372639253504242312130321095ba729642965476b9a57695b97564759375926376539253215365322130321095ba)) = box18975_3_gram0_run32 := by decide +kernel

private def box18975_3_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_3_gram0_run32.bind (run row18975Orientation.signs 1 0x3051))).map Grid.toRows)
private def box18975_3_gram0_run64 : Option (Grid 12) := box18975_3_gram0_run64Rows.map Grid.ofRows
private theorem box18975_3_gram0_run64_eq : (box18975_3_gram0_run32.bind (run row18975Orientation.signs 1 0x3051)) = box18975_3_gram0_run64 := by decide +kernel

private theorem box18975_3_gram0_run : box18975_3_start.bind (run row18975Orientation.signs 65 0x305153414321502121303210429621747254926372639253504242312130321095ba729642965476b9a57695b97564759375926376539253215365322130321095bab9a5b975937575b421532130321095bab9a5b975215354712130321095bab9a5b97575b493542153547143512130321095ba54b7b97575b49563215321303210) = box18975_3_gram0_run64 :=
  run_from_eq row18975Orientation.signs 32 33 0x305153414321502121303210429621747254926372639253504242312130321095ba729642965476b9a57695b97564759375926376539253215365322130321095bab9a5b975937575b421532130321095bab9a5b975215354712130321095bab9a5b97575b493542153547143512130321095ba54b7b97575b49563215321303210 box18975_3_gram0_run0_eq (run_from_eq row18975Orientation.signs 32 1 0x305153414321502121303210429621747254926372639253504242312130321095ba729642965476b9a57695b97564759375926376539253215365322130321095ba box18975_3_gram0_run32_eq (box18975_3_gram0_run64_eq))

def box18975_3_gram0 : Tree 12 := .close 65 0x305153414321502121303210429621747254926372639253504242312130321095ba729642965476b9a57695b97564759375926376539253215365322130321095bab9a5b975937575b421532130321095bab9a5b975215354712130321095bab9a5b97575b493542153547143512130321095ba54b7b97575b49563215321303210
private theorem box18975_3_gram0_checked : box18975_3_gram0.checkToFrom row18975Orientation.signs (fun _ => false) box18975_3_start = true :=
  Tree.checkToFrom_close_eq box18975_3_gram0_run (by decide +kernel)

def box18975_3 : CoherenceTree 12 := .box box18975_3_gram0

theorem box18975_3_checked : box18975_3.withAngles row18975Pattern row18975Orientation.signs row18975Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18975Pattern) (s := row18975Orientation.signs) (cuts := row18975Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18975_3_gram0)
    box18975_3_start_eq box18975_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
