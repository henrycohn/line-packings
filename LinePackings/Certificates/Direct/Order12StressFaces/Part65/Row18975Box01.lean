module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18975 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18975_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18975Pattern row18975Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box18975_1_start : Option (Grid 12) := box18975_1_startRows.map Grid.ofRows
private theorem box18975_1_start_eq : (some (angleStart row18975Pattern row18975Cuts (205265626766245, 206004498580110))) = box18975_1_start := by decide +kernel

private def box18975_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_1_start.bind (run row18975Orientation.signs 32 0x324142312130321032a8a3b7b3974296b9a593754375a76575b482a3956392637653925321536532321095baa397547676b5b9a5b6a5b97564759375a36593657653215365322130321095bab9a5b97521532130321095bab9a5b97521532130321095ba82a6a386b97575b4956321535471326021303210))).map Grid.toRows)
private def box18975_1_gram0_run0 : Option (Grid 12) := box18975_1_gram0_run0Rows.map Grid.ofRows
private theorem box18975_1_gram0_run0_eq : (box18975_1_start.bind (run row18975Orientation.signs 32 0x324142312130321032a8a3b7b3974296b9a593754375a76575b482a3956392637653925321536532321095baa397547676b5b9a5b6a5b97564759375a36593657653215365322130321095bab9a5b97521532130321095bab9a5b97521532130321095ba82a6a386b97575b4956321535471326021303210)) = box18975_1_gram0_run0 := by decide +kernel

private def box18975_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_1_gram0_run0.bind (run row18975Orientation.signs 28 0x324142312130321032a8a3b7b3974296b9a593754375a76575b482a3956392637653925321536532321095baa397547676b5b9a5b6a5b975))).map Grid.toRows)
private def box18975_1_gram0_run32 : Option (Grid 12) := box18975_1_gram0_run32Rows.map Grid.ofRows
private theorem box18975_1_gram0_run32_eq : (box18975_1_gram0_run0.bind (run row18975Orientation.signs 28 0x324142312130321032a8a3b7b3974296b9a593754375a76575b482a3956392637653925321536532321095baa397547676b5b9a5b6a5b975)) = box18975_1_gram0_run32 := by decide +kernel

private theorem box18975_1_gram0_run : box18975_1_start.bind (run row18975Orientation.signs 60 0x324142312130321032a8a3b7b3974296b9a593754375a76575b482a3956392637653925321536532321095baa397547676b5b9a5b6a5b97564759375a36593657653215365322130321095bab9a5b97521532130321095bab9a5b97521532130321095ba82a6a386b97575b4956321535471326021303210) = box18975_1_gram0_run32 :=
  run_from_eq row18975Orientation.signs 32 28 0x324142312130321032a8a3b7b3974296b9a593754375a76575b482a3956392637653925321536532321095baa397547676b5b9a5b6a5b97564759375a36593657653215365322130321095bab9a5b97521532130321095bab9a5b97521532130321095ba82a6a386b97575b4956321535471326021303210 box18975_1_gram0_run0_eq (box18975_1_gram0_run32_eq)

def box18975_1_gram0 : Tree 12 := .close 60 0x324142312130321032a8a3b7b3974296b9a593754375a76575b482a3956392637653925321536532321095baa397547676b5b9a5b6a5b97564759375a36593657653215365322130321095bab9a5b97521532130321095bab9a5b97521532130321095ba82a6a386b97575b4956321535471326021303210
private theorem box18975_1_gram0_checked : box18975_1_gram0.checkToFrom row18975Orientation.signs (fun _ => false) box18975_1_start = true :=
  Tree.checkToFrom_close_eq box18975_1_gram0_run (by decide +kernel)

def box18975_1 : CoherenceTree 12 := .box box18975_1_gram0

theorem box18975_1_checked : box18975_1.withAngles row18975Pattern row18975Orientation.signs row18975Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18975Pattern) (s := row18975Orientation.signs) (cuts := row18975Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box18975_1_gram0)
    box18975_1_start_eq box18975_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
