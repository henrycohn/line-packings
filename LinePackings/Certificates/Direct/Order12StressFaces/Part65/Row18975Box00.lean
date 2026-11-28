module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18975 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18975_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18975Pattern row18975Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box18975_0_start : Option (Grid 12) := box18975_0_startRows.map Grid.ofRows
private theorem box18975_0_start_eq : (some (angleStart row18975Pattern row18975Cuts (203787883138514, 205265626766245))) = box18975_0_start := by decide +kernel

private def box18975_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_0_start.bind (run row18975Orientation.signs 32 0x4321428082402130321042969263645392532153653242312130321095ba32a8a397b9a5b975937593542153a3622130321095bab9a5b97595bab9a5b9752153321095bab9a5b97521532130321095bab9a5b975215342512130321095ba82a6a386b975437575b495635471))).map Grid.toRows)
private def box18975_0_gram0_run0 : Option (Grid 12) := box18975_0_gram0_run0Rows.map Grid.ofRows
private theorem box18975_0_gram0_run0_eq : (box18975_0_start.bind (run row18975Orientation.signs 32 0x4321428082402130321042969263645392532153653242312130321095ba32a8a397b9a5b975937593542153a3622130321095bab9a5b97595bab9a5b9752153321095bab9a5b97521532130321095bab9a5b975215342512130321095ba82a6a386b975437575b495635471)) = box18975_0_gram0_run0 := by decide +kernel

private def box18975_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_0_gram0_run0.bind (run row18975Orientation.signs 22 0x4321428082402130321042969263645392532153653242312130321095ba32a8a397b9a5b975937593542153))).map Grid.toRows)
private def box18975_0_gram0_run32 : Option (Grid 12) := box18975_0_gram0_run32Rows.map Grid.ofRows
private theorem box18975_0_gram0_run32_eq : (box18975_0_gram0_run0.bind (run row18975Orientation.signs 22 0x4321428082402130321042969263645392532153653242312130321095ba32a8a397b9a5b975937593542153)) = box18975_0_gram0_run32 := by decide +kernel

private theorem box18975_0_gram0_run : box18975_0_start.bind (run row18975Orientation.signs 54 0x4321428082402130321042969263645392532153653242312130321095ba32a8a397b9a5b975937593542153a3622130321095bab9a5b97595bab9a5b9752153321095bab9a5b97521532130321095bab9a5b975215342512130321095ba82a6a386b975437575b495635471) = box18975_0_gram0_run32 :=
  run_from_eq row18975Orientation.signs 32 22 0x4321428082402130321042969263645392532153653242312130321095ba32a8a397b9a5b975937593542153a3622130321095bab9a5b97595bab9a5b9752153321095bab9a5b97521532130321095bab9a5b975215342512130321095ba82a6a386b975437575b495635471 box18975_0_gram0_run0_eq (box18975_0_gram0_run32_eq)

def box18975_0_gram0 : Tree 12 := .close 54 0x4321428082402130321042969263645392532153653242312130321095ba32a8a397b9a5b975937593542153a3622130321095bab9a5b97595bab9a5b9752153321095bab9a5b97521532130321095bab9a5b975215342512130321095ba82a6a386b975437575b495635471
private theorem box18975_0_gram0_checked : box18975_0_gram0.checkToFrom row18975Orientation.signs (fun _ => false) box18975_0_start = true :=
  Tree.checkToFrom_close_eq box18975_0_gram0_run (by decide +kernel)

def box18975_0 : CoherenceTree 12 := .box box18975_0_gram0

theorem box18975_0_checked : box18975_0.withAngles row18975Pattern row18975Orientation.signs row18975Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18975Pattern) (s := row18975Orientation.signs) (cuts := row18975Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box18975_0_gram0)
    box18975_0_start_eq box18975_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
