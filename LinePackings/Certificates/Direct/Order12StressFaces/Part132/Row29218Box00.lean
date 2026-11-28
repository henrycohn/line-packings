module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29218 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29218_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29218Pattern row29218Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box29218_0_start : Option (Grid 12) := box29218_0_startRows.map Grid.ofRows
private theorem box29218_0_start_eq : (some (angleStart row29218Pattern row29218Cuts (203787883138514, 205265626766245))) = box29218_0_start := by decide +kernel

private def box29218_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_0_start.bind (run row29218Orientation.signs 26 0x86a1a841a821219081a6a18692a1a891a8212190a18692a1a891a29192812190923032106185a8939273a3913281217071407130))).map Grid.toRows)
private def box29218_0_gram0_run0 : Option (Grid 12) := box29218_0_gram0_run0Rows.map Grid.ofRows
private theorem box29218_0_gram0_run0_eq : (box29218_0_start.bind (run row29218Orientation.signs 26 0x86a1a841a821219081a6a18692a1a891a8212190a18692a1a891a29192812190923032106185a8939273a3913281217071407130)) = box29218_0_gram0_run0 := by decide +kernel

private theorem box29218_0_gram0_run : box29218_0_start.bind (run row29218Orientation.signs 26 0x86a1a841a821219081a6a18692a1a891a8212190a18692a1a891a29192812190923032106185a8939273a3913281217071407130) = box29218_0_gram0_run0 :=
  box29218_0_gram0_run0_eq

def box29218_0_gram0 : Tree 12 := .close 26 0x86a1a841a821219081a6a18692a1a891a8212190a18692a1a891a29192812190923032106185a8939273a3913281217071407130
private theorem box29218_0_gram0_checked : box29218_0_gram0.checkToFrom row29218Orientation.signs (fun _ => false) box29218_0_start = true :=
  Tree.checkToFrom_close_eq box29218_0_gram0_run (by decide +kernel)

def box29218_0 : CoherenceTree 12 := .box box29218_0_gram0

theorem box29218_0_checked : box29218_0.withAngles row29218Pattern row29218Orientation.signs row29218Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29218Pattern) (s := row29218Orientation.signs) (cuts := row29218Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box29218_0_gram0)
    box29218_0_start_eq box29218_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
