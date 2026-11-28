module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18973 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18973_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18973Pattern row18973Cuts (203787883138514, 206743370393976)))).map Grid.toRows)
private def box18973_0_start : Option (Grid 12) := box18973_0_startRows.map Grid.ofRows
private theorem box18973_0_start_eq : (some (angleStart row18973Pattern row18973Cuts (203787883138514, 206743370393976))) = box18973_0_start := by decide +kernel

private def box18973_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_0_start.bind (run row18973Orientation.signs 10 0x3251213053203210215332515021213032a63260))).map Grid.toRows)
private def box18973_0_gram0_run0 : Option (Grid 12) := box18973_0_gram0_run0Rows.map Grid.ofRows
private theorem box18973_0_gram0_run0_eq : (box18973_0_start.bind (run row18973Orientation.signs 10 0x3251213053203210215332515021213032a63260)) = box18973_0_gram0_run0 := by decide +kernel

private theorem box18973_0_gram0_run : box18973_0_start.bind (run row18973Orientation.signs 10 0x3251213053203210215332515021213032a63260) = box18973_0_gram0_run0 :=
  box18973_0_gram0_run0_eq

def box18973_0_gram0 : Tree 12 := .close 10 0x3251213053203210215332515021213032a63260
private theorem box18973_0_gram0_checked : box18973_0_gram0.checkToFrom row18973Orientation.signs (fun _ => false) box18973_0_start = true :=
  Tree.checkToFrom_close_eq box18973_0_gram0_run (by decide +kernel)

def box18973_0 : CoherenceTree 12 := .box box18973_0_gram0

theorem box18973_0_checked : box18973_0.withAngles row18973Pattern row18973Orientation.signs row18973Cuts
    (fun _ _ => false) (203787883138514, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18973Pattern) (s := row18973Orientation.signs) (cuts := row18973Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 206743370393976)) (t := box18973_0_gram0)
    box18973_0_start_eq box18973_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
