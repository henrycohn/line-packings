module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18973 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18973_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18973Pattern row18973Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box18973_1_start : Option (Grid 12) := box18973_1_startRows.map Grid.ofRows
private theorem box18973_1_start_eq : (some (angleStart row18973Pattern row18973Cuts (206743370393976, 207482242207841))) = box18973_1_start := by decide +kernel

private def box18973_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_1_start.bind (run row18973Orientation.signs 31 0x21a5a1652165618465a36493816363a2a3626152653232515321213032106194215332512130321091b732a691b465a364932153b9714380326021303210))).map Grid.toRows)
private def box18973_1_gram0_run0 : Option (Grid 12) := box18973_1_gram0_run0Rows.map Grid.ofRows
private theorem box18973_1_gram0_run0_eq : (box18973_1_start.bind (run row18973Orientation.signs 31 0x21a5a1652165618465a36493816363a2a3626152653232515321213032106194215332512130321091b732a691b465a364932153b9714380326021303210)) = box18973_1_gram0_run0 := by decide +kernel

private theorem box18973_1_gram0_run : box18973_1_start.bind (run row18973Orientation.signs 31 0x21a5a1652165618465a36493816363a2a3626152653232515321213032106194215332512130321091b732a691b465a364932153b9714380326021303210) = box18973_1_gram0_run0 :=
  box18973_1_gram0_run0_eq

def box18973_1_gram0 : Tree 12 := .close 31 0x21a5a1652165618465a36493816363a2a3626152653232515321213032106194215332512130321091b732a691b465a364932153b9714380326021303210
private theorem box18973_1_gram0_checked : box18973_1_gram0.checkToFrom row18973Orientation.signs (fun _ => false) box18973_1_start = true :=
  Tree.checkToFrom_close_eq box18973_1_gram0_run (by decide +kernel)

def box18973_1 : CoherenceTree 12 := .box box18973_1_gram0

theorem box18973_1_checked : box18973_1.withAngles row18973Pattern row18973Orientation.signs row18973Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18973Pattern) (s := row18973Orientation.signs) (cuts := row18973Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box18973_1_gram0)
    box18973_1_start_eq box18973_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
