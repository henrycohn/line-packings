module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10627_2_start : Option (Grid 12) := box10627_2_startRows.map Grid.ofRows
private theorem box10627_2_start_eq : (some (angleStart row10627Pattern row10627Cuts (205265626766245, 205635062673177))) = box10627_2_start := by decide +kernel

private def box10627_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_2_start.bind (run row10627Orientation.signs 32 0x65b885b686b5865085b686b550626052865060a885b686b550626052865060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85605286a085b65062605286a05062a0526052a2b5ba85a08350626052))).map Grid.toRows)
private def box10627_2_gram0_run0 : Option (Grid 12) := box10627_2_gram0_run0Rows.map Grid.ofRows
private theorem box10627_2_gram0_run0_eq : (box10627_2_start.bind (run row10627Orientation.signs 32 0x65b885b686b5865085b686b550626052865060a885b686b550626052865060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85605286a085b65062605286a05062a0526052a2b5ba85a08350626052)) = box10627_2_gram0_run0 := by decide +kernel

private def box10627_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_2_gram0_run0.bind (run row10627Orientation.signs 14 0x65b885b686b5865085b686b550626052865060a885b686b550626052))).map Grid.toRows)
private def box10627_2_gram0_run32 : Option (Grid 12) := box10627_2_gram0_run32Rows.map Grid.ofRows
private theorem box10627_2_gram0_run32_eq : (box10627_2_gram0_run0.bind (run row10627Orientation.signs 14 0x65b885b686b5865085b686b550626052865060a885b686b550626052)) = box10627_2_gram0_run32 := by decide +kernel

private theorem box10627_2_gram0_run : box10627_2_start.bind (run row10627Orientation.signs 46 0x65b885b686b5865085b686b550626052865060a885b686b550626052865060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85605286a085b65062605286a05062a0526052a2b5ba85a08350626052) = box10627_2_gram0_run32 :=
  run_from_eq row10627Orientation.signs 32 14 0x65b885b686b5865085b686b550626052865060a885b686b550626052865060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85605286a085b65062605286a05062a0526052a2b5ba85a08350626052 box10627_2_gram0_run0_eq (box10627_2_gram0_run32_eq)

def box10627_2_gram0 : Tree 12 := .close 46 0x65b885b686b5865085b686b550626052865060a885b686b550626052865060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85605286a085b65062605286a05062a0526052a2b5ba85a08350626052
private theorem box10627_2_gram0_checked : box10627_2_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_2_start = true :=
  Tree.checkToFrom_close_eq box10627_2_gram0_run (by decide +kernel)

def box10627_2 : CoherenceTree 12 := .box box10627_2_gram0

theorem box10627_2_checked : box10627_2.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10627_2_gram0)
    box10627_2_start_eq box10627_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
