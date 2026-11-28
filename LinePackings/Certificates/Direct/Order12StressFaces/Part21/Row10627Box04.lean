module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box10627_4_start : Option (Grid 12) := box10627_4_startRows.map Grid.ofRows
private theorem box10627_4_start_eq : (some (angleStart row10627Pattern row10627Cuts (206004498580110, 206373934487043))) = box10627_4_start := by decide +kernel

private def box10627_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_4_start.bind (run row10627Orientation.signs 32 0x508686b560528560865060a885b686b550626052865060a885b686b55062a0526052865060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a052605286a085b686b5a2b5ba855062a05286a085b686b5a2b5ba85a052605286a085b6a2b5ba855062605286a085b65062a052605286a0a2b5ba855062a052605285baa2b5ba85a08350626052))).map Grid.toRows)
private def box10627_4_gram0_run0 : Option (Grid 12) := box10627_4_gram0_run0Rows.map Grid.ofRows
private theorem box10627_4_gram0_run0_eq : (box10627_4_start.bind (run row10627Orientation.signs 32 0x508686b560528560865060a885b686b550626052865060a885b686b55062a0526052865060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a052605286a085b686b5a2b5ba855062a05286a085b686b5a2b5ba85a052605286a085b6a2b5ba855062605286a085b65062a052605286a0a2b5ba855062a052605285baa2b5ba85a08350626052)) = box10627_4_gram0_run0 := by decide +kernel

private def box10627_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_4_gram0_run0.bind (run row10627Orientation.signs 32 0x508686b560528560865060a885b686b550626052865060a885b686b55062a0526052865060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a052605286a085b686b5a2b5ba85))).map Grid.toRows)
private def box10627_4_gram0_run32 : Option (Grid 12) := box10627_4_gram0_run32Rows.map Grid.ofRows
private theorem box10627_4_gram0_run32_eq : (box10627_4_gram0_run0.bind (run row10627Orientation.signs 32 0x508686b560528560865060a885b686b550626052865060a885b686b55062a0526052865060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a052605286a085b686b5a2b5ba85)) = box10627_4_gram0_run32 := by decide +kernel

private def box10627_4_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_4_gram0_run32.bind (run row10627Orientation.signs 15 0x508686b560528560865060a885b686b550626052865060a885b686b55062))).map Grid.toRows)
private def box10627_4_gram0_run64 : Option (Grid 12) := box10627_4_gram0_run64Rows.map Grid.ofRows
private theorem box10627_4_gram0_run64_eq : (box10627_4_gram0_run32.bind (run row10627Orientation.signs 15 0x508686b560528560865060a885b686b550626052865060a885b686b55062)) = box10627_4_gram0_run64 := by decide +kernel

private theorem box10627_4_gram0_run : box10627_4_start.bind (run row10627Orientation.signs 79 0x508686b560528560865060a885b686b550626052865060a885b686b55062a0526052865060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a052605286a085b686b5a2b5ba855062a05286a085b686b5a2b5ba85a052605286a085b6a2b5ba855062605286a085b65062a052605286a0a2b5ba855062a052605285baa2b5ba85a08350626052) = box10627_4_gram0_run64 :=
  run_from_eq row10627Orientation.signs 32 47 0x508686b560528560865060a885b686b550626052865060a885b686b55062a0526052865060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a052605286a085b686b5a2b5ba855062a05286a085b686b5a2b5ba85a052605286a085b6a2b5ba855062605286a085b65062a052605286a0a2b5ba855062a052605285baa2b5ba85a08350626052 box10627_4_gram0_run0_eq (run_from_eq row10627Orientation.signs 32 15 0x508686b560528560865060a885b686b550626052865060a885b686b55062a0526052865060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a052605286a085b686b5a2b5ba85 box10627_4_gram0_run32_eq (box10627_4_gram0_run64_eq))

def box10627_4_gram0 : Tree 12 := .close 79 0x508686b560528560865060a885b686b550626052865060a885b686b55062a0526052865060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a052605286a085b686b5a2b5ba855062a05286a085b686b5a2b5ba85a052605286a085b6a2b5ba855062605286a085b65062a052605286a0a2b5ba855062a052605285baa2b5ba85a08350626052
private theorem box10627_4_gram0_checked : box10627_4_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_4_start = true :=
  Tree.checkToFrom_close_eq box10627_4_gram0_run (by decide +kernel)

def box10627_4 : CoherenceTree 12 := .box box10627_4_gram0

theorem box10627_4_checked : box10627_4.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10627_4_gram0)
    box10627_4_start_eq box10627_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
