module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box23881_1_start : Option (Grid 12) := box23881_1_startRows.map Grid.ofRows
private theorem box23881_1_start_eq : (some (angleStart row23881Pattern row23881Cuts (204157319045446, 204526754952379))) = box23881_1_start := by decide +kernel

private def box23881_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_1_start.bind (run row23881Orientation.signs 32 0x503150212130321053962153635232105396215363522130321053962153635232105396215363525396635232105396635221303210213032102130321021602130))).map Grid.toRows)
private def box23881_1_gram0_run0 : Option (Grid 12) := box23881_1_gram0_run0Rows.map Grid.ofRows
private theorem box23881_1_gram0_run0_eq : (box23881_1_start.bind (run row23881Orientation.signs 32 0x503150212130321053962153635232105396215363522130321053962153635232105396215363525396635232105396635221303210213032102130321021602130)) = box23881_1_gram0_run0 := by decide +kernel

private def box23881_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_1_gram0_run0.bind (run row23881Orientation.signs 1 0x5031))).map Grid.toRows)
private def box23881_1_gram0_run32 : Option (Grid 12) := box23881_1_gram0_run32Rows.map Grid.ofRows
private theorem box23881_1_gram0_run32_eq : (box23881_1_gram0_run0.bind (run row23881Orientation.signs 1 0x5031)) = box23881_1_gram0_run32 := by decide +kernel

private theorem box23881_1_gram0_run : box23881_1_start.bind (run row23881Orientation.signs 33 0x503150212130321053962153635232105396215363522130321053962153635232105396215363525396635232105396635221303210213032102130321021602130) = box23881_1_gram0_run32 :=
  run_from_eq row23881Orientation.signs 32 1 0x503150212130321053962153635232105396215363522130321053962153635232105396215363525396635232105396635221303210213032102130321021602130 box23881_1_gram0_run0_eq (box23881_1_gram0_run32_eq)

def box23881_1_gram0 : Tree 12 := .close 33 0x503150212130321053962153635232105396215363522130321053962153635232105396215363525396635232105396635221303210213032102130321021602130
private theorem box23881_1_gram0_checked : box23881_1_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_1_start = true :=
  Tree.checkToFrom_close_eq box23881_1_gram0_run (by decide +kernel)

def box23881_1 : CoherenceTree 12 := .box box23881_1_gram0

theorem box23881_1_checked : box23881_1.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box23881_1_gram0)
    box23881_1_start_eq box23881_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
