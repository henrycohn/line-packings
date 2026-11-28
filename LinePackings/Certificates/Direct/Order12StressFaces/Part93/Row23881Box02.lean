module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box23881_2_start : Option (Grid 12) := box23881_2_startRows.map Grid.ofRows
private theorem box23881_2_start_eq : (some (angleStart row23881Pattern row23881Cuts (204526754952379, 204896190859312))) = box23881_2_start := by decide +kernel

private def box23881_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_2_start.bind (run row23881Orientation.signs 32 0x5396635232512130321053962153635221303210539621536352213032105396215363522130321053962153635232105396635221303210539663522160213032105396635260525021213032102130321021303210216021303210))).map Grid.toRows)
private def box23881_2_gram0_run0 : Option (Grid 12) := box23881_2_gram0_run0Rows.map Grid.ofRows
private theorem box23881_2_gram0_run0_eq : (box23881_2_start.bind (run row23881Orientation.signs 32 0x5396635232512130321053962153635221303210539621536352213032105396215363522130321053962153635232105396635221303210539663522160213032105396635260525021213032102130321021303210216021303210)) = box23881_2_gram0_run0 := by decide +kernel

private def box23881_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_2_gram0_run0.bind (run row23881Orientation.signs 14 0x53966352325121303210539621536352213032105396215363522130))).map Grid.toRows)
private def box23881_2_gram0_run32 : Option (Grid 12) := box23881_2_gram0_run32Rows.map Grid.ofRows
private theorem box23881_2_gram0_run32_eq : (box23881_2_gram0_run0.bind (run row23881Orientation.signs 14 0x53966352325121303210539621536352213032105396215363522130)) = box23881_2_gram0_run32 := by decide +kernel

private theorem box23881_2_gram0_run : box23881_2_start.bind (run row23881Orientation.signs 46 0x5396635232512130321053962153635221303210539621536352213032105396215363522130321053962153635232105396635221303210539663522160213032105396635260525021213032102130321021303210216021303210) = box23881_2_gram0_run32 :=
  run_from_eq row23881Orientation.signs 32 14 0x5396635232512130321053962153635221303210539621536352213032105396215363522130321053962153635232105396635221303210539663522160213032105396635260525021213032102130321021303210216021303210 box23881_2_gram0_run0_eq (box23881_2_gram0_run32_eq)

def box23881_2_gram0 : Tree 12 := .close 46 0x5396635232512130321053962153635221303210539621536352213032105396215363522130321053962153635232105396635221303210539663522160213032105396635260525021213032102130321021303210216021303210
private theorem box23881_2_gram0_checked : box23881_2_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_2_start = true :=
  Tree.checkToFrom_close_eq box23881_2_gram0_run (by decide +kernel)

def box23881_2 : CoherenceTree 12 := .box box23881_2_gram0

theorem box23881_2_checked : box23881_2.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box23881_2_gram0)
    box23881_2_start_eq box23881_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
