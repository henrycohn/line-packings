module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23107 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23107_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23107Pattern row23107Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box23107_1_start : Option (Grid 12) := box23107_1_startRows.map Grid.ofRows
private theorem box23107_1_start_eq : (some (angleStart row23107Pattern row23107Cuts (204157319045446, 204526754952379))) = box23107_1_start := by decide +kernel

private def box23107_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_1_start.bind (run row23107Orientation.signs 32 0x5031502121303210539621536352321053962153635221303210539621536352321053962153635232105396635221305396635232102130321021303210216021303210))).map Grid.toRows)
private def box23107_1_gram0_run0 : Option (Grid 12) := box23107_1_gram0_run0Rows.map Grid.ofRows
private theorem box23107_1_gram0_run0_eq : (box23107_1_start.bind (run row23107Orientation.signs 32 0x5031502121303210539621536352321053962153635221303210539621536352321053962153635232105396635221305396635232102130321021303210216021303210)) = box23107_1_gram0_run0 := by decide +kernel

private def box23107_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_1_gram0_run0.bind (run row23107Orientation.signs 2 0x50315021))).map Grid.toRows)
private def box23107_1_gram0_run32 : Option (Grid 12) := box23107_1_gram0_run32Rows.map Grid.ofRows
private theorem box23107_1_gram0_run32_eq : (box23107_1_gram0_run0.bind (run row23107Orientation.signs 2 0x50315021)) = box23107_1_gram0_run32 := by decide +kernel

private theorem box23107_1_gram0_run : box23107_1_start.bind (run row23107Orientation.signs 34 0x5031502121303210539621536352321053962153635221303210539621536352321053962153635232105396635221305396635232102130321021303210216021303210) = box23107_1_gram0_run32 :=
  run_from_eq row23107Orientation.signs 32 2 0x5031502121303210539621536352321053962153635221303210539621536352321053962153635232105396635221305396635232102130321021303210216021303210 box23107_1_gram0_run0_eq (box23107_1_gram0_run32_eq)

def box23107_1_gram0 : Tree 12 := .close 34 0x5031502121303210539621536352321053962153635221303210539621536352321053962153635232105396635221305396635232102130321021303210216021303210
private theorem box23107_1_gram0_checked : box23107_1_gram0.checkToFrom row23107Orientation.signs (fun _ => false) box23107_1_start = true :=
  Tree.checkToFrom_close_eq box23107_1_gram0_run (by decide +kernel)

def box23107_1 : CoherenceTree 12 := .box box23107_1_gram0

theorem box23107_1_checked : box23107_1.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23107Pattern) (s := row23107Orientation.signs) (cuts := row23107Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box23107_1_gram0)
    box23107_1_start_eq box23107_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
