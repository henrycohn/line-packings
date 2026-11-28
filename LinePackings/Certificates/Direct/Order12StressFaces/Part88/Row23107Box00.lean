module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23107 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23107_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23107Pattern row23107Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box23107_0_start : Option (Grid 12) := box23107_0_startRows.map Grid.ofRows
private theorem box23107_0_start_eq : (some (angleStart row23107Pattern row23107Cuts (203787883138514, 204157319045446))) = box23107_0_start := by decide +kernel

private def box23107_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_0_start.bind (run row23107Orientation.signs 32 0x529692539562325192319160213032105396926521539562635260529231503150219160213032105396926521539562635221303210539692659264215395626352426121303210539692659264956263524260213032105396926463524261423121304210321040616490439021303210216021303210))).map Grid.toRows)
private def box23107_0_gram0_run0 : Option (Grid 12) := box23107_0_gram0_run0Rows.map Grid.ofRows
private theorem box23107_0_gram0_run0_eq : (box23107_0_start.bind (run row23107Orientation.signs 32 0x529692539562325192319160213032105396926521539562635260529231503150219160213032105396926521539562635221303210539692659264215395626352426121303210539692659264956263524260213032105396926463524261423121304210321040616490439021303210216021303210)) = box23107_0_gram0_run0 := by decide +kernel

private def box23107_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_0_gram0_run0.bind (run row23107Orientation.signs 28 0x5296925395623251923191602130321053969265215395626352605292315031502191602130321053969265215395626352213032105396))).map Grid.toRows)
private def box23107_0_gram0_run32 : Option (Grid 12) := box23107_0_gram0_run32Rows.map Grid.ofRows
private theorem box23107_0_gram0_run32_eq : (box23107_0_gram0_run0.bind (run row23107Orientation.signs 28 0x5296925395623251923191602130321053969265215395626352605292315031502191602130321053969265215395626352213032105396)) = box23107_0_gram0_run32 := by decide +kernel

private theorem box23107_0_gram0_run : box23107_0_start.bind (run row23107Orientation.signs 60 0x529692539562325192319160213032105396926521539562635260529231503150219160213032105396926521539562635221303210539692659264215395626352426121303210539692659264956263524260213032105396926463524261423121304210321040616490439021303210216021303210) = box23107_0_gram0_run32 :=
  run_from_eq row23107Orientation.signs 32 28 0x529692539562325192319160213032105396926521539562635260529231503150219160213032105396926521539562635221303210539692659264215395626352426121303210539692659264956263524260213032105396926463524261423121304210321040616490439021303210216021303210 box23107_0_gram0_run0_eq (box23107_0_gram0_run32_eq)

def box23107_0_gram0 : Tree 12 := .close 60 0x529692539562325192319160213032105396926521539562635260529231503150219160213032105396926521539562635221303210539692659264215395626352426121303210539692659264956263524260213032105396926463524261423121304210321040616490439021303210216021303210
private theorem box23107_0_gram0_checked : box23107_0_gram0.checkToFrom row23107Orientation.signs (fun _ => false) box23107_0_start = true :=
  Tree.checkToFrom_close_eq box23107_0_gram0_run (by decide +kernel)

def box23107_0 : CoherenceTree 12 := .box box23107_0_gram0

theorem box23107_0_checked : box23107_0.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23107Pattern) (s := row23107Orientation.signs) (cuts := row23107Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box23107_0_gram0)
    box23107_0_start_eq box23107_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
