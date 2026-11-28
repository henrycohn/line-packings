module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box28022_0_start : Option (Grid 12) := box28022_0_startRows.map Grid.ofRows
private theorem box28022_0_start_eq : (some (angleStart row28022Pattern row28022Cuts (203787883138514, 204157319045446))) = box28022_0_start := by decide +kernel

private def box28022_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_0_start.bind (run row28022Orientation.signs 32 0xa062a691a291a921a6212190a640a28761849261a841862121906184a19260926091926186212190a2876184a9648291926186212190a640618492618261862121909261826121909261219092612160a940a053a043609286916091926186402130))).map Grid.toRows)
private def box28022_0_gram0_run0 : Option (Grid 12) := box28022_0_gram0_run0Rows.map Grid.ofRows
private theorem box28022_0_gram0_run0_eq : (box28022_0_start.bind (run row28022Orientation.signs 32 0xa062a691a291a921a6212190a640a28761849261a841862121906184a19260926091926186212190a2876184a9648291926186212190a640618492618261862121909261826121909261219092612160a940a053a043609286916091926186402130)) = box28022_0_gram0_run0 := by decide +kernel

private def box28022_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_0_gram0_run0.bind (run row28022Orientation.signs 17 0xa062a691a291a921a6212190a640a28761849261a841862121906184a19260926091))).map Grid.toRows)
private def box28022_0_gram0_run32 : Option (Grid 12) := box28022_0_gram0_run32Rows.map Grid.ofRows
private theorem box28022_0_gram0_run32_eq : (box28022_0_gram0_run0.bind (run row28022Orientation.signs 17 0xa062a691a291a921a6212190a640a28761849261a841862121906184a19260926091)) = box28022_0_gram0_run32 := by decide +kernel

private theorem box28022_0_gram0_run : box28022_0_start.bind (run row28022Orientation.signs 49 0xa062a691a291a921a6212190a640a28761849261a841862121906184a19260926091926186212190a2876184a9648291926186212190a640618492618261862121909261826121909261219092612160a940a053a043609286916091926186402130) = box28022_0_gram0_run32 :=
  run_from_eq row28022Orientation.signs 32 17 0xa062a691a291a921a6212190a640a28761849261a841862121906184a19260926091926186212190a2876184a9648291926186212190a640618492618261862121909261826121909261219092612160a940a053a043609286916091926186402130 box28022_0_gram0_run0_eq (box28022_0_gram0_run32_eq)

def box28022_0_gram0 : Tree 12 := .close 49 0xa062a691a291a921a6212190a640a28761849261a841862121906184a19260926091926186212190a2876184a9648291926186212190a640618492618261862121909261826121909261219092612160a940a053a043609286916091926186402130
private theorem box28022_0_gram0_checked : box28022_0_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_0_start = true :=
  Tree.checkToFrom_close_eq box28022_0_gram0_run (by decide +kernel)

def box28022_0 : CoherenceTree 12 := .box box28022_0_gram0

theorem box28022_0_checked : box28022_0.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box28022_0_gram0)
    box28022_0_start_eq box28022_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
