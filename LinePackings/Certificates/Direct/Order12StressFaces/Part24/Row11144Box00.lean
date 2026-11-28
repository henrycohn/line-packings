module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11144 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11144_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11144Pattern row11144Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11144_0_start : Option (Grid 12) := box11144_0_startRows.map Grid.ofRows
private theorem box11144_0_start_eq : (some (angleStart row11144Pattern row11144Cuts (203787883138514, 204157319045446))) = box11144_0_start := by decide +kernel

private def box11144_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_0_start.bind (run row11144Orientation.signs 32 0xb164b4934392b172934272b1b271726192414321213092b696b43294b19493849184b483b24384b993b8b498b398439892b696b49384b271924184b993b8b498b3984398b18672b4b194938491848173321084b993b8b498b398439874b6938487b3214084b993b8b498b3984398402184b993b8b498b39884b993b8b398b486))).map Grid.toRows)
private def box11144_0_gram0_run0 : Option (Grid 12) := box11144_0_gram0_run0Rows.map Grid.ofRows
private theorem box11144_0_gram0_run0_eq : (box11144_0_start.bind (run row11144Orientation.signs 32 0xb164b4934392b172934272b1b271726192414321213092b696b43294b19493849184b483b24384b993b8b498b398439892b696b49384b271924184b993b8b498b3984398b18672b4b194938491848173321084b993b8b498b398439874b6938487b3214084b993b8b498b3984398402184b993b8b498b39884b993b8b398b486)) = box11144_0_gram0_run0 := by decide +kernel

private def box11144_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_0_gram0_run0.bind (run row11144Orientation.signs 32 0xb164b4934392b172934272b1b271726192414321213092b696b43294b19493849184b483b24384b993b8b498b398439892b696b49384b271924184b993b8b498))).map Grid.toRows)
private def box11144_0_gram0_run32 : Option (Grid 12) := box11144_0_gram0_run32Rows.map Grid.ofRows
private theorem box11144_0_gram0_run32_eq : (box11144_0_gram0_run0.bind (run row11144Orientation.signs 32 0xb164b4934392b172934272b1b271726192414321213092b696b43294b19493849184b483b24384b993b8b498b398439892b696b49384b271924184b993b8b498)) = box11144_0_gram0_run32 := by decide +kernel

private theorem box11144_0_gram0_run : box11144_0_start.bind (run row11144Orientation.signs 64 0xb164b4934392b172934272b1b271726192414321213092b696b43294b19493849184b483b24384b993b8b498b398439892b696b49384b271924184b993b8b498b3984398b18672b4b194938491848173321084b993b8b498b398439874b6938487b3214084b993b8b498b3984398402184b993b8b498b39884b993b8b398b486) = box11144_0_gram0_run32 :=
  run_from_eq row11144Orientation.signs 32 32 0xb164b4934392b172934272b1b271726192414321213092b696b43294b19493849184b483b24384b993b8b498b398439892b696b49384b271924184b993b8b498b3984398b18672b4b194938491848173321084b993b8b498b398439874b6938487b3214084b993b8b498b3984398402184b993b8b498b39884b993b8b398b486 box11144_0_gram0_run0_eq (box11144_0_gram0_run32_eq)

def box11144_0_gram0 : Tree 12 := .close 64 0xb164b4934392b172934272b1b271726192414321213092b696b43294b19493849184b483b24384b993b8b498b398439892b696b49384b271924184b993b8b498b3984398b18672b4b194938491848173321084b993b8b498b398439874b6938487b3214084b993b8b498b3984398402184b993b8b498b39884b993b8b398b486
private theorem box11144_0_gram0_checked : box11144_0_gram0.checkToFrom row11144Orientation.signs (fun _ => false) box11144_0_start = true :=
  Tree.checkToFrom_close_eq box11144_0_gram0_run (by decide +kernel)

def box11144_0 : CoherenceTree 12 := .box box11144_0_gram0

theorem box11144_0_checked : box11144_0.withAngles row11144Pattern row11144Orientation.signs row11144Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11144Pattern) (s := row11144Orientation.signs) (cuts := row11144Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11144_0_gram0)
    box11144_0_start_eq box11144_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
