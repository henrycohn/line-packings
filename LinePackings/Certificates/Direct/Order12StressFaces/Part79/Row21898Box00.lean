module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box21898_0_start : Option (Grid 12) := box21898_0_startRows.map Grid.ofRows
private theorem box21898_0_start_eq : (some (angleStart row21898Pattern row21898Cuts (203787883138514, 204157319045446))) = box21898_0_start := by decide +kernel

private def box21898_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_0_start.bind (run row21898Orientation.signs 32 0xa3b9b396b6a565a3b69363a265326531a9406130321063a9a9b8b3a598a3ba93a253215363a294a0a940a096a051a9b8a1b898a3ba93a940a096a051502121303210a9b898a32153a132a960213032102153a051502121303210a1b8ba85b375a9642153a06285717351946021303210))).map Grid.toRows)
private def box21898_0_gram0_run0 : Option (Grid 12) := box21898_0_gram0_run0Rows.map Grid.ofRows
private theorem box21898_0_gram0_run0_eq : (box21898_0_start.bind (run row21898Orientation.signs 32 0xa3b9b396b6a565a3b69363a265326531a9406130321063a9a9b8b3a598a3ba93a253215363a294a0a940a096a051a9b8a1b898a3ba93a940a096a051502121303210a9b898a32153a132a960213032102153a051502121303210a1b8ba85b375a9642153a06285717351946021303210)) = box21898_0_gram0_run0 := by decide +kernel

private def box21898_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_0_gram0_run0.bind (run row21898Orientation.signs 24 0xa3b9b396b6a565a3b69363a265326531a9406130321063a9a9b8b3a598a3ba93a253215363a294a0a940a096a051a9b8))).map Grid.toRows)
private def box21898_0_gram0_run32 : Option (Grid 12) := box21898_0_gram0_run32Rows.map Grid.ofRows
private theorem box21898_0_gram0_run32_eq : (box21898_0_gram0_run0.bind (run row21898Orientation.signs 24 0xa3b9b396b6a565a3b69363a265326531a9406130321063a9a9b8b3a598a3ba93a253215363a294a0a940a096a051a9b8)) = box21898_0_gram0_run32 := by decide +kernel

private theorem box21898_0_gram0_run : box21898_0_start.bind (run row21898Orientation.signs 56 0xa3b9b396b6a565a3b69363a265326531a9406130321063a9a9b8b3a598a3ba93a253215363a294a0a940a096a051a9b8a1b898a3ba93a940a096a051502121303210a9b898a32153a132a960213032102153a051502121303210a1b8ba85b375a9642153a06285717351946021303210) = box21898_0_gram0_run32 :=
  run_from_eq row21898Orientation.signs 32 24 0xa3b9b396b6a565a3b69363a265326531a9406130321063a9a9b8b3a598a3ba93a253215363a294a0a940a096a051a9b8a1b898a3ba93a940a096a051502121303210a9b898a32153a132a960213032102153a051502121303210a1b8ba85b375a9642153a06285717351946021303210 box21898_0_gram0_run0_eq (box21898_0_gram0_run32_eq)

def box21898_0_gram0 : Tree 12 := .close 56 0xa3b9b396b6a565a3b69363a265326531a9406130321063a9a9b8b3a598a3ba93a253215363a294a0a940a096a051a9b8a1b898a3ba93a940a096a051502121303210a9b898a32153a132a960213032102153a051502121303210a1b8ba85b375a9642153a06285717351946021303210
private theorem box21898_0_gram0_checked : box21898_0_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_0_start = true :=
  Tree.checkToFrom_close_eq box21898_0_gram0_run (by decide +kernel)

def box21898_0 : CoherenceTree 12 := .box box21898_0_gram0

theorem box21898_0_checked : box21898_0.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box21898_0_gram0)
    box21898_0_start_eq box21898_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
