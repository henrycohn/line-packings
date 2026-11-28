module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11175_0_start : Option (Grid 12) := box11175_0_startRows.map Grid.ofRows
private theorem box11175_0_start_eq : (some (angleStart row11175Pattern row11175Cuts (203787883138514, 204157319045446))) = box11175_0_start := by decide +kernel

private def box11175_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_0_start.bind (run row11175Orientation.signs 32 0xb382b352b271726121303210217682b5b285b2712130321072b9217682b5b28572b982b5b285b371b271214072b9b19782b5b2854021b1a782b5b285b173b7a9))).map Grid.toRows)
private def box11175_0_gram0_run0 : Option (Grid 12) := box11175_0_gram0_run0Rows.map Grid.ofRows
private theorem box11175_0_gram0_run0_eq : (box11175_0_start.bind (run row11175Orientation.signs 32 0xb382b352b271726121303210217682b5b285b2712130321072b9217682b5b28572b982b5b285b371b271214072b9b19782b5b2854021b1a782b5b285b173b7a9)) = box11175_0_gram0_run0 := by decide +kernel

private theorem box11175_0_gram0_run : box11175_0_start.bind (run row11175Orientation.signs 32 0xb382b352b271726121303210217682b5b285b2712130321072b9217682b5b28572b982b5b285b371b271214072b9b19782b5b2854021b1a782b5b285b173b7a9) = box11175_0_gram0_run0 :=
  box11175_0_gram0_run0_eq

def box11175_0_gram0 : Tree 12 := .close 32 0xb382b352b271726121303210217682b5b285b2712130321072b9217682b5b28572b982b5b285b371b271214072b9b19782b5b2854021b1a782b5b285b173b7a9
private theorem box11175_0_gram0_checked : box11175_0_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_0_start = true :=
  Tree.checkToFrom_close_eq box11175_0_gram0_run (by decide +kernel)

def box11175_0 : CoherenceTree 12 := .box box11175_0_gram0

theorem box11175_0_checked : box11175_0.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11175_0_gram0)
    box11175_0_start_eq box11175_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
