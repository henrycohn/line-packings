module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27938_2_start : Option (Grid 12) := box27938_2_startRows.map Grid.ofRows
private theorem box27938_2_start_eq : (some (angleStart row27938Pattern row27938Cuts (205265626766245, 205635062673177))) = box27938_2_start := by decide +kernel

private def box27938_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_2_start.bind (run row27938Orientation.signs 24 0x42909240942092a6a294924092303210213032102130321092a6946096402130321021303210213032102160a2646042))).map Grid.toRows)
private def box27938_2_gram0_run0 : Option (Grid 12) := box27938_2_gram0_run0Rows.map Grid.ofRows
private theorem box27938_2_gram0_run0_eq : (box27938_2_start.bind (run row27938Orientation.signs 24 0x42909240942092a6a294924092303210213032102130321092a6946096402130321021303210213032102160a2646042)) = box27938_2_gram0_run0 := by decide +kernel

private theorem box27938_2_gram0_run : box27938_2_start.bind (run row27938Orientation.signs 24 0x42909240942092a6a294924092303210213032102130321092a6946096402130321021303210213032102160a2646042) = box27938_2_gram0_run0 :=
  box27938_2_gram0_run0_eq

def box27938_2_gram0 : Tree 12 := .close 24 0x42909240942092a6a294924092303210213032102130321092a6946096402130321021303210213032102160a2646042
private theorem box27938_2_gram0_checked : box27938_2_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_2_start = true :=
  Tree.checkToFrom_close_eq box27938_2_gram0_run (by decide +kernel)

def box27938_2 : CoherenceTree 12 := .box box27938_2_gram0

theorem box27938_2_checked : box27938_2.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27938_2_gram0)
    box27938_2_start_eq box27938_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
