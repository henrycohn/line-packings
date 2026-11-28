module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_14_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram366_right.bind (run row18909Orientation.signs 21 0x105353626321532150212130321061952195917492536592953274912130321063952195925391529251))).map Grid.toRows)
private def box18909_14_gram384_run0 : Option (Grid 12) := box18909_14_gram384_run0Rows.map Grid.ofRows
private theorem box18909_14_gram384_run0_eq : (box18909_14_gram366_right.bind (run row18909Orientation.signs 21 0x105353626321532150212130321061952195917492536592953274912130321063952195925391529251)) = box18909_14_gram384_run0 := by decide +kernel

private theorem box18909_14_gram384_run : box18909_14_gram366_right.bind (run row18909Orientation.signs 21 0x105353626321532150212130321061952195917492536592953274912130321063952195925391529251) = box18909_14_gram384_run0 :=
  box18909_14_gram384_run0_eq

def box18909_14_gram384 : Tree 12 := .close 21 0x105353626321532150212130321061952195917492536592953274912130321063952195925391529251
theorem box18909_14_gram384_checked : box18909_14_gram384.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram366_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram384_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
