module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.Bounds

/-! # Gram checks for row 21998 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram44_right.bind (run row21998Orientation.signs 12 0x815281328291325121909120921091852185958392838532))).map Grid.toRows)
private def box21998_10_gram68_run0 : Option (Grid 12) := box21998_10_gram68_run0Rows.map Grid.ofRows
private theorem box21998_10_gram68_run0_eq : (box21998_10_gram44_right.bind (run row21998Orientation.signs 12 0x815281328291325121909120921091852185958392838532)) = box21998_10_gram68_run0 := by decide +kernel

private theorem box21998_10_gram68_run : box21998_10_gram44_right.bind (run row21998Orientation.signs 12 0x815281328291325121909120921091852185958392838532) = box21998_10_gram68_run0 :=
  box21998_10_gram68_run0_eq

def box21998_10_gram68 : Tree 12 := .close 12 0x815281328291325121909120921091852185958392838532
theorem box21998_10_gram68_checked : box21998_10_gram68.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram68_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
