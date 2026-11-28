module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_12_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram334_right.bind (run row18909Orientation.signs 26 0x21535362632153212130321063956195219591749253659295327491532121303210219571949253915295322130321021959253))).map Grid.toRows)
private def box18909_12_gram350_run0 : Option (Grid 12) := box18909_12_gram350_run0Rows.map Grid.ofRows
private theorem box18909_12_gram350_run0_eq : (box18909_12_gram334_right.bind (run row18909Orientation.signs 26 0x21535362632153212130321063956195219591749253659295327491532121303210219571949253915295322130321021959253)) = box18909_12_gram350_run0 := by decide +kernel

private theorem box18909_12_gram350_run : box18909_12_gram334_right.bind (run row18909Orientation.signs 26 0x21535362632153212130321063956195219591749253659295327491532121303210219571949253915295322130321021959253) = box18909_12_gram350_run0 :=
  box18909_12_gram350_run0_eq

def box18909_12_gram350 : Tree 12 := .close 26 0x21535362632153212130321063956195219591749253659295327491532121303210219571949253915295322130321021959253
theorem box18909_12_gram350_checked : box18909_12_gram350.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram334_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram350_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
