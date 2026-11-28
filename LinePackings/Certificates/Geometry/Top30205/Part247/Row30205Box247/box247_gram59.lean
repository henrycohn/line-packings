module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part247.Row30205Box247.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part247.Row30205Box247.Bounds

/-! # Gram and frame checks on coherence interval 247
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box247_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram57_right.bind (run signs 23 0x645265315431312061ba42b921b943b853b731b6b296a1966485b2659265b165325495b385b365b354b361b3b493))).map Grid.toRows)
private def box247_gram59_run0 : Option (Grid 12) := box247_gram59_run0Rows.map Grid.ofRows
private theorem box247_gram59_run0_eq : (box247_gram57_right.bind (run signs 23 0x645265315431312061ba42b921b943b853b731b6b296a1966485b2659265b165325495b385b365b354b361b3b493)) = box247_gram59_run0 := by decide +kernel

private theorem box247_gram59_run : box247_gram57_right.bind (run signs 23 0x645265315431312061ba42b921b943b853b731b6b296a1966485b2659265b165325495b385b365b354b361b3b493) = box247_gram59_run0 :=
  box247_gram59_run0_eq

def box247_gram59 : Tree 12 := .close 23 0x645265315431312061ba42b921b943b853b731b6b296a1966485b2659265b165325495b385b365b354b361b3b493
theorem box247_gram59_checked : box247_gram59.checkToFrom signs ((TwelveFrame.finish placements) bounds247) box247_gram57_right = true :=
  Tree.checkToFrom_close_eq box247_gram59_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
