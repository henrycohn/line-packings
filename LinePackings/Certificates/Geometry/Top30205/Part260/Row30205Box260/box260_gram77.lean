module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part260.Row30205Box260.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part260.Row30205Box260.Bounds

/-! # Gram and frame checks on coherence interval 260
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box260_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box260_gram73_right.bind (run signs 23 0x645265315431312061ba42b921b943b853b792b632b6b2966485b26592653265b165216585b365b361b3b493b453))).map Grid.toRows)
private def box260_gram77_run0 : Option (Grid 12) := box260_gram77_run0Rows.map Grid.ofRows
private theorem box260_gram77_run0_eq : (box260_gram73_right.bind (run signs 23 0x645265315431312061ba42b921b943b853b792b632b6b2966485b26592653265b165216585b365b361b3b493b453)) = box260_gram77_run0 := by decide +kernel

private theorem box260_gram77_run : box260_gram73_right.bind (run signs 23 0x645265315431312061ba42b921b943b853b792b632b6b2966485b26592653265b165216585b365b361b3b493b453) = box260_gram77_run0 :=
  box260_gram77_run0_eq

def box260_gram77 : Tree 12 := .close 23 0x645265315431312061ba42b921b943b853b792b632b6b2966485b26592653265b165216585b365b361b3b493b453
theorem box260_gram77_checked : box260_gram77.checkToFrom signs ((TwelveFrame.finish placements) bounds260) box260_gram73_right = true :=
  Tree.checkToFrom_close_eq box260_gram77_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
