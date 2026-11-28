module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

/-! # Gram and frame checks on coherence interval 275
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box275_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box275_gram77_right.bind (run signs 23 0x645265315431312061ba42b921b943b853b792b632b6b296a1966485b26592653265b165216565b361b3b493b453))).map Grid.toRows)
private def box275_gram83_run0 : Option (Grid 12) := box275_gram83_run0Rows.map Grid.ofRows
private theorem box275_gram83_run0_eq : (box275_gram77_right.bind (run signs 23 0x645265315431312061ba42b921b943b853b792b632b6b296a1966485b26592653265b165216565b361b3b493b453)) = box275_gram83_run0 := by decide +kernel

private theorem box275_gram83_run : box275_gram77_right.bind (run signs 23 0x645265315431312061ba42b921b943b853b792b632b6b296a1966485b26592653265b165216565b361b3b493b453) = box275_gram83_run0 :=
  box275_gram83_run0_eq

def box275_gram83 : Tree 12 := .close 23 0x645265315431312061ba42b921b943b853b792b632b6b296a1966485b26592653265b165216565b361b3b493b453
theorem box275_gram83_checked : box275_gram83.checkToFrom signs ((TwelveFrame.finish placements) bounds275) box275_gram77_right = true :=
  Tree.checkToFrom_close_eq box275_gram83_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
