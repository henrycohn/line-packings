module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part263.Row30205Box263.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part263.Row30205Box263.Bounds

/-! # Gram and frame checks on coherence interval 263
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box263_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box263_gram75_right.bind (run signs 23 0x645265425431312064b942b921b943b853b732b66485b26542653265b165216585b365b361b3b493b45364536582))).map Grid.toRows)
private def box263_gram79_run0 : Option (Grid 12) := box263_gram79_run0Rows.map Grid.ofRows
private theorem box263_gram79_run0_eq : (box263_gram75_right.bind (run signs 23 0x645265425431312064b942b921b943b853b732b66485b26542653265b165216585b365b361b3b493b45364536582)) = box263_gram79_run0 := by decide +kernel

private theorem box263_gram79_run : box263_gram75_right.bind (run signs 23 0x645265425431312064b942b921b943b853b732b66485b26542653265b165216585b365b361b3b493b45364536582) = box263_gram79_run0 :=
  box263_gram79_run0_eq

def box263_gram79 : Tree 12 := .close 23 0x645265425431312064b942b921b943b853b732b66485b26542653265b165216585b365b361b3b493b45364536582
theorem box263_gram79_checked : box263_gram79.checkToFrom signs ((TwelveFrame.finish placements) bounds263) box263_gram75_right = true :=
  Tree.checkToFrom_close_eq box263_gram79_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
