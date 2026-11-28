module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

/-! # Gram and frame checks on coherence interval 317
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box317_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram150_right.bind (run signs 28 0x645265425431312064b942b921b943b853b76485b26542653265b165216561a49184325485b365b361b3b493b45364536582543131208210))).map Grid.toRows)
private def box317_gram154_run0 : Option (Grid 12) := box317_gram154_run0Rows.map Grid.ofRows
private theorem box317_gram154_run0_eq : (box317_gram150_right.bind (run signs 28 0x645265425431312064b942b921b943b853b76485b26542653265b165216561a49184325485b365b361b3b493b45364536582543131208210)) = box317_gram154_run0 := by decide +kernel

private theorem box317_gram154_run : box317_gram150_right.bind (run signs 28 0x645265425431312064b942b921b943b853b76485b26542653265b165216561a49184325485b365b361b3b493b45364536582543131208210) = box317_gram154_run0 :=
  box317_gram154_run0_eq

def box317_gram154 : Tree 12 := .close 28 0x645265425431312064b942b921b943b853b76485b26542653265b165216561a49184325485b365b361b3b493b45364536582543131208210
theorem box317_gram154_checked : box317_gram154.checkToFrom signs ((TwelveFrame.finish placements) bounds317) box317_gram150_right = true :=
  Tree.checkToFrom_close_eq box317_gram154_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
