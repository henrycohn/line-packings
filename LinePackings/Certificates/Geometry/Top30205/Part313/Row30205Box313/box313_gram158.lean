module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part313.Row30205Box313.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part313.Row30205Box313.Bounds

/-! # Gram and frame checks on coherence interval 313
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box313_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box313_gram116_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230))).map Grid.toRows)
private def box313_gram158_run0 : Option (Grid 12) := box313_gram158_run0Rows.map Grid.ofRows
private theorem box313_gram158_run0_eq : (box313_gram116_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230)) = box313_gram158_run0 := by decide +kernel

private def box313_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box313_gram158_run0.bind (run signs 6 0x654364524352543254313120))).map Grid.toRows)
private def box313_gram158_run32 : Option (Grid 12) := box313_gram158_run32Rows.map Grid.ofRows
private theorem box313_gram158_run32_eq : (box313_gram158_run0.bind (run signs 6 0x654364524352543254313120)) = box313_gram158_run32 := by decide +kernel

private theorem box313_gram158_run : box313_gram116_right.bind (run signs 38 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230) = box313_gram158_run32 :=
  run_from_eq signs 32 6 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230 box313_gram158_run0_eq (box313_gram158_run32_eq)

def box313_gram158 : Tree 12 := .close 38 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230
theorem box313_gram158_checked : box313_gram158.checkToFrom signs ((TwelveFrame.finish placements) bounds313) box313_gram116_right = true :=
  Tree.checkToFrom_close_eq box313_gram158_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
