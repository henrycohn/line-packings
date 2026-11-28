module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

/-! # Gram and frame checks on coherence interval 289
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box289_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box289_gram45_right.bind (run signs 32 0x651061b9b16561a49184508364536153658260526051543131903120821065b964b961b943b898b685b681b693a6b496b16521a4918482543254508386737653b45364536153954391436582905293b190b1a34165315431b190a970983031208210))).map Grid.toRows)
private def box289_gram47_run0 : Option (Grid 12) := box289_gram47_run0Rows.map Grid.ofRows
private theorem box289_gram47_run0_eq : (box289_gram45_right.bind (run signs 32 0x651061b9b16561a49184508364536153658260526051543131903120821065b964b961b943b898b685b681b693a6b496b16521a4918482543254508386737653b45364536153954391436582905293b190b1a34165315431b190a970983031208210)) = box289_gram47_run0 := by decide +kernel

private def box289_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box289_gram47_run0.bind (run signs 17 0x651061b9b16561a49184508364536153658260526051543131903120821065b964b9))).map Grid.toRows)
private def box289_gram47_run32 : Option (Grid 12) := box289_gram47_run32Rows.map Grid.ofRows
private theorem box289_gram47_run32_eq : (box289_gram47_run0.bind (run signs 17 0x651061b9b16561a49184508364536153658260526051543131903120821065b964b9)) = box289_gram47_run32 := by decide +kernel

private theorem box289_gram47_run : box289_gram45_right.bind (run signs 49 0x651061b9b16561a49184508364536153658260526051543131903120821065b964b961b943b898b685b681b693a6b496b16521a4918482543254508386737653b45364536153954391436582905293b190b1a34165315431b190a970983031208210) = box289_gram47_run32 :=
  run_from_eq signs 32 17 0x651061b9b16561a49184508364536153658260526051543131903120821065b964b961b943b898b685b681b693a6b496b16521a4918482543254508386737653b45364536153954391436582905293b190b1a34165315431b190a970983031208210 box289_gram47_run0_eq (box289_gram47_run32_eq)

def box289_gram47 : Tree 12 := .close 49 0x651061b9b16561a49184508364536153658260526051543131903120821065b964b961b943b898b685b681b693a6b496b16521a4918482543254508386737653b45364536153954391436582905293b190b1a34165315431b190a970983031208210
theorem box289_gram47_checked : box289_gram47.checkToFrom signs ((TwelveFrame.finish placements) bounds289) box289_gram45_right = true :=
  Tree.checkToFrom_close_eq box289_gram47_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
