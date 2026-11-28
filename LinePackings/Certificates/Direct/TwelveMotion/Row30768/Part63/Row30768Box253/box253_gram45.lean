module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box253.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box253.Bounds

/-! # Motion replay on coherence interval 253
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box253_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram43_right.bind (run (encodedSigns sides) 18 0x613063b960b9b3a4b394b46260426431403143ba63b942b7b3a4b394b46242b7b451b250))).map Grid.toRows)
private def box253_gram45_run0 : Option (Grid 12) := box253_gram45_run0Rows.map Grid.ofRows
private theorem box253_gram45_run0_eq : (box253_gram43_right.bind (run (encodedSigns sides) 18 0x613063b960b9b3a4b394b46260426431403143ba63b942b7b3a4b394b46242b7b451b250)) = box253_gram45_run0 := by decide +kernel

private theorem box253_gram45_run : box253_gram43_right.bind (run (encodedSigns sides) 18 0x613063b960b9b3a4b394b46260426431403143ba63b942b7b3a4b394b46242b7b451b250) = box253_gram45_run0 :=
  box253_gram45_run0_eq

def box253_gram45 : Tree 12 := .close 18 0x613063b960b9b3a4b394b46260426431403143ba63b942b7b3a4b394b46242b7b451b250
theorem box253_gram45_checked : box253_gram45.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram43_right = true :=
  Tree.checkToFrom_close_eq box253_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
