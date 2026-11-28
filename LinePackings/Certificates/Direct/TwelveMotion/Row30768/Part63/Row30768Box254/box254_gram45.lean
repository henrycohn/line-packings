module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box254.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box254.Bounds

/-! # Motion replay on coherence interval 254
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box254_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_right.bind (run (encodedSigns sides) 28 0x405340625041643160314031631043ba63b942b7b3a4b394b462406260426431603143ba60b942b7b46242b7b3816381b871b451b590b250))).map Grid.toRows)
private def box254_gram45_run0 : Option (Grid 12) := box254_gram45_run0Rows.map Grid.ofRows
private theorem box254_gram45_run0_eq : (box254_gram43_right.bind (run (encodedSigns sides) 28 0x405340625041643160314031631043ba63b942b7b3a4b394b462406260426431603143ba60b942b7b46242b7b3816381b871b451b590b250)) = box254_gram45_run0 := by decide +kernel

private theorem box254_gram45_run : box254_gram43_right.bind (run (encodedSigns sides) 28 0x405340625041643160314031631043ba63b942b7b3a4b394b462406260426431603143ba60b942b7b46242b7b3816381b871b451b590b250) = box254_gram45_run0 :=
  box254_gram45_run0_eq

def box254_gram45 : Tree 12 := .close 28 0x405340625041643160314031631043ba63b942b7b3a4b394b462406260426431603143ba60b942b7b46242b7b3816381b871b451b590b250
theorem box254_gram45_checked : box254_gram45.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram43_right = true :=
  Tree.checkToFrom_close_eq box254_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
