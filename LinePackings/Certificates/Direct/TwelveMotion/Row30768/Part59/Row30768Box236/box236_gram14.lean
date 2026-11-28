module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box236.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box236.Bounds

/-! # Motion replay on coherence interval 236
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box236_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram13_left.bind (run (encodedSigns sides) 26 0x837187313170713031207310819571a432649183217371437062a7b173816381435187317631643170316031a130713073103210))).map Grid.toRows)
private def box236_gram14_run0 : Option (Grid 12) := box236_gram14_run0Rows.map Grid.ofRows
private theorem box236_gram14_run0_eq : (box236_gram13_left.bind (run (encodedSigns sides) 26 0x837187313170713031207310819571a432649183217371437062a7b173816381435187317631643170316031a130713073103210)) = box236_gram14_run0 := by decide +kernel

private theorem box236_gram14_run : box236_gram13_left.bind (run (encodedSigns sides) 26 0x837187313170713031207310819571a432649183217371437062a7b173816381435187317631643170316031a130713073103210) = box236_gram14_run0 :=
  box236_gram14_run0_eq

def box236_gram14 : Tree 12 := .close 26 0x837187313170713031207310819571a432649183217371437062a7b173816381435187317631643170316031a130713073103210
theorem box236_gram14_checked : box236_gram14.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram13_left = true :=
  Tree.checkToFrom_close_eq box236_gram14_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
