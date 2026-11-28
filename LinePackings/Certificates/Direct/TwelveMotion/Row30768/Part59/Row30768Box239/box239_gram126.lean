module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

/-! # Motion replay on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram64_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box239_gram126_run0 : Option (Grid 12) := box239_gram126_run0Rows.map Grid.ofRows
private theorem box239_gram126_run0_eq : (box239_gram64_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box239_gram126_run0 := by decide +kernel

private theorem box239_gram126_run : box239_gram64_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box239_gram126_run0 :=
  box239_gram126_run0_eq

def box239_gram126 : Tree 12 := .close 4 0x6210602121303281
theorem box239_gram126_checked : box239_gram126.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram64_right = true :=
  Tree.checkToFrom_close_eq box239_gram126_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
