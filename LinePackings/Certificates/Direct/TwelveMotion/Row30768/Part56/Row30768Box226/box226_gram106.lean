module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box226.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box226.Bounds

/-! # Motion replay on coherence interval 226
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box226_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram52_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box226_gram106_run0 : Option (Grid 12) := box226_gram106_run0Rows.map Grid.ofRows
private theorem box226_gram106_run0_eq : (box226_gram52_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box226_gram106_run0 := by decide +kernel

private theorem box226_gram106_run : box226_gram52_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box226_gram106_run0 :=
  box226_gram106_run0_eq

def box226_gram106 : Tree 12 := .close 4 0x6210602121303281
theorem box226_gram106_checked : box226_gram106.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram52_right = true :=
  Tree.checkToFrom_close_eq box226_gram106_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
