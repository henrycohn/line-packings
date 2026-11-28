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

private def box226_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram16_right.bind (run (encodedSigns sides) 32 0x403140213170214021307310429740979485739432947094926492839083974396437143706263424351763184316431423180316031403197b0213073103210))).map Grid.toRows)
private def box226_gram18_run0 : Option (Grid 12) := box226_gram18_run0Rows.map Grid.ofRows
private theorem box226_gram18_run0_eq : (box226_gram16_right.bind (run (encodedSigns sides) 32 0x403140213170214021307310429740979485739432947094926492839083974396437143706263424351763184316431423180316031403197b0213073103210)) = box226_gram18_run0 := by decide +kernel

private theorem box226_gram18_run : box226_gram16_right.bind (run (encodedSigns sides) 32 0x403140213170214021307310429740979485739432947094926492839083974396437143706263424351763184316431423180316031403197b0213073103210) = box226_gram18_run0 :=
  box226_gram18_run0_eq

def box226_gram18 : Tree 12 := .close 32 0x403140213170214021307310429740979485739432947094926492839083974396437143706263424351763184316431423180316031403197b0213073103210
theorem box226_gram18_checked : box226_gram18.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram16_right = true :=
  Tree.checkToFrom_close_eq box226_gram18_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
