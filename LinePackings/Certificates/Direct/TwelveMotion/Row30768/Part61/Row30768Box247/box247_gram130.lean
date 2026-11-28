module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

/-! # Motion replay on coherence interval 247
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box247_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram66_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box247_gram130_run0 : Option (Grid 12) := box247_gram130_run0Rows.map Grid.ofRows
private theorem box247_gram130_run0_eq : (box247_gram66_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box247_gram130_run0 := by decide +kernel

private theorem box247_gram130_run : box247_gram66_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box247_gram130_run0 :=
  box247_gram130_run0_eq

def box247_gram130 : Tree 12 := .close 4 0x6210602121303281
theorem box247_gram130_checked : box247_gram130.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram66_right = true :=
  Tree.checkToFrom_close_eq box247_gram130_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
