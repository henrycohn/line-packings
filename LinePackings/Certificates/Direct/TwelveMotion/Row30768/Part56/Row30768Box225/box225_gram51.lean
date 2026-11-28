module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box225.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box225.Bounds

/-! # Motion replay on coherence interval 225
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box225_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram1_right.bind (run (encodedSigns sides) 32 0xb097b095978575939083985380537382708298b187b180a1b8919781b871b571b0715061534175316531a031872173106310b1a843a681a6918571a43154b0a3b89391839853a153a7b16381435153416021a1302130))).map Grid.toRows)
private def box225_gram51_run0 : Option (Grid 12) := box225_gram51_run0Rows.map Grid.ofRows
private theorem box225_gram51_run0_eq : (box225_gram1_right.bind (run (encodedSigns sides) 32 0xb097b095978575939083985380537382708298b187b180a1b8919781b871b571b0715061534175316531a031872173106310b1a843a681a6918571a43154b0a3b89391839853a153a7b16381435153416021a1302130)) = box225_gram51_run0 := by decide +kernel

private def box225_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram51_run0.bind (run (encodedSigns sides) 11 0xb097b095978575939083985380537382708298b187b1))).map Grid.toRows)
private def box225_gram51_run32 : Option (Grid 12) := box225_gram51_run32Rows.map Grid.ofRows
private theorem box225_gram51_run32_eq : (box225_gram51_run0.bind (run (encodedSigns sides) 11 0xb097b095978575939083985380537382708298b187b1)) = box225_gram51_run32 := by decide +kernel

private theorem box225_gram51_run : box225_gram1_right.bind (run (encodedSigns sides) 43 0xb097b095978575939083985380537382708298b187b180a1b8919781b871b571b0715061534175316531a031872173106310b1a843a681a6918571a43154b0a3b89391839853a153a7b16381435153416021a1302130) = box225_gram51_run32 :=
  run_from_eq (encodedSigns sides) 32 11 0xb097b095978575939083985380537382708298b187b180a1b8919781b871b571b0715061534175316531a031872173106310b1a843a681a6918571a43154b0a3b89391839853a153a7b16381435153416021a1302130 box225_gram51_run0_eq (box225_gram51_run32_eq)

def box225_gram51 : Tree 12 := .close 43 0xb097b095978575939083985380537382708298b187b180a1b8919781b871b571b0715061534175316531a031872173106310b1a843a681a6918571a43154b0a3b89391839853a153a7b16381435153416021a1302130
theorem box225_gram51_checked : box225_gram51.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram1_right = true :=
  Tree.checkToFrom_close_eq box225_gram51_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
