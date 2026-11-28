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

private def box226_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram1_right.bind (run (encodedSigns sides) 32 0xb097b095978575939083985380537382708298b187b180a1b8919781b8719871b571b071a8615061534175316531a031872173106310b1a881a6809571a43154b0a3b89391839853a153a7b1435153416021a1302130))).map Grid.toRows)
private def box226_gram51_run0 : Option (Grid 12) := box226_gram51_run0Rows.map Grid.ofRows
private theorem box226_gram51_run0_eq : (box226_gram1_right.bind (run (encodedSigns sides) 32 0xb097b095978575939083985380537382708298b187b180a1b8919781b8719871b571b071a8615061534175316531a031872173106310b1a881a6809571a43154b0a3b89391839853a153a7b1435153416021a1302130)) = box226_gram51_run0 := by decide +kernel

private def box226_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram51_run0.bind (run (encodedSigns sides) 11 0xb097b095978575939083985380537382708298b187b1))).map Grid.toRows)
private def box226_gram51_run32 : Option (Grid 12) := box226_gram51_run32Rows.map Grid.ofRows
private theorem box226_gram51_run32_eq : (box226_gram51_run0.bind (run (encodedSigns sides) 11 0xb097b095978575939083985380537382708298b187b1)) = box226_gram51_run32 := by decide +kernel

private theorem box226_gram51_run : box226_gram1_right.bind (run (encodedSigns sides) 43 0xb097b095978575939083985380537382708298b187b180a1b8919781b8719871b571b071a8615061534175316531a031872173106310b1a881a6809571a43154b0a3b89391839853a153a7b1435153416021a1302130) = box226_gram51_run32 :=
  run_from_eq (encodedSigns sides) 32 11 0xb097b095978575939083985380537382708298b187b180a1b8919781b8719871b571b071a8615061534175316531a031872173106310b1a881a6809571a43154b0a3b89391839853a153a7b1435153416021a1302130 box226_gram51_run0_eq (box226_gram51_run32_eq)

def box226_gram51 : Tree 12 := .close 43 0xb097b095978575939083985380537382708298b187b180a1b8919781b8719871b571b071a8615061534175316531a031872173106310b1a881a6809571a43154b0a3b89391839853a153a7b1435153416021a1302130
theorem box226_gram51_checked : box226_gram51.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram1_right = true :=
  Tree.checkToFrom_close_eq box226_gram51_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
