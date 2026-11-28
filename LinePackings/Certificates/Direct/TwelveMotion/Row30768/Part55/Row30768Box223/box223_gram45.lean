module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box223.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box223.Bounds

/-! # Motion replay on coherence interval 223
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box223_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram1_right.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a843a681a671a43154b89391839853a1538053a7b16381435153416021a1302130))).map Grid.toRows)
private def box223_gram45_run0 : Option (Grid 12) := box223_gram45_run0Rows.map Grid.ofRows
private theorem box223_gram45_run0_eq : (box223_gram1_right.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a843a681a671a43154b89391839853a1538053a7b16381435153416021a1302130)) = box223_gram45_run0 := by decide +kernel

private def box223_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram45_run0.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a843a681a671a43154b89391839853a153))).map Grid.toRows)
private def box223_gram45_run8 : Option (Grid 12) := box223_gram45_run8Rows.map Grid.ofRows
private theorem box223_gram45_run8_eq : (box223_gram45_run0.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a843a681a671a43154b89391839853a153)) = box223_gram45_run8 := by decide +kernel

private def box223_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram45_run8.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a8))).map Grid.toRows)
private def box223_gram45_run16 : Option (Grid 12) := box223_gram45_run16Rows.map Grid.ofRows
private theorem box223_gram45_run16_eq : (box223_gram45_run8.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a8)) = box223_gram45_run16 := by decide +kernel

private def box223_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram45_run16.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a731))).map Grid.toRows)
private def box223_gram45_run24 : Option (Grid 12) := box223_gram45_run24Rows.map Grid.ofRows
private theorem box223_gram45_run24_eq : (box223_gram45_run16.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a731)) = box223_gram45_run24 := by decide +kernel

private def box223_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram45_run24.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b1))).map Grid.toRows)
private def box223_gram45_run32 : Option (Grid 12) := box223_gram45_run32Rows.map Grid.ofRows
private theorem box223_gram45_run32_eq : (box223_gram45_run24.bind (run (encodedSigns sides) 8 0xb197b1869785918571a47593918398537382867298b1)) = box223_gram45_run32 := by decide +kernel

private def box223_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram45_run32.bind (run (encodedSigns sides) 3 0xb197b1869785))).map Grid.toRows)
private def box223_gram45_run40 : Option (Grid 12) := box223_gram45_run40Rows.map Grid.ofRows
private theorem box223_gram45_run40_eq : (box223_gram45_run32.bind (run (encodedSigns sides) 3 0xb197b1869785)) = box223_gram45_run40 := by decide +kernel

private theorem box223_gram45_run : box223_gram1_right.bind (run (encodedSigns sides) 43 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a843a681a671a43154b89391839853a1538053a7b16381435153416021a1302130) = box223_gram45_run40 :=
  run_from_eq (encodedSigns sides) 8 35 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a843a681a671a43154b89391839853a1538053a7b16381435153416021a1302130 box223_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 27 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a843a681a671a43154b89391839853a153 box223_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 19 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a8 box223_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 11 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a731 box223_gram45_run24_eq (run_from_eq (encodedSigns sides) 8 3 0xb197b1869785918571a47593918398537382867298b1 box223_gram45_run32_eq (box223_gram45_run40_eq)))))

def box223_gram45 : Tree 12 := .close 43 0xb197b1869785918571a47593918398537382867298b187b1b8919781b871987176515341a7317531653187218790917073106310b1a843a681a671a43154b89391839853a1538053a7b16381435153416021a1302130
theorem box223_gram45_checked : box223_gram45.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram1_right = true :=
  Tree.checkToFrom_close_eq box223_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
