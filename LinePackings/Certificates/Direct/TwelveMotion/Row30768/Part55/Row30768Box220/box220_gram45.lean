module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.Bounds

/-! # Motion replay on coherence interval 220
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box220_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram1_right.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a681a671a43154b0a3b89391839853a1538053a7b16381435153416021a1302130))).map Grid.toRows)
private def box220_gram45_run0 : Option (Grid 12) := box220_gram45_run0Rows.map Grid.ofRows
private theorem box220_gram45_run0_eq : (box220_gram1_right.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a681a671a43154b0a3b89391839853a1538053a7b16381435153416021a1302130)) = box220_gram45_run0 := by decide +kernel

private def box220_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram45_run0.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a681a671a43154b0a3b89391839853a153))).map Grid.toRows)
private def box220_gram45_run8 : Option (Grid 12) := box220_gram45_run8Rows.map Grid.ofRows
private theorem box220_gram45_run8_eq : (box220_gram45_run0.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a681a671a43154b0a3b89391839853a153)) = box220_gram45_run8 := by decide +kernel

private def box220_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram45_run8.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a6))).map Grid.toRows)
private def box220_gram45_run16 : Option (Grid 12) := box220_gram45_run16Rows.map Grid.ofRows
private theorem box220_gram45_run16_eq : (box220_gram45_run8.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a6)) = box220_gram45_run16 := by decide +kernel

private def box220_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram45_run16.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531))).map Grid.toRows)
private def box220_gram45_run24 : Option (Grid 12) := box220_gram45_run24Rows.map Grid.ofRows
private theorem box220_gram45_run24_eq : (box220_gram45_run16.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531)) = box220_gram45_run24 := by decide +kernel

private def box220_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram45_run24.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871))).map Grid.toRows)
private def box220_gram45_run32 : Option (Grid 12) := box220_gram45_run32Rows.map Grid.ofRows
private theorem box220_gram45_run32_eq : (box220_gram45_run24.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871)) = box220_gram45_run32 := by decide +kernel

private def box220_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram45_run32.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a475939083985380537382))).map Grid.toRows)
private def box220_gram45_run40 : Option (Grid 12) := box220_gram45_run40Rows.map Grid.ofRows
private theorem box220_gram45_run40_eq : (box220_gram45_run32.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a475939083985380537382)) = box220_gram45_run40 := by decide +kernel

private def box220_gram45_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram45_run40.bind (run (encodedSigns sides) 3 0x10b7b097b186))).map Grid.toRows)
private def box220_gram45_run48 : Option (Grid 12) := box220_gram45_run48Rows.map Grid.ofRows
private theorem box220_gram45_run48_eq : (box220_gram45_run40.bind (run (encodedSigns sides) 3 0x10b7b097b186)) = box220_gram45_run48 := by decide +kernel

private theorem box220_gram45_run : box220_gram1_right.bind (run (encodedSigns sides) 51 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a681a671a43154b0a3b89391839853a1538053a7b16381435153416021a1302130) = box220_gram45_run48 :=
  run_from_eq (encodedSigns sides) 8 43 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a681a671a43154b0a3b89391839853a1538053a7b16381435153416021a1302130 box220_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 35 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a681a671a43154b0a3b89391839853a153 box220_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 27 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a6 box220_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 19 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531 box220_gram45_run24_eq (run_from_eq (encodedSigns sides) 8 11 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871 box220_gram45_run32_eq (run_from_eq (encodedSigns sides) 8 3 0x10b7b097b186b095978571a475939083985380537382 box220_gram45_run40_eq (box220_gram45_run48_eq))))))

def box220_gram45 : Tree 12 := .close 51 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b8919781b8719871b571b0715061765175415341a7317531653187218790917073106310b1a843a681a671a43154b0a3b89391839853a1538053a7b16381435153416021a1302130
theorem box220_gram45_checked : box220_gram45.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram1_right = true :=
  Tree.checkToFrom_close_eq box220_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
