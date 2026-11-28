module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.Bounds

/-! # Motion replay on coherence interval 221
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box221_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram1_right.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a671a491843154b0a3b893918384639853a153a7b16351435153416021a1302130))).map Grid.toRows)
private def box221_gram45_run0 : Option (Grid 12) := box221_gram45_run0Rows.map Grid.ofRows
private theorem box221_gram45_run0_eq : (box221_gram1_right.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a671a491843154b0a3b893918384639853a153a7b16351435153416021a1302130)) = box221_gram45_run0 := by decide +kernel

private def box221_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram45_run0.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a671a491843154b0a3b893918384639853))).map Grid.toRows)
private def box221_gram45_run8 : Option (Grid 12) := box221_gram45_run8Rows.map Grid.ofRows
private theorem box221_gram45_run8_eq : (box221_gram45_run0.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a671a491843154b0a3b893918384639853)) = box221_gram45_run8 := by decide +kernel

private def box221_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram45_run8.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a6))).map Grid.toRows)
private def box221_gram45_run16 : Option (Grid 12) := box221_gram45_run16Rows.map Grid.ofRows
private theorem box221_gram45_run16_eq : (box221_gram45_run8.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a6)) = box221_gram45_run16 := by decide +kernel

private def box221_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram45_run16.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a731))).map Grid.toRows)
private def box221_gram45_run24 : Option (Grid 12) := box221_gram45_run24Rows.map Grid.ofRows
private theorem box221_gram45_run24_eq : (box221_gram45_run16.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a731)) = box221_gram45_run24 := by decide +kernel

private def box221_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram45_run24.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891))).map Grid.toRows)
private def box221_gram45_run32 : Option (Grid 12) := box221_gram45_run32Rows.map Grid.ofRows
private theorem box221_gram45_run32_eq : (box221_gram45_run24.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891)) = box221_gram45_run32 := by decide +kernel

private def box221_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram45_run32.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a475939083))).map Grid.toRows)
private def box221_gram45_run40 : Option (Grid 12) := box221_gram45_run40Rows.map Grid.ofRows
private theorem box221_gram45_run40_eq : (box221_gram45_run32.bind (run (encodedSigns sides) 8 0x10b7b097b186b095978571a475939083)) = box221_gram45_run40 := by decide +kernel

private theorem box221_gram45_run : box221_gram1_right.bind (run (encodedSigns sides) 48 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a671a491843154b0a3b893918384639853a153a7b16351435153416021a1302130) = box221_gram45_run40 :=
  run_from_eq (encodedSigns sides) 8 40 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a671a491843154b0a3b893918384639853a153a7b16351435153416021a1302130 box221_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 32 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a671a491843154b0a3b893918384639853 box221_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 24 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a6 box221_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 16 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a731 box221_gram45_run24_eq (run_from_eq (encodedSigns sides) 8 8 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891 box221_gram45_run32_eq (box221_gram45_run40_eq)))))

def box221_gram45 : Tree 12 := .close 48 0x10b7b097b186b095978571a4759390839853805373828672706287b180a1b891b871b571b0715061765175415341a73175316531872173106310b1a843a681a671a491843154b0a3b893918384639853a153a7b16351435153416021a1302130
theorem box221_gram45_checked : box221_gram45.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram1_right = true :=
  Tree.checkToFrom_close_eq box221_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
