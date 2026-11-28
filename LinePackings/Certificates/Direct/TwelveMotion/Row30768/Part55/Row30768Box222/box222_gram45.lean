module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.Bounds

/-! # Motion replay on coherence interval 222
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box222_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram1_right.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154b0a3b893b593918384639853a153a053a7b1635143515341a0316021a1302130))).map Grid.toRows)
private def box222_gram45_run0 : Option (Grid 12) := box222_gram45_run0Rows.map Grid.ofRows
private theorem box222_gram45_run0_eq : (box222_gram1_right.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154b0a3b893b593918384639853a153a053a7b1635143515341a0316021a1302130)) = box222_gram45_run0 := by decide +kernel

private def box222_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram45_run0.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154b0a3b893b593918384639853a153a053))).map Grid.toRows)
private def box222_gram45_run8 : Option (Grid 12) := box222_gram45_run8Rows.map Grid.ofRows
private theorem box222_gram45_run8_eq : (box222_gram45_run0.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154b0a3b893b593918384639853a153a053)) = box222_gram45_run8 := by decide +kernel

private def box222_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram45_run8.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154))).map Grid.toRows)
private def box222_gram45_run16 : Option (Grid 12) := box222_gram45_run16Rows.map Grid.ofRows
private theorem box222_gram45_run16_eq : (box222_gram45_run8.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154)) = box222_gram45_run16 := by decide +kernel

private def box222_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram45_run16.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b57180615061765175415341753165318721))).map Grid.toRows)
private def box222_gram45_run24 : Option (Grid 12) := box222_gram45_run24Rows.map Grid.ofRows
private theorem box222_gram45_run24_eq : (box222_gram45_run16.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b57180615061765175415341753165318721)) = box222_gram45_run24 := by decide +kernel

private def box222_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram45_run24.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b571))).map Grid.toRows)
private def box222_gram45_run32 : Option (Grid 12) := box222_gram45_run32Rows.map Grid.ofRows
private theorem box222_gram45_run32_eq : (box222_gram45_run24.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b571)) = box222_gram45_run32 := by decide +kernel

private def box222_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram45_run32.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853))).map Grid.toRows)
private def box222_gram45_run40 : Option (Grid 12) := box222_gram45_run40Rows.map Grid.ofRows
private theorem box222_gram45_run40_eq : (box222_gram45_run32.bind (run (encodedSigns sides) 8 0x10b7b097b186b0959785759390839853)) = box222_gram45_run40 := by decide +kernel

private theorem box222_gram45_run : box222_gram1_right.bind (run (encodedSigns sides) 48 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154b0a3b893b593918384639853a153a053a7b1635143515341a0316021a1302130) = box222_gram45_run40 :=
  run_from_eq (encodedSigns sides) 8 40 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154b0a3b893b593918384639853a153a053a7b1635143515341a0316021a1302130 box222_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 32 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154b0a3b893b593918384639853a153a053 box222_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 24 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154 box222_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 16 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b57180615061765175415341753165318721 box222_gram45_run24_eq (run_from_eq (encodedSigns sides) 8 8 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b571 box222_gram45_run32_eq (box222_gram45_run40_eq)))))

def box222_gram45 : Tree 12 := .close 48 0x10b7b097b186b0959785759390839853805373828672706287b1b891b871b5718061506176517541534175316531872173106310b1a843a681a671a491843154b0a3b893b593918384639853a153a053a7b1635143515341a0316021a1302130
theorem box222_gram45_checked : box222_gram45.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram1_right = true :=
  Tree.checkToFrom_close_eq box222_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
