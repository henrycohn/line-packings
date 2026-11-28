module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.Bounds

/-! # Motion replay on coherence interval 200
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box200_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram1_right.bind (run (encodedSigns sides) 8 0x975353717351753175903150731071a490839853805370628061506176515341a731753165317310631081a671a43154a153a7b143516021a1302130))).map Grid.toRows)
private def box200_gram35_run0 : Option (Grid 12) := box200_gram35_run0Rows.map Grid.ofRows
private theorem box200_gram35_run0_eq : (box200_gram1_right.bind (run (encodedSigns sides) 8 0x975353717351753175903150731071a490839853805370628061506176515341a731753165317310631081a671a43154a153a7b143516021a1302130)) = box200_gram35_run0 := by decide +kernel

private def box200_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram35_run0.bind (run (encodedSigns sides) 8 0x975353717351753175903150731071a490839853805370628061506176515341a731753165317310631081a6))).map Grid.toRows)
private def box200_gram35_run8 : Option (Grid 12) := box200_gram35_run8Rows.map Grid.ofRows
private theorem box200_gram35_run8_eq : (box200_gram35_run0.bind (run (encodedSigns sides) 8 0x975353717351753175903150731071a490839853805370628061506176515341a731753165317310631081a6)) = box200_gram35_run8 := by decide +kernel

private def box200_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram35_run8.bind (run (encodedSigns sides) 8 0x975353717351753175903150731071a4908398538053706280615061))).map Grid.toRows)
private def box200_gram35_run16 : Option (Grid 12) := box200_gram35_run16Rows.map Grid.ofRows
private theorem box200_gram35_run16_eq : (box200_gram35_run8.bind (run (encodedSigns sides) 8 0x975353717351753175903150731071a4908398538053706280615061)) = box200_gram35_run16 := by decide +kernel

private def box200_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram35_run16.bind (run (encodedSigns sides) 6 0x975353717351753175903150))).map Grid.toRows)
private def box200_gram35_run24 : Option (Grid 12) := box200_gram35_run24Rows.map Grid.ofRows
private theorem box200_gram35_run24_eq : (box200_gram35_run16.bind (run (encodedSigns sides) 6 0x975353717351753175903150)) = box200_gram35_run24 := by decide +kernel

private theorem box200_gram35_run : box200_gram1_right.bind (run (encodedSigns sides) 30 0x975353717351753175903150731071a490839853805370628061506176515341a731753165317310631081a671a43154a153a7b143516021a1302130) = box200_gram35_run24 :=
  run_from_eq (encodedSigns sides) 8 22 0x975353717351753175903150731071a490839853805370628061506176515341a731753165317310631081a671a43154a153a7b143516021a1302130 box200_gram35_run0_eq (run_from_eq (encodedSigns sides) 8 14 0x975353717351753175903150731071a490839853805370628061506176515341a731753165317310631081a6 box200_gram35_run8_eq (run_from_eq (encodedSigns sides) 8 6 0x975353717351753175903150731071a4908398538053706280615061 box200_gram35_run16_eq (box200_gram35_run24_eq)))

def box200_gram35 : Tree 12 := .close 30 0x975353717351753175903150731071a490839853805370628061506176515341a731753165317310631081a671a43154a153a7b143516021a1302130
theorem box200_gram35_checked : box200_gram35.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram1_right = true :=
  Tree.checkToFrom_close_eq box200_gram35_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
