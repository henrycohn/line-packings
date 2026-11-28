module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.Bounds

/-! # Motion replay on coherence interval 210
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box210_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram1_right.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280615061765143515341a731753165317310631081a671a43154a153a7b143516021a1302130))).map Grid.toRows)
private def box210_gram45_run0 : Option (Grid 12) := box210_gram45_run0Rows.map Grid.ofRows
private theorem box210_gram45_run0_eq : (box210_gram1_right.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280615061765143515341a731753165317310631081a671a43154a153a7b143516021a1302130)) = box210_gram45_run0 := by decide +kernel

private def box210_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram45_run0.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280615061765143515341a731753165317310631081a6))).map Grid.toRows)
private def box210_gram45_run8 : Option (Grid 12) := box210_gram45_run8Rows.map Grid.ofRows
private theorem box210_gram45_run8_eq : (box210_gram45_run0.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280615061765143515341a731753165317310631081a6)) = box210_gram45_run8 := by decide +kernel

private def box210_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram45_run8.bind (run (encodedSigns sides) 8 0x73517590731071a431549083985380537062806150617651))).map Grid.toRows)
private def box210_gram45_run16 : Option (Grid 12) := box210_gram45_run16Rows.map Grid.ofRows
private theorem box210_gram45_run16_eq : (box210_gram45_run8.bind (run (encodedSigns sides) 8 0x73517590731071a431549083985380537062806150617651)) = box210_gram45_run16 := by decide +kernel

private def box210_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram45_run16.bind (run (encodedSigns sides) 4 0x73517590731071a4))).map Grid.toRows)
private def box210_gram45_run24 : Option (Grid 12) := box210_gram45_run24Rows.map Grid.ofRows
private theorem box210_gram45_run24_eq : (box210_gram45_run16.bind (run (encodedSigns sides) 4 0x73517590731071a4)) = box210_gram45_run24 := by decide +kernel

private theorem box210_gram45_run : box210_gram1_right.bind (run (encodedSigns sides) 28 0x73517590731071a43154908398538053706280615061765143515341a731753165317310631081a671a43154a153a7b143516021a1302130) = box210_gram45_run24 :=
  run_from_eq (encodedSigns sides) 8 20 0x73517590731071a43154908398538053706280615061765143515341a731753165317310631081a671a43154a153a7b143516021a1302130 box210_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 12 0x73517590731071a43154908398538053706280615061765143515341a731753165317310631081a6 box210_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 4 0x73517590731071a431549083985380537062806150617651 box210_gram45_run16_eq (box210_gram45_run24_eq)))

def box210_gram45 : Tree 12 := .close 28 0x73517590731071a43154908398538053706280615061765143515341a731753165317310631081a671a43154a153a7b143516021a1302130
theorem box210_gram45_checked : box210_gram45.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram1_right = true :=
  Tree.checkToFrom_close_eq box210_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
