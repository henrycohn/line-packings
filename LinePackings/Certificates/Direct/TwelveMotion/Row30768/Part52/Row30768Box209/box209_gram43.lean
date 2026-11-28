module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.Bounds

/-! # Motion replay on coherence interval 209
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box209_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram1_right.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280a15061765143515341a73175316531a0317310631071a43154a153a7b1435153416021a1302130))).map Grid.toRows)
private def box209_gram43_run0 : Option (Grid 12) := box209_gram43_run0Rows.map Grid.ofRows
private theorem box209_gram43_run0_eq : (box209_gram1_right.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280a15061765143515341a73175316531a0317310631071a43154a153a7b1435153416021a1302130)) = box209_gram43_run0 := by decide +kernel

private def box209_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram43_run0.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280a15061765143515341a73175316531a0317310631071a4))).map Grid.toRows)
private def box209_gram43_run8 : Option (Grid 12) := box209_gram43_run8Rows.map Grid.ofRows
private theorem box209_gram43_run8_eq : (box209_gram43_run0.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280a15061765143515341a73175316531a0317310631071a4)) = box209_gram43_run8 := by decide +kernel

private def box209_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram43_run8.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280a1506176514351))).map Grid.toRows)
private def box209_gram43_run16 : Option (Grid 12) := box209_gram43_run16Rows.map Grid.ofRows
private theorem box209_gram43_run16_eq : (box209_gram43_run8.bind (run (encodedSigns sides) 8 0x73517590731071a43154908398538053706280a1506176514351)) = box209_gram43_run16 := by decide +kernel

private def box209_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram43_run16.bind (run (encodedSigns sides) 5 0x73517590731071a43154))).map Grid.toRows)
private def box209_gram43_run24 : Option (Grid 12) := box209_gram43_run24Rows.map Grid.ofRows
private theorem box209_gram43_run24_eq : (box209_gram43_run16.bind (run (encodedSigns sides) 5 0x73517590731071a43154)) = box209_gram43_run24 := by decide +kernel

private theorem box209_gram43_run : box209_gram1_right.bind (run (encodedSigns sides) 29 0x73517590731071a43154908398538053706280a15061765143515341a73175316531a0317310631071a43154a153a7b1435153416021a1302130) = box209_gram43_run24 :=
  run_from_eq (encodedSigns sides) 8 21 0x73517590731071a43154908398538053706280a15061765143515341a73175316531a0317310631071a43154a153a7b1435153416021a1302130 box209_gram43_run0_eq (run_from_eq (encodedSigns sides) 8 13 0x73517590731071a43154908398538053706280a15061765143515341a73175316531a0317310631071a4 box209_gram43_run8_eq (run_from_eq (encodedSigns sides) 8 5 0x73517590731071a43154908398538053706280a1506176514351 box209_gram43_run16_eq (box209_gram43_run24_eq)))

def box209_gram43 : Tree 12 := .close 29 0x73517590731071a43154908398538053706280a15061765143515341a73175316531a0317310631071a43154a153a7b1435153416021a1302130
theorem box209_gram43_checked : box209_gram43.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram1_right = true :=
  Tree.checkToFrom_close_eq box209_gram43_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
