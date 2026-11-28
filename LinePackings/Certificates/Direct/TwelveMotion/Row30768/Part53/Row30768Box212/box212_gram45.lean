module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.Bounds

/-! # Motion replay on coherence interval 212
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box212_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box212_gram1_right.bind (run (encodedSigns sides) 8 0x75317590731071a43154908398538053706280a15061765143515341a73175316531a0317310631043a671a43154a153a7b16381435153416021a1302130))).map Grid.toRows)
private def box212_gram45_run0 : Option (Grid 12) := box212_gram45_run0Rows.map Grid.ofRows
private theorem box212_gram45_run0_eq : (box212_gram1_right.bind (run (encodedSigns sides) 8 0x75317590731071a43154908398538053706280a15061765143515341a73175316531a0317310631043a671a43154a153a7b16381435153416021a1302130)) = box212_gram45_run0 := by decide +kernel

private def box212_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box212_gram45_run0.bind (run (encodedSigns sides) 8 0x75317590731071a43154908398538053706280a15061765143515341a73175316531a0317310631043a671a43154))).map Grid.toRows)
private def box212_gram45_run8 : Option (Grid 12) := box212_gram45_run8Rows.map Grid.ofRows
private theorem box212_gram45_run8_eq : (box212_gram45_run0.bind (run (encodedSigns sides) 8 0x75317590731071a43154908398538053706280a15061765143515341a73175316531a0317310631043a671a43154)) = box212_gram45_run8 := by decide +kernel

private def box212_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box212_gram45_run8.bind (run (encodedSigns sides) 8 0x75317590731071a43154908398538053706280a15061765143515341a731))).map Grid.toRows)
private def box212_gram45_run16 : Option (Grid 12) := box212_gram45_run16Rows.map Grid.ofRows
private theorem box212_gram45_run16_eq : (box212_gram45_run8.bind (run (encodedSigns sides) 8 0x75317590731071a43154908398538053706280a15061765143515341a731)) = box212_gram45_run16 := by decide +kernel

private def box212_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box212_gram45_run16.bind (run (encodedSigns sides) 7 0x75317590731071a4315490839853))).map Grid.toRows)
private def box212_gram45_run24 : Option (Grid 12) := box212_gram45_run24Rows.map Grid.ofRows
private theorem box212_gram45_run24_eq : (box212_gram45_run16.bind (run (encodedSigns sides) 7 0x75317590731071a4315490839853)) = box212_gram45_run24 := by decide +kernel

private theorem box212_gram45_run : box212_gram1_right.bind (run (encodedSigns sides) 31 0x75317590731071a43154908398538053706280a15061765143515341a73175316531a0317310631043a671a43154a153a7b16381435153416021a1302130) = box212_gram45_run24 :=
  run_from_eq (encodedSigns sides) 8 23 0x75317590731071a43154908398538053706280a15061765143515341a73175316531a0317310631043a671a43154a153a7b16381435153416021a1302130 box212_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 15 0x75317590731071a43154908398538053706280a15061765143515341a73175316531a0317310631043a671a43154 box212_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 7 0x75317590731071a43154908398538053706280a15061765143515341a731 box212_gram45_run16_eq (box212_gram45_run24_eq)))

def box212_gram45 : Tree 12 := .close 31 0x75317590731071a43154908398538053706280a15061765143515341a73175316531a0317310631043a671a43154a153a7b16381435153416021a1302130
theorem box212_gram45_checked : box212_gram45.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram1_right = true :=
  Tree.checkToFrom_close_eq box212_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
