module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box213.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box213.Bounds

/-! # Motion replay on coherence interval 213
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box213_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram1_right.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130))).map Grid.toRows)
private def box213_gram45_run0 : Option (Grid 12) := box213_gram45_run0Rows.map Grid.ofRows
private theorem box213_gram45_run0_eq : (box213_gram1_right.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130)) = box213_gram45_run0 := by decide +kernel

private def box213_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram45_run0.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310b1a843a681a671a43154b89391839853))).map Grid.toRows)
private def box213_gram45_run8 : Option (Grid 12) := box213_gram45_run8Rows.map Grid.ofRows
private theorem box213_gram45_run8_eq : (box213_gram45_run0.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310b1a843a681a671a43154b89391839853)) = box213_gram45_run8 := by decide +kernel

private def box213_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram45_run8.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310))).map Grid.toRows)
private def box213_gram45_run16 : Option (Grid 12) := box213_gram45_run16Rows.map Grid.ofRows
private theorem box213_gram45_run16_eq : (box213_gram45_run8.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310)) = box213_gram45_run16 := by decide +kernel

private def box213_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram45_run16.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b8715061765164514351))).map Grid.toRows)
private def box213_gram45_run24 : Option (Grid 12) := box213_gram45_run24Rows.map Grid.ofRows
private theorem box213_gram45_run24_eq : (box213_gram45_run16.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b8715061765164514351)) = box213_gram45_run24 := by decide +kernel

private def box213_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram45_run24.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b1))).map Grid.toRows)
private def box213_gram45_run32 : Option (Grid 12) := box213_gram45_run32Rows.map Grid.ofRows
private theorem box213_gram45_run32_eq : (box213_gram45_run24.bind (run (encodedSigns sides) 8 0x5431314043104097978594857593908384639853805373828672706287b1)) = box213_gram45_run32 := by decide +kernel

private def box213_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram45_run32.bind (run (encodedSigns sides) 7 0x5431314043104097978594857593))).map Grid.toRows)
private def box213_gram45_run40 : Option (Grid 12) := box213_gram45_run40Rows.map Grid.ofRows
private theorem box213_gram45_run40_eq : (box213_gram45_run32.bind (run (encodedSigns sides) 7 0x5431314043104097978594857593)) = box213_gram45_run40 := by decide +kernel

private theorem box213_gram45_run : box213_gram1_right.bind (run (encodedSigns sides) 47 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130) = box213_gram45_run40 :=
  run_from_eq (encodedSigns sides) 8 39 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130 box213_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 31 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310b1a843a681a671a43154b89391839853 box213_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 23 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310 box213_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 15 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b8715061765164514351 box213_gram45_run24_eq (run_from_eq (encodedSigns sides) 8 7 0x5431314043104097978594857593908384639853805373828672706287b1 box213_gram45_run32_eq (box213_gram45_run40_eq)))))

def box213_gram45 : Tree 12 := .close 47 0x5431314043104097978594857593908384639853805373828672706287b180a1b8916381b871506176516451435153417531653140318721917073106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130
theorem box213_gram45_checked : box213_gram45.checkToFrom (encodedSigns sides) (finish box213Bounds) box213_gram1_right = true :=
  Tree.checkToFrom_close_eq box213_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
