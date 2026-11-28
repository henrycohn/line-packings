module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box214.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box214.Bounds

/-! # Motion replay on coherence interval 214
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box214_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram1_right.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130))).map Grid.toRows)
private def box214_gram45_run0 : Option (Grid 12) := box214_gram45_run0Rows.map Grid.ofRows
private theorem box214_gram45_run0_eq : (box214_gram1_right.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130)) = box214_gram45_run0 := by decide +kernel

private def box214_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram45_run0.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310b1a843a681a671a43154b89391839853))).map Grid.toRows)
private def box214_gram45_run8 : Option (Grid 12) := box214_gram45_run8Rows.map Grid.ofRows
private theorem box214_gram45_run8_eq : (box214_gram45_run0.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310b1a843a681a671a43154b89391839853)) = box214_gram45_run8 := by decide +kernel

private def box214_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram45_run8.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310))).map Grid.toRows)
private def box214_gram45_run16 : Option (Grid 12) := box214_gram45_run16Rows.map Grid.ofRows
private theorem box214_gram45_run16_eq : (box214_gram45_run8.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310)) = box214_gram45_run16 := by decide +kernel

private def box214_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram45_run16.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672706287b180a1b891b871506176516451))).map Grid.toRows)
private def box214_gram45_run24 : Option (Grid 12) := box214_gram45_run24Rows.map Grid.ofRows
private theorem box214_gram45_run24_eq : (box214_gram45_run16.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672706287b180a1b891b871506176516451)) = box214_gram45_run24 := by decide +kernel

private def box214_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram45_run24.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672))).map Grid.toRows)
private def box214_gram45_run32 : Option (Grid 12) := box214_gram45_run32Rows.map Grid.ofRows
private theorem box214_gram45_run32_eq : (box214_gram45_run24.bind (run (encodedSigns sides) 8 0x5431314043104097948590838463985380538672)) = box214_gram45_run32 := by decide +kernel

private def box214_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram45_run32.bind (run (encodedSigns sides) 2 0x54313140))).map Grid.toRows)
private def box214_gram45_run40 : Option (Grid 12) := box214_gram45_run40Rows.map Grid.ofRows
private theorem box214_gram45_run40_eq : (box214_gram45_run32.bind (run (encodedSigns sides) 2 0x54313140)) = box214_gram45_run40 := by decide +kernel

private theorem box214_gram45_run : box214_gram1_right.bind (run (encodedSigns sides) 42 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130) = box214_gram45_run40 :=
  run_from_eq (encodedSigns sides) 8 34 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130 box214_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 26 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310b1a843a681a671a43154b89391839853 box214_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 18 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310 box214_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 10 0x5431314043104097948590838463985380538672706287b180a1b891b871506176516451 box214_gram45_run24_eq (run_from_eq (encodedSigns sides) 8 2 0x5431314043104097948590838463985380538672 box214_gram45_run32_eq (box214_gram45_run40_eq)))))

def box214_gram45 : Tree 12 := .close 42 0x5431314043104097948590838463985380538672706287b180a1b891b87150617651645143515341753165314031872173106310b1a843a681a671a43154b89391839853a153a7b16381435153416021a1302130
theorem box214_gram45_checked : box214_gram45.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram1_right = true :=
  Tree.checkToFrom_close_eq box214_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
