module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.Bounds

/-! # Motion replay on coherence interval 211
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box211_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box211_gram1_right.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310b1a843a681a671a43154b8939853a1539153a7b16381435153416021a1302130))).map Grid.toRows)
private def box211_gram45_run0 : Option (Grid 12) := box211_gram45_run0Rows.map Grid.ofRows
private theorem box211_gram45_run0_eq : (box211_gram1_right.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310b1a843a681a671a43154b8939853a1539153a7b16381435153416021a1302130)) = box211_gram45_run0 := by decide +kernel

private def box211_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box211_gram45_run0.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310b1a843a681a671a43154b8939853a153))).map Grid.toRows)
private def box211_gram45_run8 : Option (Grid 12) := box211_gram45_run8Rows.map Grid.ofRows
private theorem box211_gram45_run8_eq : (box211_gram45_run0.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310b1a843a681a671a43154b8939853a153)) = box211_gram45_run8 := by decide +kernel

private def box211_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box211_gram45_run8.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310))).map Grid.toRows)
private def box211_gram45_run16 : Option (Grid 12) := box211_gram45_run16Rows.map Grid.ofRows
private theorem box211_gram45_run16_eq : (box211_gram45_run8.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310)) = box211_gram45_run16 := by decide +kernel

private def box211_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box211_gram45_run16.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672706287b180a1b8915061765164514351))).map Grid.toRows)
private def box211_gram45_run24 : Option (Grid 12) := box211_gram45_run24Rows.map Grid.ofRows
private theorem box211_gram45_run24_eq : (box211_gram45_run16.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672706287b180a1b8915061765164514351)) = box211_gram45_run24 := by decide +kernel

private def box211_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box211_gram45_run24.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672))).map Grid.toRows)
private def box211_gram45_run32 : Option (Grid 12) := box211_gram45_run32Rows.map Grid.ofRows
private theorem box211_gram45_run32_eq : (box211_gram45_run24.bind (run (encodedSigns sides) 8 0x75317590314073104097948571a490838463985380538672)) = box211_gram45_run32 := by decide +kernel

private def box211_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box211_gram45_run32.bind (run (encodedSigns sides) 4 0x7531759031407310))).map Grid.toRows)
private def box211_gram45_run40 : Option (Grid 12) := box211_gram45_run40Rows.map Grid.ofRows
private theorem box211_gram45_run40_eq : (box211_gram45_run32.bind (run (encodedSigns sides) 4 0x7531759031407310)) = box211_gram45_run40 := by decide +kernel

private theorem box211_gram45_run : box211_gram1_right.bind (run (encodedSigns sides) 44 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310b1a843a681a671a43154b8939853a1539153a7b16381435153416021a1302130) = box211_gram45_run40 :=
  run_from_eq (encodedSigns sides) 8 36 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310b1a843a681a671a43154b8939853a1539153a7b16381435153416021a1302130 box211_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 28 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310b1a843a681a671a43154b8939853a153 box211_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 20 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310 box211_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 12 0x75317590314073104097948571a490838463985380538672706287b180a1b8915061765164514351 box211_gram45_run24_eq (run_from_eq (encodedSigns sides) 8 4 0x75317590314073104097948571a490838463985380538672 box211_gram45_run32_eq (box211_gram45_run40_eq)))))

def box211_gram45 : Tree 12 := .close 44 0x75317590314073104097948571a490838463985380538672706287b180a1b89150617651645143515341a731753165314031872173106310b1a843a681a671a43154b8939853a1539153a7b16381435153416021a1302130
theorem box211_gram45_checked : box211_gram45.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram1_right = true :=
  Tree.checkToFrom_close_eq box211_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
