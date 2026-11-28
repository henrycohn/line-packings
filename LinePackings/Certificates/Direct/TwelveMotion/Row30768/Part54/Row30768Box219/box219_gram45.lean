module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box219.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box219.Bounds

/-! # Motion replay on coherence interval 219
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box219_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram1_right.bind (run (encodedSigns sides) 8 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310b1a843a681a671a43154b89391839853a153a7b16351435153416021a1302130))).map Grid.toRows)
private def box219_gram45_run0 : Option (Grid 12) := box219_gram45_run0Rows.map Grid.ofRows
private theorem box219_gram45_run0_eq : (box219_gram1_right.bind (run (encodedSigns sides) 8 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310b1a843a681a671a43154b89391839853a153a7b16351435153416021a1302130)) = box219_gram45_run0 := by decide +kernel

private def box219_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram45_run0.bind (run (encodedSigns sides) 8 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310b1a843a681a671a43154b89391839853))).map Grid.toRows)
private def box219_gram45_run8 : Option (Grid 12) := box219_gram45_run8Rows.map Grid.ofRows
private theorem box219_gram45_run8_eq : (box219_gram45_run0.bind (run (encodedSigns sides) 8 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310b1a843a681a671a43154b89391839853)) = box219_gram45_run8 := by decide +kernel

private def box219_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram45_run8.bind (run (encodedSigns sides) 8 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310))).map Grid.toRows)
private def box219_gram45_run16 : Option (Grid 12) := box219_gram45_run16Rows.map Grid.ofRows
private theorem box219_gram45_run16_eq : (box219_gram45_run8.bind (run (encodedSigns sides) 8 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310)) = box219_gram45_run16 := by decide +kernel

private def box219_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram45_run16.bind (run (encodedSigns sides) 8 0x91b7b18697859185759398537382867287b1b8919781b871))).map Grid.toRows)
private def box219_gram45_run24 : Option (Grid 12) := box219_gram45_run24Rows.map Grid.ofRows
private theorem box219_gram45_run24_eq : (box219_gram45_run16.bind (run (encodedSigns sides) 8 0x91b7b18697859185759398537382867287b1b8919781b871)) = box219_gram45_run24 := by decide +kernel

private def box219_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram45_run24.bind (run (encodedSigns sides) 4 0x91b7b18697859185))).map Grid.toRows)
private def box219_gram45_run32 : Option (Grid 12) := box219_gram45_run32Rows.map Grid.ofRows
private theorem box219_gram45_run32_eq : (box219_gram45_run24.bind (run (encodedSigns sides) 4 0x91b7b18697859185)) = box219_gram45_run32 := by decide +kernel

private theorem box219_gram45_run : box219_gram1_right.bind (run (encodedSigns sides) 36 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310b1a843a681a671a43154b89391839853a153a7b16351435153416021a1302130) = box219_gram45_run32 :=
  run_from_eq (encodedSigns sides) 8 28 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310b1a843a681a671a43154b89391839853a153a7b16351435153416021a1302130 box219_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 20 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310b1a843a681a671a43154b89391839853 box219_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 12 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310 box219_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 4 0x91b7b18697859185759398537382867287b1b8919781b871 box219_gram45_run24_eq (box219_gram45_run32_eq))))

def box219_gram45 : Tree 12 := .close 36 0x91b7b18697859185759398537382867287b1b8919781b87176515341753165318721917073106310b1a843a681a671a43154b89391839853a153a7b16351435153416021a1302130
theorem box219_gram45_checked : box219_gram45.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram1_right = true :=
  Tree.checkToFrom_close_eq box219_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
