module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box218.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box218.Bounds

/-! # Motion replay on coherence interval 218
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box218_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram1_right.bind (run (encodedSigns sides) 8 0xb19891b7b18697857593918398537382867287b1b891b8717651534175316531872173106310b1a881a671a491843154b89391839853a153a7b1435153416021a1302130))).map Grid.toRows)
private def box218_gram45_run0 : Option (Grid 12) := box218_gram45_run0Rows.map Grid.ofRows
private theorem box218_gram45_run0_eq : (box218_gram1_right.bind (run (encodedSigns sides) 8 0xb19891b7b18697857593918398537382867287b1b891b8717651534175316531872173106310b1a881a671a491843154b89391839853a153a7b1435153416021a1302130)) = box218_gram45_run0 := by decide +kernel

private def box218_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram45_run0.bind (run (encodedSigns sides) 8 0xb19891b7b18697857593918398537382867287b1b891b8717651534175316531872173106310b1a881a671a491843154b8939183))).map Grid.toRows)
private def box218_gram45_run8 : Option (Grid 12) := box218_gram45_run8Rows.map Grid.ofRows
private theorem box218_gram45_run8_eq : (box218_gram45_run0.bind (run (encodedSigns sides) 8 0xb19891b7b18697857593918398537382867287b1b891b8717651534175316531872173106310b1a881a671a491843154b8939183)) = box218_gram45_run8 := by decide +kernel

private def box218_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram45_run8.bind (run (encodedSigns sides) 8 0xb19891b7b18697857593918398537382867287b1b891b871765153417531653187217310))).map Grid.toRows)
private def box218_gram45_run16 : Option (Grid 12) := box218_gram45_run16Rows.map Grid.ofRows
private theorem box218_gram45_run16_eq : (box218_gram45_run8.bind (run (encodedSigns sides) 8 0xb19891b7b18697857593918398537382867287b1b891b871765153417531653187217310)) = box218_gram45_run16 := by decide +kernel

private def box218_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram45_run16.bind (run (encodedSigns sides) 8 0xb19891b7b18697857593918398537382867287b1))).map Grid.toRows)
private def box218_gram45_run24 : Option (Grid 12) := box218_gram45_run24Rows.map Grid.ofRows
private theorem box218_gram45_run24_eq : (box218_gram45_run16.bind (run (encodedSigns sides) 8 0xb19891b7b18697857593918398537382867287b1)) = box218_gram45_run24 := by decide +kernel

private def box218_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram45_run24.bind (run (encodedSigns sides) 2 0xb19891b7))).map Grid.toRows)
private def box218_gram45_run32 : Option (Grid 12) := box218_gram45_run32Rows.map Grid.ofRows
private theorem box218_gram45_run32_eq : (box218_gram45_run24.bind (run (encodedSigns sides) 2 0xb19891b7)) = box218_gram45_run32 := by decide +kernel

private theorem box218_gram45_run : box218_gram1_right.bind (run (encodedSigns sides) 34 0xb19891b7b18697857593918398537382867287b1b891b8717651534175316531872173106310b1a881a671a491843154b89391839853a153a7b1435153416021a1302130) = box218_gram45_run32 :=
  run_from_eq (encodedSigns sides) 8 26 0xb19891b7b18697857593918398537382867287b1b891b8717651534175316531872173106310b1a881a671a491843154b89391839853a153a7b1435153416021a1302130 box218_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 18 0xb19891b7b18697857593918398537382867287b1b891b8717651534175316531872173106310b1a881a671a491843154b8939183 box218_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 10 0xb19891b7b18697857593918398537382867287b1b891b871765153417531653187217310 box218_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 2 0xb19891b7b18697857593918398537382867287b1 box218_gram45_run24_eq (box218_gram45_run32_eq))))

def box218_gram45 : Tree 12 := .close 34 0xb19891b7b18697857593918398537382867287b1b891b8717651534175316531872173106310b1a881a671a491843154b89391839853a153a7b1435153416021a1302130
theorem box218_gram45_checked : box218_gram45.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram1_right = true :=
  Tree.checkToFrom_close_eq box218_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
