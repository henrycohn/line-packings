module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

/-! # Motion replay on coherence interval 217
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box217_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram1_right.bind (run (encodedSigns sides) 8 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a843a681a671a491843154b89391839853a153a7b16381435153416021a1302130))).map Grid.toRows)
private def box217_gram45_run0 : Option (Grid 12) := box217_gram45_run0Rows.map Grid.ofRows
private theorem box217_gram45_run0_eq : (box217_gram1_right.bind (run (encodedSigns sides) 8 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a843a681a671a491843154b89391839853a153a7b16381435153416021a1302130)) = box217_gram45_run0 := by decide +kernel

private def box217_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram45_run0.bind (run (encodedSigns sides) 8 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a843a681a671a491843154b89391839853))).map Grid.toRows)
private def box217_gram45_run8 : Option (Grid 12) := box217_gram45_run8Rows.map Grid.ofRows
private theorem box217_gram45_run8_eq : (box217_gram45_run0.bind (run (encodedSigns sides) 8 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a843a681a671a491843154b89391839853)) = box217_gram45_run8 := by decide +kernel

private def box217_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram45_run8.bind (run (encodedSigns sides) 8 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a8))).map Grid.toRows)
private def box217_gram45_run16 : Option (Grid 12) := box217_gram45_run16Rows.map Grid.ofRows
private theorem box217_gram45_run16_eq : (box217_gram45_run8.bind (run (encodedSigns sides) 8 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a8)) = box217_gram45_run16 := by decide +kernel

private def box217_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram45_run16.bind (run (encodedSigns sides) 8 0xb19891b7b186978571a47593918398537382867287b1b8919781b8717651))).map Grid.toRows)
private def box217_gram45_run24 : Option (Grid 12) := box217_gram45_run24Rows.map Grid.ofRows
private theorem box217_gram45_run24_eq : (box217_gram45_run16.bind (run (encodedSigns sides) 8 0xb19891b7b186978571a47593918398537382867287b1b8919781b8717651)) = box217_gram45_run24 := by decide +kernel

private def box217_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram45_run24.bind (run (encodedSigns sides) 7 0xb19891b7b186978571a475939183))).map Grid.toRows)
private def box217_gram45_run32 : Option (Grid 12) := box217_gram45_run32Rows.map Grid.ofRows
private theorem box217_gram45_run32_eq : (box217_gram45_run24.bind (run (encodedSigns sides) 7 0xb19891b7b186978571a475939183)) = box217_gram45_run32 := by decide +kernel

private theorem box217_gram45_run : box217_gram1_right.bind (run (encodedSigns sides) 39 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a843a681a671a491843154b89391839853a153a7b16381435153416021a1302130) = box217_gram45_run32 :=
  run_from_eq (encodedSigns sides) 8 31 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a843a681a671a491843154b89391839853a153a7b16381435153416021a1302130 box217_gram45_run0_eq (run_from_eq (encodedSigns sides) 8 23 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a843a681a671a491843154b89391839853 box217_gram45_run8_eq (run_from_eq (encodedSigns sides) 8 15 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a8 box217_gram45_run16_eq (run_from_eq (encodedSigns sides) 8 7 0xb19891b7b186978571a47593918398537382867287b1b8919781b8717651 box217_gram45_run24_eq (box217_gram45_run32_eq))))

def box217_gram45 : Tree 12 := .close 39 0xb19891b7b186978571a47593918398537382867287b1b8919781b87176515341a73175316531872173106310b1a843a681a671a491843154b89391839853a153a7b16381435153416021a1302130
theorem box217_gram45_checked : box217_gram45.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram1_right = true :=
  Tree.checkToFrom_close_eq box217_gram45_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
