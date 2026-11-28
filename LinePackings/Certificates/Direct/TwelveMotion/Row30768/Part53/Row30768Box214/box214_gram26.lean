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

private def box214_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram20_right.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a186819573947154a8939183908398538053a14386726381b07194514351763175316431b031))).map Grid.toRows)
private def box214_gram26_run0 : Option (Grid 12) := box214_gram26_run0Rows.map Grid.ofRows
private theorem box214_gram26_run0_eq : (box214_gram20_right.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a186819573947154a8939183908398538053a14386726381b07194514351763175316431b031)) = box214_gram26_run0 := by decide +kernel

private def box214_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram26_run0.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a186819573947154a8939183908398538053a1438672))).map Grid.toRows)
private def box214_gram26_run8 : Option (Grid 12) := box214_gram26_run8Rows.map Grid.ofRows
private theorem box214_gram26_run8_eq : (box214_gram26_run0.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a186819573947154a8939183908398538053a1438672)) = box214_gram26_run8 := by decide +kernel

private def box214_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram26_run8.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a18681957394))).map Grid.toRows)
private def box214_gram26_run16 : Option (Grid 12) := box214_gram26_run16Rows.map Grid.ofRows
private theorem box214_gram26_run16_eq : (box214_gram26_run8.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a18681957394)) = box214_gram26_run16 := by decide +kernel

private def box214_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram26_run16.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a7317631))).map Grid.toRows)
private def box214_gram26_run24 : Option (Grid 12) := box214_gram26_run24Rows.map Grid.ofRows
private theorem box214_gram26_run24_eq : (box214_gram26_run16.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a7317631)) = box214_gram26_run24 := by decide +kernel

private def box214_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram26_run24.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943))).map Grid.toRows)
private def box214_gram26_run32 : Option (Grid 12) := box214_gram26_run32Rows.map Grid.ofRows
private theorem box214_gram26_run32_eq : (box214_gram26_run24.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943)) = box214_gram26_run32 := by decide +kernel

private def box214_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram26_run32.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186))).map Grid.toRows)
private def box214_gram26_run40 : Option (Grid 12) := box214_gram26_run40Rows.map Grid.ofRows
private theorem box214_gram26_run40_eq : (box214_gram26_run32.bind (run (encodedSigns sides) 8 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186)) = box214_gram26_run40 := by decide +kernel

private def box214_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram26_run40.bind (run (encodedSigns sides) 6 0xa8b6b8a6a893a9438672b8a1))).map Grid.toRows)
private def box214_gram26_run48 : Option (Grid 12) := box214_gram26_run48Rows.map Grid.ofRows
private theorem box214_gram26_run48_eq : (box214_gram26_run40.bind (run (encodedSigns sides) 6 0xa8b6b8a6a893a9438672b8a1)) = box214_gram26_run48 := by decide +kernel

private theorem box214_gram26_run : box214_gram20_right.bind (run (encodedSigns sides) 54 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a186819573947154a8939183908398538053a14386726381b07194514351763175316431b031) = box214_gram26_run48 :=
  run_from_eq (encodedSigns sides) 8 46 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a186819573947154a8939183908398538053a14386726381b07194514351763175316431b031 box214_gram26_run0_eq (run_from_eq (encodedSigns sides) 8 38 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a186819573947154a8939183908398538053a1438672 box214_gram26_run8_eq (run_from_eq (encodedSigns sides) 8 30 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a18681957394 box214_gram26_run16_eq (run_from_eq (encodedSigns sides) 8 22 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a7317631 box214_gram26_run24_eq (run_from_eq (encodedSigns sides) 8 14 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943 box214_gram26_run32_eq (run_from_eq (encodedSigns sides) 8 6 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186 box214_gram26_run40_eq (box214_gram26_run48_eq))))))

def box214_gram26 : Tree 12 := .close 54 0xa8b6b8a6a893a9438672b8a1a681b86194517631a6b8b1a843a6b186b8a5819563a4a5747154a8939183a943a1438672a981738163819451a731763175316431b590759043a6a186819573947154a8939183908398538053a14386726381b07194514351763175316431b031
theorem box214_gram26_checked : box214_gram26.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram20_right = true :=
  Tree.checkToFrom_close_eq box214_gram26_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
