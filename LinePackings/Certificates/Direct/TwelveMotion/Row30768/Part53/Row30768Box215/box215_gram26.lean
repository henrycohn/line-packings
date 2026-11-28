module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box215.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box215.Bounds

/-! # Motion replay on coherence interval 215
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box215_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram20_right.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186a1868195809573947154b893918390839853a1436381b3719451435175316431))).map Grid.toRows)
private def box215_gram26_run0 : Option (Grid 12) := box215_gram26_run0Rows.map Grid.ofRows
private theorem box215_gram26_run0_eq : (box215_gram20_right.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186a1868195809573947154b893918390839853a1436381b3719451435175316431)) = box215_gram26_run0 := by decide +kernel

private def box215_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram26_run0.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186a1868195809573947154b89391839083))).map Grid.toRows)
private def box215_gram26_run8 : Option (Grid 12) := box215_gram26_run8Rows.map Grid.ofRows
private theorem box215_gram26_run8_eq : (box215_gram26_run0.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186a1868195809573947154b89391839083)) = box215_gram26_run8 := by decide +kernel

private def box215_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram26_run8.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186))).map Grid.toRows)
private def box215_gram26_run16 : Option (Grid 12) := box215_gram26_run16Rows.map Grid.ofRows
private theorem box215_gram26_run16_eq : (box215_gram26_run8.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186)) = box215_gram26_run16 := by decide +kernel

private def box215_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram26_run16.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831))).map Grid.toRows)
private def box215_gram26_run24 : Option (Grid 12) := box215_gram26_run24Rows.map Grid.ofRows
private theorem box215_gram26_run24_eq : (box215_gram26_run16.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831)) = box215_gram26_run24 := by decide +kernel

private def box215_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram26_run24.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091))).map Grid.toRows)
private def box215_gram26_run32 : Option (Grid 12) := box215_gram26_run32Rows.map Grid.ofRows
private theorem box215_gram26_run32_eq : (box215_gram26_run24.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091)) = box215_gram26_run32 := by decide +kernel

private def box215_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram26_run32.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154))).map Grid.toRows)
private def box215_gram26_run40 : Option (Grid 12) := box215_gram26_run40Rows.map Grid.ofRows
private theorem box215_gram26_run40_eq : (box215_gram26_run32.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154)) = box215_gram26_run40 := by decide +kernel

private def box215_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram26_run40.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170))).map Grid.toRows)
private def box215_gram26_run48 : Option (Grid 12) := box215_gram26_run48Rows.map Grid.ofRows
private theorem box215_gram26_run48_eq : (box215_gram26_run40.bind (run (encodedSigns sides) 8 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170)) = box215_gram26_run48 := by decide +kernel

private def box215_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram26_run48.bind (run (encodedSigns sides) 7 0xa8b6b8a6b8a5a574a893a9438672))).map Grid.toRows)
private def box215_gram26_run56 : Option (Grid 12) := box215_gram26_run56Rows.map Grid.ofRows
private theorem box215_gram26_run56_eq : (box215_gram26_run48.bind (run (encodedSigns sides) 7 0xa8b6b8a6b8a5a574a893a9438672)) = box215_gram26_run56 := by decide +kernel

private theorem box215_gram26_run : box215_gram20_right.bind (run (encodedSigns sides) 63 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186a1868195809573947154b893918390839853a1436381b3719451435175316431) = box215_gram26_run56 :=
  run_from_eq (encodedSigns sides) 8 55 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186a1868195809573947154b893918390839853a1436381b3719451435175316431 box215_gram26_run0_eq (run_from_eq (encodedSigns sides) 8 47 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186a1868195809573947154b89391839083 box215_gram26_run8_eq (run_from_eq (encodedSigns sides) 8 39 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186 box215_gram26_run16_eq (run_from_eq (encodedSigns sides) 8 31 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831 box215_gram26_run24_eq (run_from_eq (encodedSigns sides) 8 23 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091 box215_gram26_run32_eq (run_from_eq (encodedSigns sides) 8 15 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154 box215_gram26_run40_eq (run_from_eq (encodedSigns sides) 8 7 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170 box215_gram26_run48_eq (box215_gram26_run56_eq)))))))

def box215_gram26 : Tree 12 := .close 63 0xa8b6b8a6b8a5a574a893a9438672a681b8619451a73176317531b5909170a6b8b1a843a6b8a5819563a4a5747154a89391839083a943a14370828672b091a981a68173816381b871b0719451a831a7318731763175316431759043a6b186a1868195809573947154b893918390839853a1436381b3719451435175316431
theorem box215_gram26_checked : box215_gram26.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram20_right = true :=
  Tree.checkToFrom_close_eq box215_gram26_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
