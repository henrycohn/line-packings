module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

/-! # Gram checks for row 27704 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_15_gram96_run : box27704_15_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_15_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_15_gram0_right

private def box27704_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram0_right 0 0 2 3 (93259581761167) false).map Grid.toRows)
private def box27704_15_gram96_left : Option (Grid 12) := box27704_15_gram96_leftRows.map Grid.ofRows
private theorem box27704_15_gram96_left_eq : splitChild? row27704Orientation.signs box27704_15_gram0_right 0 0 2 3 (93259581761167) false = box27704_15_gram96_left := by decide +kernel

private def box27704_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram0_right 0 0 2 3 (93259581761167) true).map Grid.toRows)
private def box27704_15_gram96_right : Option (Grid 12) := box27704_15_gram96_rightRows.map Grid.ofRows
private theorem box27704_15_gram96_right_eq : splitChild? row27704Orientation.signs box27704_15_gram0_right 0 0 2 3 (93259581761167) true = box27704_15_gram96_right := by decide +kernel

private theorem box27704_15_gram97_run : box27704_15_gram96_left.bind (run row27704Orientation.signs 0 0x0) = box27704_15_gram96_left :=
  run_from_zero row27704Orientation.signs 0 box27704_15_gram96_left

private def box27704_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram96_left 0 0 0 8 (165712614131302) false).map Grid.toRows)
private def box27704_15_gram97_left : Option (Grid 12) := box27704_15_gram97_leftRows.map Grid.ofRows
private theorem box27704_15_gram97_left_eq : splitChild? row27704Orientation.signs box27704_15_gram96_left 0 0 0 8 (165712614131302) false = box27704_15_gram97_left := by decide +kernel

private def box27704_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram96_left 0 0 0 8 (165712614131302) true).map Grid.toRows)
private def box27704_15_gram97_right : Option (Grid 12) := box27704_15_gram97_rightRows.map Grid.ofRows
private theorem box27704_15_gram97_right_eq : splitChild? row27704Orientation.signs box27704_15_gram96_left 0 0 0 8 (165712614131302) true = box27704_15_gram97_right := by decide +kernel

private def box27704_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram97_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_15_gram98_run0 : Option (Grid 12) := box27704_15_gram98_run0Rows.map Grid.ofRows
private theorem box27704_15_gram98_run0_eq : (box27704_15_gram97_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_15_gram98_run0 := by decide +kernel

private theorem box27704_15_gram98_run : box27704_15_gram97_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_15_gram98_run0 :=
  box27704_15_gram98_run0_eq

private def box27704_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram98_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box27704_15_gram98_left : Option (Grid 12) := box27704_15_gram98_leftRows.map Grid.ofRows
private theorem box27704_15_gram98_left_eq : splitChild? row27704Orientation.signs box27704_15_gram98_run0 0 0 2 3 (61567976857384) false = box27704_15_gram98_left := by decide +kernel

private def box27704_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram98_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box27704_15_gram98_right : Option (Grid 12) := box27704_15_gram98_rightRows.map Grid.ofRows
private theorem box27704_15_gram98_right_eq : splitChild? row27704Orientation.signs box27704_15_gram98_run0 0 0 2 3 (61567976857384) true = box27704_15_gram98_right := by decide +kernel

private def box27704_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram98_left.bind (run row27704Orientation.signs 1 0xb263))).map Grid.toRows)
private def box27704_15_gram99_run0 : Option (Grid 12) := box27704_15_gram99_run0Rows.map Grid.ofRows
private theorem box27704_15_gram99_run0_eq : (box27704_15_gram98_left.bind (run row27704Orientation.signs 1 0xb263)) = box27704_15_gram99_run0 := by decide +kernel

private theorem box27704_15_gram99_run : box27704_15_gram98_left.bind (run row27704Orientation.signs 1 0xb263) = box27704_15_gram99_run0 :=
  box27704_15_gram99_run0_eq

private def box27704_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram99_run0 0 0 0 8 (143719492372233) false).map Grid.toRows)
private def box27704_15_gram99_left : Option (Grid 12) := box27704_15_gram99_leftRows.map Grid.ofRows
private theorem box27704_15_gram99_left_eq : splitChild? row27704Orientation.signs box27704_15_gram99_run0 0 0 0 8 (143719492372233) false = box27704_15_gram99_left := by decide +kernel

private def box27704_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram99_run0 0 0 0 8 (143719492372233) true).map Grid.toRows)
private def box27704_15_gram99_right : Option (Grid 12) := box27704_15_gram99_rightRows.map Grid.ofRows
private theorem box27704_15_gram99_right_eq : splitChild? row27704Orientation.signs box27704_15_gram99_run0 0 0 0 8 (143719492372233) true = box27704_15_gram99_right := by decide +kernel

private def box27704_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram99_left.bind (run row27704Orientation.signs 4 0x9083408143808130))).map Grid.toRows)
private def box27704_15_gram100_run0 : Option (Grid 12) := box27704_15_gram100_run0Rows.map Grid.ofRows
private theorem box27704_15_gram100_run0_eq : (box27704_15_gram99_left.bind (run row27704Orientation.signs 4 0x9083408143808130)) = box27704_15_gram100_run0 := by decide +kernel

private theorem box27704_15_gram100_run : box27704_15_gram99_left.bind (run row27704Orientation.signs 4 0x9083408143808130) = box27704_15_gram100_run0 :=
  box27704_15_gram100_run0_eq

private def box27704_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram100_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box27704_15_gram100_left : Option (Grid 12) := box27704_15_gram100_leftRows.map Grid.ofRows
private theorem box27704_15_gram100_left_eq : splitChild? row27704Orientation.signs box27704_15_gram100_run0 0 0 2 3 (45722174405493) false = box27704_15_gram100_left := by decide +kernel

private def box27704_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram100_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box27704_15_gram100_right : Option (Grid 12) := box27704_15_gram100_rightRows.map Grid.ofRows
private theorem box27704_15_gram100_right_eq : splitChild? row27704Orientation.signs box27704_15_gram100_run0 0 0 2 3 (45722174405493) true = box27704_15_gram100_right := by decide +kernel

private def box27704_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram100_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_15_gram101_run0 : Option (Grid 12) := box27704_15_gram101_run0Rows.map Grid.ofRows
private theorem box27704_15_gram101_run0_eq : (box27704_15_gram100_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_15_gram101_run0 := by decide +kernel

private theorem box27704_15_gram101_run : box27704_15_gram100_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_15_gram101_run0 :=
  box27704_15_gram101_run0_eq

private def box27704_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram101_run0 0 0 0 8 (132722931492699) false).map Grid.toRows)
private def box27704_15_gram101_left : Option (Grid 12) := box27704_15_gram101_leftRows.map Grid.ofRows
private theorem box27704_15_gram101_left_eq : splitChild? row27704Orientation.signs box27704_15_gram101_run0 0 0 0 8 (132722931492699) false = box27704_15_gram101_left := by decide +kernel

private def box27704_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram101_run0 0 0 0 8 (132722931492699) true).map Grid.toRows)
private def box27704_15_gram101_right : Option (Grid 12) := box27704_15_gram101_rightRows.map Grid.ofRows
private theorem box27704_15_gram101_right_eq : splitChild? row27704Orientation.signs box27704_15_gram101_run0 0 0 0 8 (132722931492699) true = box27704_15_gram101_right := by decide +kernel

private def box27704_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram101_left.bind (run row27704Orientation.signs 13 0x87418490a38090837182a091b781a08140818490918082308130))).map Grid.toRows)
private def box27704_15_gram102_run0 : Option (Grid 12) := box27704_15_gram102_run0Rows.map Grid.ofRows
private theorem box27704_15_gram102_run0_eq : (box27704_15_gram101_left.bind (run row27704Orientation.signs 13 0x87418490a38090837182a091b781a08140818490918082308130)) = box27704_15_gram102_run0 := by decide +kernel

private theorem box27704_15_gram102_run : box27704_15_gram101_left.bind (run row27704Orientation.signs 13 0x87418490a38090837182a091b781a08140818490918082308130) = box27704_15_gram102_run0 :=
  box27704_15_gram102_run0_eq

private def box27704_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram102_run0 0 0 2 3 (37799273179547) false).map Grid.toRows)
private def box27704_15_gram102_left : Option (Grid 12) := box27704_15_gram102_leftRows.map Grid.ofRows
private theorem box27704_15_gram102_left_eq : splitChild? row27704Orientation.signs box27704_15_gram102_run0 0 0 2 3 (37799273179547) false = box27704_15_gram102_left := by decide +kernel

private def box27704_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram102_run0 0 0 2 3 (37799273179547) true).map Grid.toRows)
private def box27704_15_gram102_right : Option (Grid 12) := box27704_15_gram102_rightRows.map Grid.ofRows
private theorem box27704_15_gram102_right_eq : splitChild? row27704Orientation.signs box27704_15_gram102_run0 0 0 2 3 (37799273179547) true = box27704_15_gram102_right := by decide +kernel

private def box27704_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram102_left.bind (run row27704Orientation.signs 32 0x821082b721a7a2b5b7a5ba85718485b2b7827182b732753287a18541542152305320a1b5718452b3b263b3827382b182ba3287a1a38152b0a380a2b8b0a8a287a1b5b263b382b182ba3250b1a0818741a2b8a287a1b5b263b382b1827182b132b032428182302130))).map Grid.toRows)
private def box27704_15_gram103_run0 : Option (Grid 12) := box27704_15_gram103_run0Rows.map Grid.ofRows
private theorem box27704_15_gram103_run0_eq : (box27704_15_gram102_left.bind (run row27704Orientation.signs 32 0x821082b721a7a2b5b7a5ba85718485b2b7827182b732753287a18541542152305320a1b5718452b3b263b3827382b182ba3287a1a38152b0a380a2b8b0a8a287a1b5b263b382b182ba3250b1a0818741a2b8a287a1b5b263b382b1827182b132b032428182302130)) = box27704_15_gram103_run0 := by decide +kernel

private def box27704_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram103_run0.bind (run row27704Orientation.signs 20 0x821082b721a7a2b5b7a5ba85718485b2b7827182b732753287a18541542152305320a1b5718452b3))).map Grid.toRows)
private def box27704_15_gram103_run32 : Option (Grid 12) := box27704_15_gram103_run32Rows.map Grid.ofRows
private theorem box27704_15_gram103_run32_eq : (box27704_15_gram103_run0.bind (run row27704Orientation.signs 20 0x821082b721a7a2b5b7a5ba85718485b2b7827182b732753287a18541542152305320a1b5718452b3)) = box27704_15_gram103_run32 := by decide +kernel

private theorem box27704_15_gram103_run : box27704_15_gram102_left.bind (run row27704Orientation.signs 52 0x821082b721a7a2b5b7a5ba85718485b2b7827182b732753287a18541542152305320a1b5718452b3b263b3827382b182ba3287a1a38152b0a380a2b8b0a8a287a1b5b263b382b182ba3250b1a0818741a2b8a287a1b5b263b382b1827182b132b032428182302130) = box27704_15_gram103_run32 :=
  run_from_eq row27704Orientation.signs 32 20 0x821082b721a7a2b5b7a5ba85718485b2b7827182b732753287a18541542152305320a1b5718452b3b263b3827382b182ba3287a1a38152b0a380a2b8b0a8a287a1b5b263b382b182ba3250b1a0818741a2b8a287a1b5b263b382b1827182b132b032428182302130 box27704_15_gram103_run0_eq (box27704_15_gram103_run32_eq)

def box27704_15_gram103 : Tree 12 := .close 52 0x821082b721a7a2b5b7a5ba85718485b2b7827182b732753287a18541542152305320a1b5718452b3b263b3827382b182ba3287a1a38152b0a380a2b8b0a8a287a1b5b263b382b182ba3250b1a0818741a2b8a287a1b5b263b382b1827182b132b032428182302130
private theorem box27704_15_gram103_checked : box27704_15_gram103.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram102_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram103_run (by decide +kernel)

private def box27704_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram102_right.bind (run row27704Orientation.signs 18 0xa284a274a472a481a28142a7a1b5a274a472ba81a481a281a1b5b1324281423182302130))).map Grid.toRows)
private def box27704_15_gram104_run0 : Option (Grid 12) := box27704_15_gram104_run0Rows.map Grid.ofRows
private theorem box27704_15_gram104_run0_eq : (box27704_15_gram102_right.bind (run row27704Orientation.signs 18 0xa284a274a472a481a28142a7a1b5a274a472ba81a481a281a1b5b1324281423182302130)) = box27704_15_gram104_run0 := by decide +kernel

private theorem box27704_15_gram104_run : box27704_15_gram102_right.bind (run row27704Orientation.signs 18 0xa284a274a472a481a28142a7a1b5a274a472ba81a481a281a1b5b1324281423182302130) = box27704_15_gram104_run0 :=
  box27704_15_gram104_run0_eq

def box27704_15_gram104 : Tree 12 := .close 18 0xa284a274a472a481a28142a7a1b5a274a472ba81a481a281a1b5b1324281423182302130
private theorem box27704_15_gram104_checked : box27704_15_gram104.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram104_run (by decide +kernel)

def box27704_15_gram102 : Tree 12 := .split 13 0x87418490a38090837182a091b781a08140818490918082308130 2 3 (37799273179547) box27704_15_gram103 box27704_15_gram104
private theorem box27704_15_gram102_checked : box27704_15_gram102.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram101_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram102_run box27704_15_gram102_left_eq box27704_15_gram102_right_eq box27704_15_gram103_checked box27704_15_gram104_checked

private def box27704_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram101_right.bind (run row27704Orientation.signs 23 0xa091849097849184718440818490408187418490a081408195318490918090837182a09140818490918082308130))).map Grid.toRows)
private def box27704_15_gram105_run0 : Option (Grid 12) := box27704_15_gram105_run0Rows.map Grid.ofRows
private theorem box27704_15_gram105_run0_eq : (box27704_15_gram101_right.bind (run row27704Orientation.signs 23 0xa091849097849184718440818490408187418490a081408195318490918090837182a09140818490918082308130)) = box27704_15_gram105_run0 := by decide +kernel

private theorem box27704_15_gram105_run : box27704_15_gram101_right.bind (run row27704Orientation.signs 23 0xa091849097849184718440818490408187418490a081408195318490918090837182a09140818490918082308130) = box27704_15_gram105_run0 :=
  box27704_15_gram105_run0_eq

private def box27704_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram105_run0 0 0 2 3 (37799273179547) false).map Grid.toRows)
private def box27704_15_gram105_left : Option (Grid 12) := box27704_15_gram105_leftRows.map Grid.ofRows
private theorem box27704_15_gram105_left_eq : splitChild? row27704Orientation.signs box27704_15_gram105_run0 0 0 2 3 (37799273179547) false = box27704_15_gram105_left := by decide +kernel

private def box27704_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram105_run0 0 0 2 3 (37799273179547) true).map Grid.toRows)
private def box27704_15_gram105_right : Option (Grid 12) := box27704_15_gram105_rightRows.map Grid.ofRows
private theorem box27704_15_gram105_right_eq : splitChild? row27704Orientation.signs box27704_15_gram105_run0 0 0 2 3 (37799273179547) true = box27704_15_gram105_right := by decide +kernel

private def box27704_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram105_left.bind (run row27704Orientation.signs 32 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182ba3297a187a1a981a381a28152b0a38050a9b7a8b0a8a287a1b57184b263b3827182ba3287a195a1a281a081a380a287a1b57184b182ba3287a1a981a081a380a2b8a287a1b5b263b382b182ba32a0818741a380a2b8a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b2637182b1324281a3808230523021304310))).map Grid.toRows)
private def box27704_15_gram106_run0 : Option (Grid 12) := box27704_15_gram106_run0Rows.map Grid.ofRows
private theorem box27704_15_gram106_run0_eq : (box27704_15_gram105_left.bind (run row27704Orientation.signs 32 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182ba3297a187a1a981a381a28152b0a38050a9b7a8b0a8a287a1b57184b263b3827182ba3287a195a1a281a081a380a287a1b57184b182ba3287a1a981a081a380a2b8a287a1b5b263b382b182ba32a0818741a380a2b8a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b2637182b1324281a3808230523021304310)) = box27704_15_gram106_run0 := by decide +kernel

private def box27704_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram106_run0.bind (run row27704Orientation.signs 32 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182ba3297a187a1a981a381a28152b0a38050a9b7a8b0a8a287a1b57184b263b3827182ba3287a195a1a281a081a380a287a1b57184b182ba3287a1a981a081a380))).map Grid.toRows)
private def box27704_15_gram106_run32 : Option (Grid 12) := box27704_15_gram106_run32Rows.map Grid.ofRows
private theorem box27704_15_gram106_run32_eq : (box27704_15_gram106_run0.bind (run row27704Orientation.signs 32 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182ba3297a187a1a981a381a28152b0a38050a9b7a8b0a8a287a1b57184b263b3827182ba3287a195a1a281a081a380a287a1b57184b182ba3287a1a981a081a380)) = box27704_15_gram106_run32 := by decide +kernel

private def box27704_15_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram106_run32.bind (run row27704Orientation.signs 32 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182))).map Grid.toRows)
private def box27704_15_gram106_run64 : Option (Grid 12) := box27704_15_gram106_run64Rows.map Grid.ofRows
private theorem box27704_15_gram106_run64_eq : (box27704_15_gram106_run32.bind (run row27704Orientation.signs 32 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182)) = box27704_15_gram106_run64 := by decide +kernel

private def box27704_15_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram106_run64.bind (run row27704Orientation.signs 5 0xb05353b2b382b0725031))).map Grid.toRows)
private def box27704_15_gram106_run96 : Option (Grid 12) := box27704_15_gram106_run96Rows.map Grid.ofRows
private theorem box27704_15_gram106_run96_eq : (box27704_15_gram106_run64.bind (run row27704Orientation.signs 5 0xb05353b2b382b0725031)) = box27704_15_gram106_run96 := by decide +kernel

private theorem box27704_15_gram106_run : box27704_15_gram105_left.bind (run row27704Orientation.signs 101 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182ba3297a187a1a981a381a28152b0a38050a9b7a8b0a8a287a1b57184b263b3827182ba3287a195a1a281a081a380a287a1b57184b182ba3287a1a981a081a380a2b8a287a1b5b263b382b182ba32a0818741a380a2b8a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b2637182b1324281a3808230523021304310) = box27704_15_gram106_run96 :=
  run_from_eq row27704Orientation.signs 32 69 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182ba3297a187a1a981a381a28152b0a38050a9b7a8b0a8a287a1b57184b263b3827182ba3287a195a1a281a081a380a287a1b57184b182ba3287a1a981a081a380a2b8a287a1b5b263b382b182ba32a0818741a380a2b8a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b2637182b1324281a3808230523021304310 box27704_15_gram106_run0_eq (run_from_eq row27704Orientation.signs 32 37 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182ba3297a187a1a981a381a28152b0a38050a9b7a8b0a8a287a1b57184b263b3827182ba3287a195a1a281a081a380a287a1b57184b182ba3287a1a981a081a380 box27704_15_gram106_run32_eq (run_from_eq row27704Orientation.signs 32 5 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182 box27704_15_gram106_run64_eq (box27704_15_gram106_run96_eq)))

def box27704_15_gram106 : Tree 12 := .close 101 0xb05353b2b382b07250315321824082b752a7a28742872187a2b582b5b7a5ba8570949784718452b3527385b2b3827382b732753287a19781854154215321a1b57394718452b373827182ba3297a187a1a981a381a28152b0a38050a9b7a8b0a8a287a1b57184b263b3827182ba3287a195a1a281a081a380a287a1b57184b182ba3287a1a981a081a380a2b8a287a1b5b263b382b182ba32a0818741a380a2b8a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b2637182b1324281a3808230523021304310
private theorem box27704_15_gram106_checked : box27704_15_gram106.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram105_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram106_run (by decide +kernel)

private def box27704_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram105_right.bind (run row27704Orientation.signs 21 0xa482a472a2818240842042a7a1b5a274a472ba81a481a281a1b5a274b13242814231a480823021304310))).map Grid.toRows)
private def box27704_15_gram107_run0 : Option (Grid 12) := box27704_15_gram107_run0Rows.map Grid.ofRows
private theorem box27704_15_gram107_run0_eq : (box27704_15_gram105_right.bind (run row27704Orientation.signs 21 0xa482a472a2818240842042a7a1b5a274a472ba81a481a281a1b5a274b13242814231a480823021304310)) = box27704_15_gram107_run0 := by decide +kernel

private theorem box27704_15_gram107_run : box27704_15_gram105_right.bind (run row27704Orientation.signs 21 0xa482a472a2818240842042a7a1b5a274a472ba81a481a281a1b5a274b13242814231a480823021304310) = box27704_15_gram107_run0 :=
  box27704_15_gram107_run0_eq

def box27704_15_gram107 : Tree 12 := .close 21 0xa482a472a2818240842042a7a1b5a274a472ba81a481a281a1b5a274b13242814231a480823021304310
private theorem box27704_15_gram107_checked : box27704_15_gram107.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram105_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram107_run (by decide +kernel)

def box27704_15_gram105 : Tree 12 := .split 23 0xa091849097849184718440818490408187418490a081408195318490918090837182a09140818490918082308130 2 3 (37799273179547) box27704_15_gram106 box27704_15_gram107
private theorem box27704_15_gram105_checked : box27704_15_gram105.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram101_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram105_run box27704_15_gram105_left_eq box27704_15_gram105_right_eq box27704_15_gram106_checked box27704_15_gram107_checked

def box27704_15_gram101 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (132722931492699) box27704_15_gram102 box27704_15_gram105
private theorem box27704_15_gram101_checked : box27704_15_gram101.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram100_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram101_run box27704_15_gram101_left_eq box27704_15_gram101_right_eq box27704_15_gram102_checked box27704_15_gram105_checked

private def box27704_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram100_right.bind (run row27704Orientation.signs 13 0x42a7a1b5ba81a481a281a1b5b132ba81b263b132423182302130))).map Grid.toRows)
private def box27704_15_gram108_run0 : Option (Grid 12) := box27704_15_gram108_run0Rows.map Grid.ofRows
private theorem box27704_15_gram108_run0_eq : (box27704_15_gram100_right.bind (run row27704Orientation.signs 13 0x42a7a1b5ba81a481a281a1b5b132ba81b263b132423182302130)) = box27704_15_gram108_run0 := by decide +kernel

private theorem box27704_15_gram108_run : box27704_15_gram100_right.bind (run row27704Orientation.signs 13 0x42a7a1b5ba81a481a281a1b5b132ba81b263b132423182302130) = box27704_15_gram108_run0 :=
  box27704_15_gram108_run0_eq

private def box27704_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram108_run0 0 0 0 8 (132722931492699) false).map Grid.toRows)
private def box27704_15_gram108_left : Option (Grid 12) := box27704_15_gram108_leftRows.map Grid.ofRows
private theorem box27704_15_gram108_left_eq : splitChild? row27704Orientation.signs box27704_15_gram108_run0 0 0 0 8 (132722931492699) false = box27704_15_gram108_left := by decide +kernel

private def box27704_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram108_run0 0 0 0 8 (132722931492699) true).map Grid.toRows)
private def box27704_15_gram108_right : Option (Grid 12) := box27704_15_gram108_rightRows.map Grid.ofRows
private theorem box27704_15_gram108_right_eq : splitChild? row27704Orientation.signs box27704_15_gram108_run0 0 0 0 8 (132722931492699) true = box27704_15_gram108_right := by decide +kernel

private def box27704_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram108_left.bind (run row27704Orientation.signs 12 0x8490842042a7a2749083a472a481a2814081849082308130))).map Grid.toRows)
private def box27704_15_gram109_run0 : Option (Grid 12) := box27704_15_gram109_run0Rows.map Grid.ofRows
private theorem box27704_15_gram109_run0_eq : (box27704_15_gram108_left.bind (run row27704Orientation.signs 12 0x8490842042a7a2749083a472a481a2814081849082308130)) = box27704_15_gram109_run0 := by decide +kernel

private theorem box27704_15_gram109_run : box27704_15_gram108_left.bind (run row27704Orientation.signs 12 0x8490842042a7a2749083a472a481a2814081849082308130) = box27704_15_gram109_run0 :=
  box27704_15_gram109_run0_eq

def box27704_15_gram109 : Tree 12 := .close 12 0x8490842042a7a2749083a472a481a2814081849082308130
private theorem box27704_15_gram109_checked : box27704_15_gram109.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram109_run (by decide +kernel)

private def box27704_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram108_right.bind (run row27704Orientation.signs 8 0x842042a7a274a472a481a28182308130))).map Grid.toRows)
private def box27704_15_gram110_run0 : Option (Grid 12) := box27704_15_gram110_run0Rows.map Grid.ofRows
private theorem box27704_15_gram110_run0_eq : (box27704_15_gram108_right.bind (run row27704Orientation.signs 8 0x842042a7a274a472a481a28182308130)) = box27704_15_gram110_run0 := by decide +kernel

private theorem box27704_15_gram110_run : box27704_15_gram108_right.bind (run row27704Orientation.signs 8 0x842042a7a274a472a481a28182308130) = box27704_15_gram110_run0 :=
  box27704_15_gram110_run0_eq

def box27704_15_gram110 : Tree 12 := .close 8 0x842042a7a274a472a481a28182308130
private theorem box27704_15_gram110_checked : box27704_15_gram110.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram110_run (by decide +kernel)

def box27704_15_gram108 : Tree 12 := .split 13 0x42a7a1b5ba81a481a281a1b5b132ba81b263b132423182302130 0 8 (132722931492699) box27704_15_gram109 box27704_15_gram110
private theorem box27704_15_gram108_checked : box27704_15_gram108.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram100_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram108_run box27704_15_gram108_left_eq box27704_15_gram108_right_eq box27704_15_gram109_checked box27704_15_gram110_checked

def box27704_15_gram100 : Tree 12 := .split 4 0x9083408143808130 2 3 (45722174405493) box27704_15_gram101 box27704_15_gram108
private theorem box27704_15_gram100_checked : box27704_15_gram100.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram99_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram100_run box27704_15_gram100_left_eq box27704_15_gram100_right_eq box27704_15_gram101_checked box27704_15_gram108_checked

private def box27704_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram99_right.bind (run row27704Orientation.signs 32 0xb0a8b0988193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083a0918091ba81408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140919140913081939083809140919140819340919140409191409130a08390834081849091808130))).map Grid.toRows)
private def box27704_15_gram111_run0 : Option (Grid 12) := box27704_15_gram111_run0Rows.map Grid.ofRows
private theorem box27704_15_gram111_run0_eq : (box27704_15_gram99_right.bind (run row27704Orientation.signs 32 0xb0a8b0988193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083a0918091ba81408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140919140913081939083809140919140819340919140409191409130a08390834081849091808130)) = box27704_15_gram111_run0 := by decide +kernel

private def box27704_15_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram111_run0.bind (run row27704Orientation.signs 32 0xb0a8b0988193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083a0918091ba814081849091409130813081939083809140818490))).map Grid.toRows)
private def box27704_15_gram111_run32 : Option (Grid 12) := box27704_15_gram111_run32Rows.map Grid.ofRows
private theorem box27704_15_gram111_run32_eq : (box27704_15_gram111_run0.bind (run row27704Orientation.signs 32 0xb0a8b0988193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083a0918091ba814081849091409130813081939083809140818490)) = box27704_15_gram111_run32 := by decide +kernel

private def box27704_15_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram111_run32.bind (run row27704Orientation.signs 17 0xb0a8b098819390834081804184909140913081308193908340818041849091409130))).map Grid.toRows)
private def box27704_15_gram111_run64 : Option (Grid 12) := box27704_15_gram111_run64Rows.map Grid.ofRows
private theorem box27704_15_gram111_run64_eq : (box27704_15_gram111_run32.bind (run row27704Orientation.signs 17 0xb0a8b098819390834081804184909140913081308193908340818041849091409130)) = box27704_15_gram111_run64 := by decide +kernel

private theorem box27704_15_gram111_run : box27704_15_gram99_right.bind (run row27704Orientation.signs 81 0xb0a8b0988193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083a0918091ba81408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140919140913081939083809140919140819340919140409191409130a08390834081849091808130) = box27704_15_gram111_run64 :=
  run_from_eq row27704Orientation.signs 32 49 0xb0a8b0988193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083a0918091ba81408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140919140913081939083809140919140819340919140409191409130a08390834081849091808130 box27704_15_gram111_run0_eq (run_from_eq row27704Orientation.signs 32 17 0xb0a8b0988193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083a0918091ba814081849091409130813081939083809140818490 box27704_15_gram111_run32_eq (box27704_15_gram111_run64_eq))

private def box27704_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram111_run64 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box27704_15_gram111_left : Option (Grid 12) := box27704_15_gram111_leftRows.map Grid.ofRows
private theorem box27704_15_gram111_left_eq : splitChild? row27704Orientation.signs box27704_15_gram111_run64 0 0 2 3 (45722174405493) false = box27704_15_gram111_left := by decide +kernel

private def box27704_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram111_run64 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box27704_15_gram111_right : Option (Grid 12) := box27704_15_gram111_rightRows.map Grid.ofRows
private theorem box27704_15_gram111_right_eq : splitChild? row27704Orientation.signs box27704_15_gram111_run64 0 0 2 3 (45722174405493) true = box27704_15_gram111_right := by decide +kernel

private def box27704_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram111_left.bind (run row27704Orientation.signs 20 0x91409130908490834083804343914081849081909140809481939083408180418490819091409130))).map Grid.toRows)
private def box27704_15_gram112_run0 : Option (Grid 12) := box27704_15_gram112_run0Rows.map Grid.ofRows
private theorem box27704_15_gram112_run0_eq : (box27704_15_gram111_left.bind (run row27704Orientation.signs 20 0x91409130908490834083804343914081849081909140809481939083408180418490819091409130)) = box27704_15_gram112_run0 := by decide +kernel

private theorem box27704_15_gram112_run : box27704_15_gram111_left.bind (run row27704Orientation.signs 20 0x91409130908490834083804343914081849081909140809481939083408180418490819091409130) = box27704_15_gram112_run0 :=
  box27704_15_gram112_run0_eq

def box27704_15_gram112 : Tree 12 := .close 20 0x91409130908490834083804343914081849081909140809481939083408180418490819091409130
private theorem box27704_15_gram112_checked : box27704_15_gram112.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram111_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram112_run (by decide +kernel)

private def box27704_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram111_right.bind (run row27704Orientation.signs 26 0x21a8a1b5a2748193a472ba81a2818190a4804280914082309130b198a1b59083b982b132a09180419231ba908490823091302130))).map Grid.toRows)
private def box27704_15_gram113_run0 : Option (Grid 12) := box27704_15_gram113_run0Rows.map Grid.ofRows
private theorem box27704_15_gram113_run0_eq : (box27704_15_gram111_right.bind (run row27704Orientation.signs 26 0x21a8a1b5a2748193a472ba81a2818190a4804280914082309130b198a1b59083b982b132a09180419231ba908490823091302130)) = box27704_15_gram113_run0 := by decide +kernel

private theorem box27704_15_gram113_run : box27704_15_gram111_right.bind (run row27704Orientation.signs 26 0x21a8a1b5a2748193a472ba81a2818190a4804280914082309130b198a1b59083b982b132a09180419231ba908490823091302130) = box27704_15_gram113_run0 :=
  box27704_15_gram113_run0_eq

def box27704_15_gram113 : Tree 12 := .close 26 0x21a8a1b5a2748193a472ba81a2818190a4804280914082309130b198a1b59083b982b132a09180419231ba908490823091302130
private theorem box27704_15_gram113_checked : box27704_15_gram113.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram113_run (by decide +kernel)

def box27704_15_gram111 : Tree 12 := .split 81 0xb0a8b0988193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083a0918091ba81408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140919140913081939083809140919140819340919140409191409130a08390834081849091808130 2 3 (45722174405493) box27704_15_gram112 box27704_15_gram113
private theorem box27704_15_gram111_checked : box27704_15_gram111.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram99_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram111_run box27704_15_gram111_left_eq box27704_15_gram111_right_eq box27704_15_gram112_checked box27704_15_gram113_checked

def box27704_15_gram99 : Tree 12 := .split 1 0xb263 0 8 (143719492372233) box27704_15_gram100 box27704_15_gram111
private theorem box27704_15_gram99_checked : box27704_15_gram99.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram99_run box27704_15_gram99_left_eq box27704_15_gram99_right_eq box27704_15_gram100_checked box27704_15_gram111_checked

private def box27704_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram98_right.bind (run row27704Orientation.signs 5 0x82b36132b28182302130))).map Grid.toRows)
private def box27704_15_gram114_run0 : Option (Grid 12) := box27704_15_gram114_run0Rows.map Grid.ofRows
private theorem box27704_15_gram114_run0_eq : (box27704_15_gram98_right.bind (run row27704Orientation.signs 5 0x82b36132b28182302130)) = box27704_15_gram114_run0 := by decide +kernel

private theorem box27704_15_gram114_run : box27704_15_gram98_right.bind (run row27704Orientation.signs 5 0x82b36132b28182302130) = box27704_15_gram114_run0 :=
  box27704_15_gram114_run0_eq

private def box27704_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram114_run0 0 0 0 8 (143719492372233) false).map Grid.toRows)
private def box27704_15_gram114_left : Option (Grid 12) := box27704_15_gram114_leftRows.map Grid.ofRows
private theorem box27704_15_gram114_left_eq : splitChild? row27704Orientation.signs box27704_15_gram114_run0 0 0 0 8 (143719492372233) false = box27704_15_gram114_left := by decide +kernel

private def box27704_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram114_run0 0 0 0 8 (143719492372233) true).map Grid.toRows)
private def box27704_15_gram114_right : Option (Grid 12) := box27704_15_gram114_rightRows.map Grid.ofRows
private theorem box27704_15_gram114_right_eq : splitChild? row27704Orientation.signs box27704_15_gram114_run0 0 0 0 8 (143719492372233) true = box27704_15_gram114_right := by decide +kernel

private def box27704_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram114_left.bind (run row27704Orientation.signs 11 0x40818741849061934081849043809180908340818130))).map Grid.toRows)
private def box27704_15_gram115_run0 : Option (Grid 12) := box27704_15_gram115_run0Rows.map Grid.ofRows
private theorem box27704_15_gram115_run0_eq : (box27704_15_gram114_left.bind (run row27704Orientation.signs 11 0x40818741849061934081849043809180908340818130)) = box27704_15_gram115_run0 := by decide +kernel

private theorem box27704_15_gram115_run : box27704_15_gram114_left.bind (run row27704Orientation.signs 11 0x40818741849061934081849043809180908340818130) = box27704_15_gram115_run0 :=
  box27704_15_gram115_run0_eq

private def box27704_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram115_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box27704_15_gram115_left : Option (Grid 12) := box27704_15_gram115_leftRows.map Grid.ofRows
private theorem box27704_15_gram115_left_eq : splitChild? row27704Orientation.signs box27704_15_gram115_run0 0 0 2 3 (77413779309275) false = box27704_15_gram115_left := by decide +kernel

private def box27704_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram115_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box27704_15_gram115_right : Option (Grid 12) := box27704_15_gram115_rightRows.map Grid.ofRows
private theorem box27704_15_gram115_right_eq : splitChild? row27704Orientation.signs box27704_15_gram115_run0 0 0 2 3 (77413779309275) true = box27704_15_gram115_right := by decide +kernel

private def box27704_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram115_left.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b2634231a2802130))).map Grid.toRows)
private def box27704_15_gram116_run0 : Option (Grid 12) := box27704_15_gram116_run0Rows.map Grid.ofRows
private theorem box27704_15_gram116_run0_eq : (box27704_15_gram115_left.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b2634231a2802130)) = box27704_15_gram116_run0 := by decide +kernel

private theorem box27704_15_gram116_run : box27704_15_gram115_left.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b2634231a2802130) = box27704_15_gram116_run0 :=
  box27704_15_gram116_run0_eq

private def box27704_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram116_run0 0 0 0 8 (132722931492699) false).map Grid.toRows)
private def box27704_15_gram116_left : Option (Grid 12) := box27704_15_gram116_leftRows.map Grid.ofRows
private theorem box27704_15_gram116_left_eq : splitChild? row27704Orientation.signs box27704_15_gram116_run0 0 0 0 8 (132722931492699) false = box27704_15_gram116_left := by decide +kernel

private def box27704_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram116_run0 0 0 0 8 (132722931492699) true).map Grid.toRows)
private def box27704_15_gram116_right : Option (Grid 12) := box27704_15_gram116_rightRows.map Grid.ofRows
private theorem box27704_15_gram116_right_eq : splitChild? row27704Orientation.signs box27704_15_gram116_run0 0 0 0 8 (132722931492699) true = box27704_15_gram116_right := by decide +kernel

private def box27704_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram116_left.bind (run row27704Orientation.signs 32 0x40a8a094a082a472a28142a7a274a182a472a48042a7a274a082a472a48042a7a274a082a47242a7a274a472a48042a7a09140818490a4809184a082a091a28140818490a1b59184ba8140818490b198b9824081849091809283908382308130))).map Grid.toRows)
private def box27704_15_gram117_run0 : Option (Grid 12) := box27704_15_gram117_run0Rows.map Grid.ofRows
private theorem box27704_15_gram117_run0_eq : (box27704_15_gram116_left.bind (run row27704Orientation.signs 32 0x40a8a094a082a472a28142a7a274a182a472a48042a7a274a082a472a48042a7a274a082a47242a7a274a472a48042a7a09140818490a4809184a082a091a28140818490a1b59184ba8140818490b198b9824081849091809283908382308130)) = box27704_15_gram117_run0 := by decide +kernel

private def box27704_15_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram117_run0.bind (run row27704Orientation.signs 16 0x40a8a094a082a472a28142a7a274a182a472a48042a7a274a082a472a48042a7))).map Grid.toRows)
private def box27704_15_gram117_run32 : Option (Grid 12) := box27704_15_gram117_run32Rows.map Grid.ofRows
private theorem box27704_15_gram117_run32_eq : (box27704_15_gram117_run0.bind (run row27704Orientation.signs 16 0x40a8a094a082a472a28142a7a274a182a472a48042a7a274a082a472a48042a7)) = box27704_15_gram117_run32 := by decide +kernel

private theorem box27704_15_gram117_run : box27704_15_gram116_left.bind (run row27704Orientation.signs 48 0x40a8a094a082a472a28142a7a274a182a472a48042a7a274a082a472a48042a7a274a082a47242a7a274a472a48042a7a09140818490a4809184a082a091a28140818490a1b59184ba8140818490b198b9824081849091809283908382308130) = box27704_15_gram117_run32 :=
  run_from_eq row27704Orientation.signs 32 16 0x40a8a094a082a472a28142a7a274a182a472a48042a7a274a082a472a48042a7a274a082a47242a7a274a472a48042a7a09140818490a4809184a082a091a28140818490a1b59184ba8140818490b198b9824081849091809283908382308130 box27704_15_gram117_run0_eq (box27704_15_gram117_run32_eq)

def box27704_15_gram117 : Tree 12 := .close 48 0x40a8a094a082a472a28142a7a274a182a472a48042a7a274a082a472a48042a7a274a082a47242a7a274a472a48042a7a09140818490a4809184a082a091a28140818490a1b59184ba8140818490b198b9824081849091809283908382308130
private theorem box27704_15_gram117_checked : box27704_15_gram117.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram117_run (by decide +kernel)

private def box27704_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram116_right.bind (run row27704Orientation.signs 25 0x94324321924042a7a274a472a281a48042a7a1b5ba8140818490a480b1989283a0839083b982a082a2814081918082308130))).map Grid.toRows)
private def box27704_15_gram118_run0 : Option (Grid 12) := box27704_15_gram118_run0Rows.map Grid.ofRows
private theorem box27704_15_gram118_run0_eq : (box27704_15_gram116_right.bind (run row27704Orientation.signs 25 0x94324321924042a7a274a472a281a48042a7a1b5ba8140818490a480b1989283a0839083b982a082a2814081918082308130)) = box27704_15_gram118_run0 := by decide +kernel

private theorem box27704_15_gram118_run : box27704_15_gram116_right.bind (run row27704Orientation.signs 25 0x94324321924042a7a274a472a281a48042a7a1b5ba8140818490a480b1989283a0839083b982a082a2814081918082308130) = box27704_15_gram118_run0 :=
  box27704_15_gram118_run0_eq

def box27704_15_gram118 : Tree 12 := .close 25 0x94324321924042a7a274a472a281a48042a7a1b5ba8140818490a480b1989283a0839083b982a082a2814081918082308130
private theorem box27704_15_gram118_checked : box27704_15_gram118.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram118_run (by decide +kernel)

def box27704_15_gram116 : Tree 12 := .split 7 0xa1b5ba81b132b2634231a2802130 0 8 (132722931492699) box27704_15_gram117 box27704_15_gram118
private theorem box27704_15_gram116_checked : box27704_15_gram116.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram116_run box27704_15_gram116_left_eq box27704_15_gram116_right_eq box27704_15_gram117_checked box27704_15_gram118_checked

private def box27704_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram115_right.bind (run row27704Orientation.signs 32 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092a082a472a28197a0a490974042a7a1b57092a082b132ba81a28197a0a4909740a1b582b3b2837092a082b132ba81a28197a09740b398b986a1b586b382b3b2837092a082b132ba818621a2909740b398b98682b3b2837092a082b132613286219740b3986184b28392836492b982708297426132928142814231862182302130))).map Grid.toRows)
private def box27704_15_gram119_run0 : Option (Grid 12) := box27704_15_gram119_run0Rows.map Grid.ofRows
private theorem box27704_15_gram119_run0_eq : (box27704_15_gram115_right.bind (run row27704Orientation.signs 32 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092a082a472a28197a0a490974042a7a1b57092a082b132ba81a28197a0a4909740a1b582b3b2837092a082b132ba81a28197a09740b398b986a1b586b382b3b2837092a082b132ba818621a2909740b398b98682b3b2837092a082b132613286219740b3986184b28392836492b982708297426132928142814231862182302130)) = box27704_15_gram119_run0 := by decide +kernel

private def box27704_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram119_run0.bind (run row27704Orientation.signs 32 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092a082a472a28197a0a490974042a7a1b57092a082b132ba81a28197a0a4909740a1b582b3b2837092a082b132ba81a28197a09740b398b986a1b586b382b3b283))).map Grid.toRows)
private def box27704_15_gram119_run32 : Option (Grid 12) := box27704_15_gram119_run32Rows.map Grid.ofRows
private theorem box27704_15_gram119_run32_eq : (box27704_15_gram119_run0.bind (run row27704Orientation.signs 32 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092a082a472a28197a0a490974042a7a1b57092a082b132ba81a28197a0a4909740a1b582b3b2837092a082b132ba81a28197a09740b398b986a1b586b382b3b283)) = box27704_15_gram119_run32 := by decide +kernel

private def box27704_15_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram119_run32.bind (run row27704Orientation.signs 16 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092))).map Grid.toRows)
private def box27704_15_gram119_run64 : Option (Grid 12) := box27704_15_gram119_run64Rows.map Grid.ofRows
private theorem box27704_15_gram119_run64_eq : (box27704_15_gram119_run32.bind (run row27704Orientation.signs 16 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092)) = box27704_15_gram119_run64 := by decide +kernel

private theorem box27704_15_gram119_run : box27704_15_gram115_right.bind (run row27704Orientation.signs 80 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092a082a472a28197a0a490974042a7a1b57092a082b132ba81a28197a0a4909740a1b582b3b2837092a082b132ba81a28197a09740b398b986a1b586b382b3b2837092a082b132ba818621a2909740b398b98682b3b2837092a082b132613286219740b3986184b28392836492b982708297426132928142814231862182302130) = box27704_15_gram119_run64 :=
  run_from_eq row27704Orientation.signs 32 48 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092a082a472a28197a0a490974042a7a1b57092a082b132ba81a28197a0a4909740a1b582b3b2837092a082b132ba81a28197a09740b398b986a1b586b382b3b2837092a082b132ba818621a2909740b398b98682b3b2837092a082b132613286219740b3986184b28392836492b982708297426132928142814231862182302130 box27704_15_gram119_run0_eq (run_from_eq row27704Orientation.signs 32 16 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092a082a472a28197a0a490974042a7a1b57092a082b132ba81a28197a0a4909740a1b582b3b2837092a082b132ba81a28197a09740b398b986a1b586b382b3b283 box27704_15_gram119_run32_eq (box27704_15_gram119_run64_eq))

def box27704_15_gram119 : Tree 12 := .close 80 0xa970972070a9a082a28197a0a9709740a1b5a2747092ba81a470974042a77092a082a472a28197a0a490974042a7a1b57092a082b132ba81a28197a0a4909740a1b582b3b2837092a082b132ba81a28197a09740b398b986a1b586b382b3b2837092a082b132ba818621a2909740b398b98682b3b2837092a082b132613286219740b3986184b28392836492b982708297426132928142814231862182302130
private theorem box27704_15_gram119_checked : box27704_15_gram119.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram119_run (by decide +kernel)

def box27704_15_gram115 : Tree 12 := .split 11 0x40818741849061934081849043809180908340818130 2 3 (77413779309275) box27704_15_gram116 box27704_15_gram119
private theorem box27704_15_gram115_checked : box27704_15_gram115.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram115_run box27704_15_gram115_left_eq box27704_15_gram115_right_eq box27704_15_gram116_checked box27704_15_gram119_checked

private def box27704_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram114_right.bind (run row27704Orientation.signs 23 0x842042a7a472a481a281a1b58193ba8142819140b19881934091a280914091309083b98240818490918082308130))).map Grid.toRows)
private def box27704_15_gram120_run0 : Option (Grid 12) := box27704_15_gram120_run0Rows.map Grid.ofRows
private theorem box27704_15_gram120_run0_eq : (box27704_15_gram114_right.bind (run row27704Orientation.signs 23 0x842042a7a472a481a281a1b58193ba8142819140b19881934091a280914091309083b98240818490918082308130)) = box27704_15_gram120_run0 := by decide +kernel

private theorem box27704_15_gram120_run : box27704_15_gram114_right.bind (run row27704Orientation.signs 23 0x842042a7a472a481a281a1b58193ba8142819140b19881934091a280914091309083b98240818490918082308130) = box27704_15_gram120_run0 :=
  box27704_15_gram120_run0_eq

def box27704_15_gram120 : Tree 12 := .close 23 0x842042a7a472a481a281a1b58193ba8142819140b19881934091a280914091309083b98240818490918082308130
private theorem box27704_15_gram120_checked : box27704_15_gram120.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram120_run (by decide +kernel)

def box27704_15_gram114 : Tree 12 := .split 5 0x82b36132b28182302130 0 8 (143719492372233) box27704_15_gram115 box27704_15_gram120
private theorem box27704_15_gram114_checked : box27704_15_gram114.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram114_run box27704_15_gram114_left_eq box27704_15_gram114_right_eq box27704_15_gram115_checked box27704_15_gram120_checked

def box27704_15_gram98 : Tree 12 := .split 2 0xa0839083 2 3 (61567976857384) box27704_15_gram99 box27704_15_gram114
private theorem box27704_15_gram98_checked : box27704_15_gram98.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram98_run box27704_15_gram98_left_eq box27704_15_gram98_right_eq box27704_15_gram99_checked box27704_15_gram114_checked

private def box27704_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram97_right.bind (run row27704Orientation.signs 2 0x91409083))).map Grid.toRows)
private def box27704_15_gram121_run0 : Option (Grid 12) := box27704_15_gram121_run0Rows.map Grid.ofRows
private theorem box27704_15_gram121_run0_eq : (box27704_15_gram97_right.bind (run row27704Orientation.signs 2 0x91409083)) = box27704_15_gram121_run0 := by decide +kernel

private theorem box27704_15_gram121_run : box27704_15_gram97_right.bind (run row27704Orientation.signs 2 0x91409083) = box27704_15_gram121_run0 :=
  box27704_15_gram121_run0_eq

private def box27704_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram121_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box27704_15_gram121_left : Option (Grid 12) := box27704_15_gram121_leftRows.map Grid.ofRows
private theorem box27704_15_gram121_left_eq : splitChild? row27704Orientation.signs box27704_15_gram121_run0 0 0 2 3 (61567976857384) false = box27704_15_gram121_left := by decide +kernel

private def box27704_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram121_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box27704_15_gram121_right : Option (Grid 12) := box27704_15_gram121_rightRows.map Grid.ofRows
private theorem box27704_15_gram121_right_eq : splitChild? row27704Orientation.signs box27704_15_gram121_run0 0 0 2 3 (61567976857384) true = box27704_15_gram121_right := by decide +kernel

private theorem box27704_15_gram122_run : box27704_15_gram121_left.bind (run row27704Orientation.signs 0 0x0) = box27704_15_gram121_left :=
  run_from_zero row27704Orientation.signs 0 box27704_15_gram121_left

private def box27704_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram121_left 0 0 0 8 (187705735890370) false).map Grid.toRows)
private def box27704_15_gram122_left : Option (Grid 12) := box27704_15_gram122_leftRows.map Grid.ofRows
private theorem box27704_15_gram122_left_eq : splitChild? row27704Orientation.signs box27704_15_gram121_left 0 0 0 8 (187705735890370) false = box27704_15_gram122_left := by decide +kernel

private def box27704_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram121_left 0 0 0 8 (187705735890370) true).map Grid.toRows)
private def box27704_15_gram122_right : Option (Grid 12) := box27704_15_gram122_rightRows.map Grid.ofRows
private theorem box27704_15_gram122_right_eq : splitChild? row27704Orientation.signs box27704_15_gram121_left 0 0 0 8 (187705735890370) true = box27704_15_gram122_right := by decide +kernel

private def box27704_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram122_left.bind (run row27704Orientation.signs 4 0x1093918391808130))).map Grid.toRows)
private def box27704_15_gram123_run0 : Option (Grid 12) := box27704_15_gram123_run0Rows.map Grid.ofRows
private theorem box27704_15_gram123_run0_eq : (box27704_15_gram122_left.bind (run row27704Orientation.signs 4 0x1093918391808130)) = box27704_15_gram123_run0 := by decide +kernel

private theorem box27704_15_gram123_run : box27704_15_gram122_left.bind (run row27704Orientation.signs 4 0x1093918391808130) = box27704_15_gram123_run0 :=
  box27704_15_gram123_run0_eq

def box27704_15_gram123 : Tree 12 := .close 4 0x1093918391808130
private theorem box27704_15_gram123_checked : box27704_15_gram123.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram122_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram123_run (by decide +kernel)

private def box27704_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram122_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_15_gram124_run0 : Option (Grid 12) := box27704_15_gram124_run0Rows.map Grid.ofRows
private theorem box27704_15_gram124_run0_eq : (box27704_15_gram122_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_15_gram124_run0 := by decide +kernel

private theorem box27704_15_gram124_run : box27704_15_gram122_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_15_gram124_run0 :=
  box27704_15_gram124_run0_eq

def box27704_15_gram124 : Tree 12 := .close 3 0x983191808130
private theorem box27704_15_gram124_checked : box27704_15_gram124.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram122_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram124_run (by decide +kernel)

def box27704_15_gram122 : Tree 12 := .split 0 0x0 0 8 (187705735890370) box27704_15_gram123 box27704_15_gram124
private theorem box27704_15_gram122_checked : box27704_15_gram122.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram121_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram122_run box27704_15_gram122_left_eq box27704_15_gram122_right_eq box27704_15_gram123_checked box27704_15_gram124_checked

private def box27704_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram121_right.bind (run row27704Orientation.signs 2 0x32b88230))).map Grid.toRows)
private def box27704_15_gram125_run0 : Option (Grid 12) := box27704_15_gram125_run0Rows.map Grid.ofRows
private theorem box27704_15_gram125_run0_eq : (box27704_15_gram121_right.bind (run row27704Orientation.signs 2 0x32b88230)) = box27704_15_gram125_run0 := by decide +kernel

private theorem box27704_15_gram125_run : box27704_15_gram121_right.bind (run row27704Orientation.signs 2 0x32b88230) = box27704_15_gram125_run0 :=
  box27704_15_gram125_run0_eq

def box27704_15_gram125 : Tree 12 := .close 2 0x32b88230
private theorem box27704_15_gram125_checked : box27704_15_gram125.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram125_run (by decide +kernel)

def box27704_15_gram121 : Tree 12 := .split 2 0x91409083 2 3 (61567976857384) box27704_15_gram122 box27704_15_gram125
private theorem box27704_15_gram121_checked : box27704_15_gram121.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram121_run box27704_15_gram121_left_eq box27704_15_gram121_right_eq box27704_15_gram122_checked box27704_15_gram125_checked

def box27704_15_gram97 : Tree 12 := .split 0 0x0 0 8 (165712614131302) box27704_15_gram98 box27704_15_gram121
private theorem box27704_15_gram97_checked : box27704_15_gram97.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram97_run box27704_15_gram97_left_eq box27704_15_gram97_right_eq box27704_15_gram98_checked box27704_15_gram121_checked

private def box27704_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram96_right.bind (run row27704Orientation.signs 15 0x8062823032b8823080b3b032b281b02121303210b398b198b98282302130))).map Grid.toRows)
private def box27704_15_gram126_run0 : Option (Grid 12) := box27704_15_gram126_run0Rows.map Grid.ofRows
private theorem box27704_15_gram126_run0_eq : (box27704_15_gram96_right.bind (run row27704Orientation.signs 15 0x8062823032b8823080b3b032b281b02121303210b398b198b98282302130)) = box27704_15_gram126_run0 := by decide +kernel

private theorem box27704_15_gram126_run : box27704_15_gram96_right.bind (run row27704Orientation.signs 15 0x8062823032b8823080b3b032b281b02121303210b398b198b98282302130) = box27704_15_gram126_run0 :=
  box27704_15_gram126_run0_eq

def box27704_15_gram126 : Tree 12 := .close 15 0x8062823032b8823080b3b032b281b02121303210b398b198b98282302130
private theorem box27704_15_gram126_checked : box27704_15_gram126.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram126_run (by decide +kernel)

def box27704_15_gram96 : Tree 12 := .split 0 0x0 2 3 (93259581761167) box27704_15_gram97 box27704_15_gram126
theorem box27704_15_gram96_checked : box27704_15_gram96.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram96_run box27704_15_gram96_left_eq box27704_15_gram96_right_eq box27704_15_gram97_checked box27704_15_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
