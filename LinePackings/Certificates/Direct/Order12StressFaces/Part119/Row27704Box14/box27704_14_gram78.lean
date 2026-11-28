module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

/-! # Gram checks for row 27704 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_14_gram78_run : box27704_14_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_14_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_14_gram0_right

private def box27704_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram0_right 0 0 2 3 (92434833152021) false).map Grid.toRows)
private def box27704_14_gram78_left : Option (Grid 12) := box27704_14_gram78_leftRows.map Grid.ofRows
private theorem box27704_14_gram78_left_eq : splitChild? row27704Orientation.signs box27704_14_gram0_right 0 0 2 3 (92434833152021) false = box27704_14_gram78_left := by decide +kernel

private def box27704_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram0_right 0 0 2 3 (92434833152021) true).map Grid.toRows)
private def box27704_14_gram78_right : Option (Grid 12) := box27704_14_gram78_rightRows.map Grid.ofRows
private theorem box27704_14_gram78_right_eq : splitChild? row27704Orientation.signs box27704_14_gram0_right 0 0 2 3 (92434833152021) true = box27704_14_gram78_right := by decide +kernel

private def box27704_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram78_left.bind (run row27704Orientation.signs 1 0x82b3))).map Grid.toRows)
private def box27704_14_gram79_run0 : Option (Grid 12) := box27704_14_gram79_run0Rows.map Grid.ofRows
private theorem box27704_14_gram79_run0_eq : (box27704_14_gram78_left.bind (run row27704Orientation.signs 1 0x82b3)) = box27704_14_gram79_run0 := by decide +kernel

private theorem box27704_14_gram79_run : box27704_14_gram78_left.bind (run row27704Orientation.signs 1 0x82b3) = box27704_14_gram79_run0 :=
  box27704_14_gram79_run0_eq

private def box27704_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram79_run0 0 0 0 8 (165176446014548) false).map Grid.toRows)
private def box27704_14_gram79_left : Option (Grid 12) := box27704_14_gram79_leftRows.map Grid.ofRows
private theorem box27704_14_gram79_left_eq : splitChild? row27704Orientation.signs box27704_14_gram79_run0 0 0 0 8 (165176446014548) false = box27704_14_gram79_left := by decide +kernel

private def box27704_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram79_run0 0 0 0 8 (165176446014548) true).map Grid.toRows)
private def box27704_14_gram79_right : Option (Grid 12) := box27704_14_gram79_rightRows.map Grid.ofRows
private theorem box27704_14_gram79_right_eq : splitChild? row27704Orientation.signs box27704_14_gram79_run0 0 0 0 8 (165176446014548) true = box27704_14_gram79_right := by decide +kernel

private def box27704_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram79_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_14_gram80_run0 : Option (Grid 12) := box27704_14_gram80_run0Rows.map Grid.ofRows
private theorem box27704_14_gram80_run0_eq : (box27704_14_gram79_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_14_gram80_run0 := by decide +kernel

private theorem box27704_14_gram80_run : box27704_14_gram79_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_14_gram80_run0 :=
  box27704_14_gram80_run0_eq

private def box27704_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram80_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box27704_14_gram80_left : Option (Grid 12) := box27704_14_gram80_leftRows.map Grid.ofRows
private theorem box27704_14_gram80_left_eq : splitChild? row27704Orientation.signs box27704_14_gram80_run0 0 0 2 3 (60606597705365) false = box27704_14_gram80_left := by decide +kernel

private def box27704_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram80_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box27704_14_gram80_right : Option (Grid 12) := box27704_14_gram80_rightRows.map Grid.ofRows
private theorem box27704_14_gram80_right_eq : splitChild? row27704Orientation.signs box27704_14_gram80_run0 0 0 2 3 (60606597705365) true = box27704_14_gram80_right := by decide +kernel

private def box27704_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram80_left.bind (run row27704Orientation.signs 3 0xb132b2632130))).map Grid.toRows)
private def box27704_14_gram81_run0 : Option (Grid 12) := box27704_14_gram81_run0Rows.map Grid.ofRows
private theorem box27704_14_gram81_run0_eq : (box27704_14_gram80_left.bind (run row27704Orientation.signs 3 0xb132b2632130)) = box27704_14_gram81_run0 := by decide +kernel

private theorem box27704_14_gram81_run : box27704_14_gram80_left.bind (run row27704Orientation.signs 3 0xb132b2632130) = box27704_14_gram81_run0 :=
  box27704_14_gram81_run0_eq

private def box27704_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram81_run0 0 0 0 8 (143099958150569) false).map Grid.toRows)
private def box27704_14_gram81_left : Option (Grid 12) := box27704_14_gram81_leftRows.map Grid.ofRows
private theorem box27704_14_gram81_left_eq : splitChild? row27704Orientation.signs box27704_14_gram81_run0 0 0 0 8 (143099958150569) false = box27704_14_gram81_left := by decide +kernel

private def box27704_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram81_run0 0 0 0 8 (143099958150569) true).map Grid.toRows)
private def box27704_14_gram81_right : Option (Grid 12) := box27704_14_gram81_rightRows.map Grid.ofRows
private theorem box27704_14_gram81_right_eq : splitChild? row27704Orientation.signs box27704_14_gram81_run0 0 0 0 8 (143099958150569) true = box27704_14_gram81_right := by decide +kernel

private def box27704_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram81_left.bind (run row27704Orientation.signs 8 0x84904081849040818490908343808130))).map Grid.toRows)
private def box27704_14_gram82_run0 : Option (Grid 12) := box27704_14_gram82_run0Rows.map Grid.ofRows
private theorem box27704_14_gram82_run0_eq : (box27704_14_gram81_left.bind (run row27704Orientation.signs 8 0x84904081849040818490908343808130)) = box27704_14_gram82_run0 := by decide +kernel

private theorem box27704_14_gram82_run : box27704_14_gram81_left.bind (run row27704Orientation.signs 8 0x84904081849040818490908343808130) = box27704_14_gram82_run0 :=
  box27704_14_gram82_run0_eq

private def box27704_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram82_run0 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box27704_14_gram82_left : Option (Grid 12) := box27704_14_gram82_leftRows.map Grid.ofRows
private theorem box27704_14_gram82_left_eq : splitChild? row27704Orientation.signs box27704_14_gram82_run0 0 0 2 3 (44692479982037) false = box27704_14_gram82_left := by decide +kernel

private def box27704_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram82_run0 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box27704_14_gram82_right : Option (Grid 12) := box27704_14_gram82_rightRows.map Grid.ofRows
private theorem box27704_14_gram82_right_eq : splitChild? row27704Orientation.signs box27704_14_gram82_run0 0 0 2 3 (44692479982037) true = box27704_14_gram82_right := by decide +kernel

private def box27704_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram82_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_14_gram83_run0 : Option (Grid 12) := box27704_14_gram83_run0Rows.map Grid.ofRows
private theorem box27704_14_gram83_run0_eq : (box27704_14_gram82_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_14_gram83_run0 := by decide +kernel

private theorem box27704_14_gram83_run : box27704_14_gram82_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_14_gram83_run0 :=
  box27704_14_gram83_run0_eq

private def box27704_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram83_run0 0 0 0 8 (132061714218579) false).map Grid.toRows)
private def box27704_14_gram83_left : Option (Grid 12) := box27704_14_gram83_leftRows.map Grid.ofRows
private theorem box27704_14_gram83_left_eq : splitChild? row27704Orientation.signs box27704_14_gram83_run0 0 0 0 8 (132061714218579) false = box27704_14_gram83_left := by decide +kernel

private def box27704_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram83_run0 0 0 0 8 (132061714218579) true).map Grid.toRows)
private def box27704_14_gram83_right : Option (Grid 12) := box27704_14_gram83_rightRows.map Grid.ofRows
private theorem box27704_14_gram83_right_eq : splitChild? row27704Orientation.signs box27704_14_gram83_run0 0 0 0 8 (132061714218579) true = box27704_14_gram83_right := by decide +kernel

private def box27704_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram83_left.bind (run row27704Orientation.signs 9 0x769270949784408184909283908382308130))).map Grid.toRows)
private def box27704_14_gram84_run0 : Option (Grid 12) := box27704_14_gram84_run0Rows.map Grid.ofRows
private theorem box27704_14_gram84_run0_eq : (box27704_14_gram83_left.bind (run row27704Orientation.signs 9 0x769270949784408184909283908382308130)) = box27704_14_gram84_run0 := by decide +kernel

private theorem box27704_14_gram84_run : box27704_14_gram83_left.bind (run row27704Orientation.signs 9 0x769270949784408184909283908382308130) = box27704_14_gram84_run0 :=
  box27704_14_gram84_run0_eq

private def box27704_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram84_run0 0 0 2 3 (36735421120373) false).map Grid.toRows)
private def box27704_14_gram84_left : Option (Grid 12) := box27704_14_gram84_leftRows.map Grid.ofRows
private theorem box27704_14_gram84_left_eq : splitChild? row27704Orientation.signs box27704_14_gram84_run0 0 0 2 3 (36735421120373) false = box27704_14_gram84_left := by decide +kernel

private def box27704_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram84_run0 0 0 2 3 (36735421120373) true).map Grid.toRows)
private def box27704_14_gram84_right : Option (Grid 12) := box27704_14_gram84_rightRows.map Grid.ofRows
private theorem box27704_14_gram84_right_eq : splitChild? row27704Orientation.signs box27704_14_gram84_run0 0 0 2 3 (36735421120373) true = box27704_14_gram84_right := by decide +kernel

private def box27704_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram84_left.bind (run row27704Orientation.signs 24 0xb283825385b2b35252a7a287a2b587a5ba8552b37563b26385b2b3827632853252b665b3b263b3827382823052307320))).map Grid.toRows)
private def box27704_14_gram85_run0 : Option (Grid 12) := box27704_14_gram85_run0Rows.map Grid.ofRows
private theorem box27704_14_gram85_run0_eq : (box27704_14_gram84_left.bind (run row27704Orientation.signs 24 0xb283825385b2b35252a7a287a2b587a5ba8552b37563b26385b2b3827632853252b665b3b263b3827382823052307320)) = box27704_14_gram85_run0 := by decide +kernel

private theorem box27704_14_gram85_run : box27704_14_gram84_left.bind (run row27704Orientation.signs 24 0xb283825385b2b35252a7a287a2b587a5ba8552b37563b26385b2b3827632853252b665b3b263b3827382823052307320) = box27704_14_gram85_run0 :=
  box27704_14_gram85_run0_eq

def box27704_14_gram85 : Tree 12 := .close 24 0xb283825385b2b35252a7a287a2b587a5ba8552b37563b26385b2b3827632853252b665b3b263b3827382823052307320
private theorem box27704_14_gram85_checked : box27704_14_gram85.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram85_run (by decide +kernel)

private def box27704_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram84_right.bind (run row27704Orientation.signs 9 0x8421824042a7a481a281a1b5b13282302130))).map Grid.toRows)
private def box27704_14_gram86_run0 : Option (Grid 12) := box27704_14_gram86_run0Rows.map Grid.ofRows
private theorem box27704_14_gram86_run0_eq : (box27704_14_gram84_right.bind (run row27704Orientation.signs 9 0x8421824042a7a481a281a1b5b13282302130)) = box27704_14_gram86_run0 := by decide +kernel

private theorem box27704_14_gram86_run : box27704_14_gram84_right.bind (run row27704Orientation.signs 9 0x8421824042a7a481a281a1b5b13282302130) = box27704_14_gram86_run0 :=
  box27704_14_gram86_run0_eq

def box27704_14_gram86 : Tree 12 := .close 9 0x8421824042a7a481a281a1b5b13282302130
private theorem box27704_14_gram86_checked : box27704_14_gram86.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram86_run (by decide +kernel)

def box27704_14_gram84 : Tree 12 := .split 9 0x769270949784408184909283908382308130 2 3 (36735421120373) box27704_14_gram85 box27704_14_gram86
private theorem box27704_14_gram84_checked : box27704_14_gram84.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram84_run box27704_14_gram84_left_eq box27704_14_gram84_right_eq box27704_14_gram85_checked box27704_14_gram86_checked

private def box27704_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram83_right.bind (run row27704Orientation.signs 17 0x40818490a091a0814081874184909180914090837182a09140818490918082308130))).map Grid.toRows)
private def box27704_14_gram87_run0 : Option (Grid 12) := box27704_14_gram87_run0Rows.map Grid.ofRows
private theorem box27704_14_gram87_run0_eq : (box27704_14_gram83_right.bind (run row27704Orientation.signs 17 0x40818490a091a0814081874184909180914090837182a09140818490918082308130)) = box27704_14_gram87_run0 := by decide +kernel

private theorem box27704_14_gram87_run : box27704_14_gram83_right.bind (run row27704Orientation.signs 17 0x40818490a091a0814081874184909180914090837182a09140818490918082308130) = box27704_14_gram87_run0 :=
  box27704_14_gram87_run0_eq

private def box27704_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram87_run0 0 0 2 3 (36735421120373) false).map Grid.toRows)
private def box27704_14_gram87_left : Option (Grid 12) := box27704_14_gram87_leftRows.map Grid.ofRows
private theorem box27704_14_gram87_left_eq : splitChild? row27704Orientation.signs box27704_14_gram87_run0 0 0 2 3 (36735421120373) false = box27704_14_gram87_left := by decide +kernel

private def box27704_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram87_run0 0 0 2 3 (36735421120373) true).map Grid.toRows)
private def box27704_14_gram87_right : Option (Grid 12) := box27704_14_gram87_rightRows.map Grid.ofRows
private theorem box27704_14_gram87_right_eq : splitChild? row27704Orientation.signs box27704_14_gram87_run0 0 0 2 3 (36735421120373) true = box27704_14_gram87_right := by decide +kernel

private def box27704_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram87_left.bind (run row27704Orientation.signs 32 0x521052b882b721a7a2b5b7a5ba85718482745273b26385b273827182ba32b732753287a1a3818541734154215321b7a8a287a1b5718452b373827182ba32b13287a152b0a380b0a8a287a1b57184b382ba32b13250b187a1a281a081a380a287a1b57184b263b382b182ba32b032a0818741a2b8a287a1b5b263b382b18271824281a380823052302130))).map Grid.toRows)
private def box27704_14_gram88_run0 : Option (Grid 12) := box27704_14_gram88_run0Rows.map Grid.ofRows
private theorem box27704_14_gram88_run0_eq : (box27704_14_gram87_left.bind (run row27704Orientation.signs 32 0x521052b882b721a7a2b5b7a5ba85718482745273b26385b273827182ba32b732753287a1a3818541734154215321b7a8a287a1b5718452b373827182ba32b13287a152b0a380b0a8a287a1b57184b382ba32b13250b187a1a281a081a380a287a1b57184b263b382b182ba32b032a0818741a2b8a287a1b5b263b382b18271824281a380823052302130)) = box27704_14_gram88_run0 := by decide +kernel

private def box27704_14_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram88_run0.bind (run row27704Orientation.signs 32 0x521052b882b721a7a2b5b7a5ba85718482745273b26385b273827182ba32b732753287a1a3818541734154215321b7a8a287a1b5718452b373827182ba32b13287a152b0a380b0a8a287))).map Grid.toRows)
private def box27704_14_gram88_run32 : Option (Grid 12) := box27704_14_gram88_run32Rows.map Grid.ofRows
private theorem box27704_14_gram88_run32_eq : (box27704_14_gram88_run0.bind (run row27704Orientation.signs 32 0x521052b882b721a7a2b5b7a5ba85718482745273b26385b273827182ba32b732753287a1a3818541734154215321b7a8a287a1b5718452b373827182ba32b13287a152b0a380b0a8a287)) = box27704_14_gram88_run32 := by decide +kernel

private def box27704_14_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram88_run32.bind (run row27704Orientation.signs 5 0x521052b882b721a7a2b5))).map Grid.toRows)
private def box27704_14_gram88_run64 : Option (Grid 12) := box27704_14_gram88_run64Rows.map Grid.ofRows
private theorem box27704_14_gram88_run64_eq : (box27704_14_gram88_run32.bind (run row27704Orientation.signs 5 0x521052b882b721a7a2b5)) = box27704_14_gram88_run64 := by decide +kernel

private theorem box27704_14_gram88_run : box27704_14_gram87_left.bind (run row27704Orientation.signs 69 0x521052b882b721a7a2b5b7a5ba85718482745273b26385b273827182ba32b732753287a1a3818541734154215321b7a8a287a1b5718452b373827182ba32b13287a152b0a380b0a8a287a1b57184b382ba32b13250b187a1a281a081a380a287a1b57184b263b382b182ba32b032a0818741a2b8a287a1b5b263b382b18271824281a380823052302130) = box27704_14_gram88_run64 :=
  run_from_eq row27704Orientation.signs 32 37 0x521052b882b721a7a2b5b7a5ba85718482745273b26385b273827182ba32b732753287a1a3818541734154215321b7a8a287a1b5718452b373827182ba32b13287a152b0a380b0a8a287a1b57184b382ba32b13250b187a1a281a081a380a287a1b57184b263b382b182ba32b032a0818741a2b8a287a1b5b263b382b18271824281a380823052302130 box27704_14_gram88_run0_eq (run_from_eq row27704Orientation.signs 32 5 0x521052b882b721a7a2b5b7a5ba85718482745273b26385b273827182ba32b732753287a1a3818541734154215321b7a8a287a1b5718452b373827182ba32b13287a152b0a380b0a8a287 box27704_14_gram88_run32_eq (box27704_14_gram88_run64_eq))

def box27704_14_gram88 : Tree 12 := .close 69 0x521052b882b721a7a2b5b7a5ba85718482745273b26385b273827182ba32b732753287a1a3818541734154215321b7a8a287a1b5718452b373827182ba32b13287a152b0a380b0a8a287a1b57184b382ba32b13250b187a1a281a081a380a287a1b57184b263b382b182ba32b032a0818741a2b8a287a1b5b263b382b18271824281a380823052302130
private theorem box27704_14_gram88_checked : box27704_14_gram88.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram88_run (by decide +kernel)

private def box27704_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram87_right.bind (run row27704Orientation.signs 18 0x82a4a284a274a472a481a28142a7a1b5a274a472b132a28142814231a480823021304310))).map Grid.toRows)
private def box27704_14_gram89_run0 : Option (Grid 12) := box27704_14_gram89_run0Rows.map Grid.ofRows
private theorem box27704_14_gram89_run0_eq : (box27704_14_gram87_right.bind (run row27704Orientation.signs 18 0x82a4a284a274a472a481a28142a7a1b5a274a472b132a28142814231a480823021304310)) = box27704_14_gram89_run0 := by decide +kernel

private theorem box27704_14_gram89_run : box27704_14_gram87_right.bind (run row27704Orientation.signs 18 0x82a4a284a274a472a481a28142a7a1b5a274a472b132a28142814231a480823021304310) = box27704_14_gram89_run0 :=
  box27704_14_gram89_run0_eq

def box27704_14_gram89 : Tree 12 := .close 18 0x82a4a284a274a472a481a28142a7a1b5a274a472b132a28142814231a480823021304310
private theorem box27704_14_gram89_checked : box27704_14_gram89.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram89_run (by decide +kernel)

def box27704_14_gram87 : Tree 12 := .split 17 0x40818490a091a0814081874184909180914090837182a09140818490918082308130 2 3 (36735421120373) box27704_14_gram88 box27704_14_gram89
private theorem box27704_14_gram87_checked : box27704_14_gram87.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram87_run box27704_14_gram87_left_eq box27704_14_gram87_right_eq box27704_14_gram88_checked box27704_14_gram89_checked

def box27704_14_gram83 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (132061714218579) box27704_14_gram84 box27704_14_gram87
private theorem box27704_14_gram83_checked : box27704_14_gram83.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram83_run box27704_14_gram83_left_eq box27704_14_gram83_right_eq box27704_14_gram84_checked box27704_14_gram87_checked

private def box27704_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram82_right.bind (run row27704Orientation.signs 28 0x42a7a284a47282a1849042a7a274a472a481a2814031432142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b1324281423182302130))).map Grid.toRows)
private def box27704_14_gram90_run0 : Option (Grid 12) := box27704_14_gram90_run0Rows.map Grid.ofRows
private theorem box27704_14_gram90_run0_eq : (box27704_14_gram82_right.bind (run row27704Orientation.signs 28 0x42a7a284a47282a1849042a7a274a472a481a2814031432142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b1324281423182302130)) = box27704_14_gram90_run0 := by decide +kernel

private theorem box27704_14_gram90_run : box27704_14_gram82_right.bind (run row27704Orientation.signs 28 0x42a7a284a47282a1849042a7a274a472a481a2814031432142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b1324281423182302130) = box27704_14_gram90_run0 :=
  box27704_14_gram90_run0_eq

def box27704_14_gram90 : Tree 12 := .close 28 0x42a7a284a47282a1849042a7a274a472a481a2814031432142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b1324281423182302130
private theorem box27704_14_gram90_checked : box27704_14_gram90.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram90_run (by decide +kernel)

def box27704_14_gram82 : Tree 12 := .split 8 0x84904081849040818490908343808130 2 3 (44692479982037) box27704_14_gram83 box27704_14_gram90
private theorem box27704_14_gram82_checked : box27704_14_gram82.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram81_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram82_run box27704_14_gram82_left_eq box27704_14_gram82_right_eq box27704_14_gram83_checked box27704_14_gram90_checked

private def box27704_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram81_right.bind (run row27704Orientation.signs 32 0x81939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380919140819340919140409191409130a0839083408191808130))).map Grid.toRows)
private def box27704_14_gram91_run0 : Option (Grid 12) := box27704_14_gram91_run0Rows.map Grid.ofRows
private theorem box27704_14_gram91_run0_eq : (box27704_14_gram81_right.bind (run row27704Orientation.signs 32 0x81939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380919140819340919140409191409130a0839083408191808130)) = box27704_14_gram91_run0 := by decide +kernel

private def box27704_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram91_run0.bind (run row27704Orientation.signs 32 0x81939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081))).map Grid.toRows)
private def box27704_14_gram91_run32 : Option (Grid 12) := box27704_14_gram91_run32Rows.map Grid.ofRows
private theorem box27704_14_gram91_run32_eq : (box27704_14_gram91_run0.bind (run row27704Orientation.signs 32 0x81939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081)) = box27704_14_gram91_run32 := by decide +kernel

private def box27704_14_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram91_run32.bind (run row27704Orientation.signs 12 0x819390834081804184909140913081308193908340818041))).map Grid.toRows)
private def box27704_14_gram91_run64 : Option (Grid 12) := box27704_14_gram91_run64Rows.map Grid.ofRows
private theorem box27704_14_gram91_run64_eq : (box27704_14_gram91_run32.bind (run row27704Orientation.signs 12 0x819390834081804184909140913081308193908340818041)) = box27704_14_gram91_run64 := by decide +kernel

private theorem box27704_14_gram91_run : box27704_14_gram81_right.bind (run row27704Orientation.signs 76 0x81939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380919140819340919140409191409130a0839083408191808130) = box27704_14_gram91_run64 :=
  run_from_eq row27704Orientation.signs 32 44 0x81939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380919140819340919140409191409130a0839083408191808130 box27704_14_gram91_run0_eq (run_from_eq row27704Orientation.signs 32 12 0x81939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081 box27704_14_gram91_run32_eq (box27704_14_gram91_run64_eq))

private def box27704_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram91_run64 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box27704_14_gram91_left : Option (Grid 12) := box27704_14_gram91_leftRows.map Grid.ofRows
private theorem box27704_14_gram91_left_eq : splitChild? row27704Orientation.signs box27704_14_gram91_run64 0 0 2 3 (44692479982037) false = box27704_14_gram91_left := by decide +kernel

private def box27704_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram91_run64 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box27704_14_gram91_right : Option (Grid 12) := box27704_14_gram91_rightRows.map Grid.ofRows
private theorem box27704_14_gram91_right_eq : splitChild? row27704Orientation.signs box27704_14_gram91_run64 0 0 2 3 (44692479982037) true = box27704_14_gram91_right := by decide +kernel

private def box27704_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram91_left.bind (run row27704Orientation.signs 28 0x9140913090849083408380434391408184908190914080948193908340818041849081909140913081939083408180418490914091308130))).map Grid.toRows)
private def box27704_14_gram92_run0 : Option (Grid 12) := box27704_14_gram92_run0Rows.map Grid.ofRows
private theorem box27704_14_gram92_run0_eq : (box27704_14_gram91_left.bind (run row27704Orientation.signs 28 0x9140913090849083408380434391408184908190914080948193908340818041849081909140913081939083408180418490914091308130)) = box27704_14_gram92_run0 := by decide +kernel

private theorem box27704_14_gram92_run : box27704_14_gram91_left.bind (run row27704Orientation.signs 28 0x9140913090849083408380434391408184908190914080948193908340818041849081909140913081939083408180418490914091308130) = box27704_14_gram92_run0 :=
  box27704_14_gram92_run0_eq

def box27704_14_gram92 : Tree 12 := .close 28 0x9140913090849083408380434391408184908190914080948193908340818041849081909140913081939083408180418490914091308130
private theorem box27704_14_gram92_checked : box27704_14_gram92.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram91_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram92_run (by decide +kernel)

private def box27704_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram91_right.bind (run row27704Orientation.signs 30 0x21a8a1b5a2748193a472ba81a281428184908190a4804280914082309130b198a1b581939083b982b132a091ba814081804184909230823091302130))).map Grid.toRows)
private def box27704_14_gram93_run0 : Option (Grid 12) := box27704_14_gram93_run0Rows.map Grid.ofRows
private theorem box27704_14_gram93_run0_eq : (box27704_14_gram91_right.bind (run row27704Orientation.signs 30 0x21a8a1b5a2748193a472ba81a281428184908190a4804280914082309130b198a1b581939083b982b132a091ba814081804184909230823091302130)) = box27704_14_gram93_run0 := by decide +kernel

private theorem box27704_14_gram93_run : box27704_14_gram91_right.bind (run row27704Orientation.signs 30 0x21a8a1b5a2748193a472ba81a281428184908190a4804280914082309130b198a1b581939083b982b132a091ba814081804184909230823091302130) = box27704_14_gram93_run0 :=
  box27704_14_gram93_run0_eq

def box27704_14_gram93 : Tree 12 := .close 30 0x21a8a1b5a2748193a472ba81a281428184908190a4804280914082309130b198a1b581939083b982b132a091ba814081804184909230823091302130
private theorem box27704_14_gram93_checked : box27704_14_gram93.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram93_run (by decide +kernel)

def box27704_14_gram91 : Tree 12 := .split 76 0x81939083408180418490914091308130819390834081804184909140913081308193908340818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380919140819340919140409191409130a0839083408191808130 2 3 (44692479982037) box27704_14_gram92 box27704_14_gram93
private theorem box27704_14_gram91_checked : box27704_14_gram91.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram81_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram91_run box27704_14_gram91_left_eq box27704_14_gram91_right_eq box27704_14_gram92_checked box27704_14_gram93_checked

def box27704_14_gram81 : Tree 12 := .split 3 0xb132b2632130 0 8 (143099958150569) box27704_14_gram82 box27704_14_gram91
private theorem box27704_14_gram81_checked : box27704_14_gram81.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram81_run box27704_14_gram81_left_eq box27704_14_gram81_right_eq box27704_14_gram82_checked box27704_14_gram91_checked

private def box27704_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram80_right.bind (run row27704Orientation.signs 3 0xb28182302130))).map Grid.toRows)
private def box27704_14_gram94_run0 : Option (Grid 12) := box27704_14_gram94_run0Rows.map Grid.ofRows
private theorem box27704_14_gram94_run0_eq : (box27704_14_gram80_right.bind (run row27704Orientation.signs 3 0xb28182302130)) = box27704_14_gram94_run0 := by decide +kernel

private theorem box27704_14_gram94_run : box27704_14_gram80_right.bind (run row27704Orientation.signs 3 0xb28182302130) = box27704_14_gram94_run0 :=
  box27704_14_gram94_run0_eq

private def box27704_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram94_run0 0 0 0 8 (143099958150569) false).map Grid.toRows)
private def box27704_14_gram94_left : Option (Grid 12) := box27704_14_gram94_leftRows.map Grid.ofRows
private theorem box27704_14_gram94_left_eq : splitChild? row27704Orientation.signs box27704_14_gram94_run0 0 0 0 8 (143099958150569) false = box27704_14_gram94_left := by decide +kernel

private def box27704_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram94_run0 0 0 0 8 (143099958150569) true).map Grid.toRows)
private def box27704_14_gram94_right : Option (Grid 12) := box27704_14_gram94_rightRows.map Grid.ofRows
private theorem box27704_14_gram94_right_eq : splitChild? row27704Orientation.signs box27704_14_gram94_run0 0 0 0 8 (143099958150569) true = box27704_14_gram94_right := by decide +kernel

private def box27704_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram94_left.bind (run row27704Orientation.signs 10 0x8490408187418490918461939180908343808130))).map Grid.toRows)
private def box27704_14_gram95_run0 : Option (Grid 12) := box27704_14_gram95_run0Rows.map Grid.ofRows
private theorem box27704_14_gram95_run0_eq : (box27704_14_gram94_left.bind (run row27704Orientation.signs 10 0x8490408187418490918461939180908343808130)) = box27704_14_gram95_run0 := by decide +kernel

private theorem box27704_14_gram95_run : box27704_14_gram94_left.bind (run row27704Orientation.signs 10 0x8490408187418490918461939180908343808130) = box27704_14_gram95_run0 :=
  box27704_14_gram95_run0_eq

private def box27704_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram95_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box27704_14_gram95_left : Option (Grid 12) := box27704_14_gram95_leftRows.map Grid.ofRows
private theorem box27704_14_gram95_left_eq : splitChild? row27704Orientation.signs box27704_14_gram95_run0 0 0 2 3 (76520715428693) false = box27704_14_gram95_left := by decide +kernel

private def box27704_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram95_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box27704_14_gram95_right : Option (Grid 12) := box27704_14_gram95_rightRows.map Grid.ofRows
private theorem box27704_14_gram95_right_eq : splitChild? row27704Orientation.signs box27704_14_gram95_run0 0 0 2 3 (76520715428693) true = box27704_14_gram95_right := by decide +kernel

private def box27704_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram95_left.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b2634231a2802130))).map Grid.toRows)
private def box27704_14_gram96_run0 : Option (Grid 12) := box27704_14_gram96_run0Rows.map Grid.ofRows
private theorem box27704_14_gram96_run0_eq : (box27704_14_gram95_left.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b2634231a2802130)) = box27704_14_gram96_run0 := by decide +kernel

private theorem box27704_14_gram96_run : box27704_14_gram95_left.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b2634231a2802130) = box27704_14_gram96_run0 :=
  box27704_14_gram96_run0_eq

private def box27704_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram96_run0 0 0 0 8 (132061714218579) false).map Grid.toRows)
private def box27704_14_gram96_left : Option (Grid 12) := box27704_14_gram96_leftRows.map Grid.ofRows
private theorem box27704_14_gram96_left_eq : splitChild? row27704Orientation.signs box27704_14_gram96_run0 0 0 0 8 (132061714218579) false = box27704_14_gram96_left := by decide +kernel

private def box27704_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram96_run0 0 0 0 8 (132061714218579) true).map Grid.toRows)
private def box27704_14_gram96_right : Option (Grid 12) := box27704_14_gram96_rightRows.map Grid.ofRows
private theorem box27704_14_gram96_right_eq : splitChild? row27704Orientation.signs box27704_14_gram96_run0 0 0 0 8 (132061714218579) true = box27704_14_gram96_right := by decide +kernel

private def box27704_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram96_left.bind (run row27704Orientation.signs 29 0x40a880a4a094a082a472a28142a7a1b5a274a472ba81a480b19842a7b982a09140818490a480918092839083a082a091a2814081918082308130))).map Grid.toRows)
private def box27704_14_gram97_run0 : Option (Grid 12) := box27704_14_gram97_run0Rows.map Grid.ofRows
private theorem box27704_14_gram97_run0_eq : (box27704_14_gram96_left.bind (run row27704Orientation.signs 29 0x40a880a4a094a082a472a28142a7a1b5a274a472ba81a480b19842a7b982a09140818490a480918092839083a082a091a2814081918082308130)) = box27704_14_gram97_run0 := by decide +kernel

private theorem box27704_14_gram97_run : box27704_14_gram96_left.bind (run row27704Orientation.signs 29 0x40a880a4a094a082a472a28142a7a1b5a274a472ba81a480b19842a7b982a09140818490a480918092839083a082a091a2814081918082308130) = box27704_14_gram97_run0 :=
  box27704_14_gram97_run0_eq

def box27704_14_gram97 : Tree 12 := .close 29 0x40a880a4a094a082a472a28142a7a1b5a274a472ba81a480b19842a7b982a09140818490a480918092839083a082a091a2814081918082308130
private theorem box27704_14_gram97_checked : box27704_14_gram97.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram96_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram97_run (by decide +kernel)

private def box27704_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram96_right.bind (run row27704Orientation.signs 17 0x94324321924042a7a274a472a48042a7a083a082a481a28192814081849082308130))).map Grid.toRows)
private def box27704_14_gram98_run0 : Option (Grid 12) := box27704_14_gram98_run0Rows.map Grid.ofRows
private theorem box27704_14_gram98_run0_eq : (box27704_14_gram96_right.bind (run row27704Orientation.signs 17 0x94324321924042a7a274a472a48042a7a083a082a481a28192814081849082308130)) = box27704_14_gram98_run0 := by decide +kernel

private theorem box27704_14_gram98_run : box27704_14_gram96_right.bind (run row27704Orientation.signs 17 0x94324321924042a7a274a472a48042a7a083a082a481a28192814081849082308130) = box27704_14_gram98_run0 :=
  box27704_14_gram98_run0_eq

def box27704_14_gram98 : Tree 12 := .close 17 0x94324321924042a7a274a472a48042a7a083a082a481a28192814081849082308130
private theorem box27704_14_gram98_checked : box27704_14_gram98.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram98_run (by decide +kernel)

def box27704_14_gram96 : Tree 12 := .split 7 0xa1b5ba81b132b2634231a2802130 0 8 (132061714218579) box27704_14_gram97 box27704_14_gram98
private theorem box27704_14_gram96_checked : box27704_14_gram96.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram95_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram96_run box27704_14_gram96_left_eq box27704_14_gram96_right_eq box27704_14_gram97_checked box27704_14_gram98_checked

private def box27704_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram95_right.bind (run row27704Orientation.signs 32 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082a472b132a2814031432197a0974042a782b3b2837092a082a281a4909740b398b986a1b586b37092a082ba818621a2909740a0827082b13261328741618482b3b2839283649271829742928142814231862182302130))).map Grid.toRows)
private def box27704_14_gram99_run0 : Option (Grid 12) := box27704_14_gram99_run0Rows.map Grid.ofRows
private theorem box27704_14_gram99_run0_eq : (box27704_14_gram95_right.bind (run row27704Orientation.signs 32 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082a472b132a2814031432197a0974042a782b3b2837092a082a281a4909740b398b986a1b586b37092a082ba818621a2909740a0827082b13261328741618482b3b2839283649271829742928142814231862182302130)) = box27704_14_gram99_run0 := by decide +kernel

private def box27704_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram99_run0.bind (run row27704Orientation.signs 23 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082a472b132a2814031432197a0974042a782b3b2837092))).map Grid.toRows)
private def box27704_14_gram99_run32 : Option (Grid 12) := box27704_14_gram99_run32Rows.map Grid.ofRows
private theorem box27704_14_gram99_run32_eq : (box27704_14_gram99_run0.bind (run row27704Orientation.signs 23 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082a472b132a2814031432197a0974042a782b3b2837092)) = box27704_14_gram99_run32 := by decide +kernel

private theorem box27704_14_gram99_run : box27704_14_gram95_right.bind (run row27704Orientation.signs 55 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082a472b132a2814031432197a0974042a782b3b2837092a082a281a4909740b398b986a1b586b37092a082ba818621a2909740a0827082b13261328741618482b3b2839283649271829742928142814231862182302130) = box27704_14_gram99_run32 :=
  run_from_eq row27704Orientation.signs 32 23 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082a472b132a2814031432197a0974042a782b3b2837092a082a281a4909740b398b986a1b586b37092a082ba818621a2909740a0827082b13261328741618482b3b2839283649271829742928142814231862182302130 box27704_14_gram99_run0_eq (box27704_14_gram99_run32_eq)

def box27704_14_gram99 : Tree 12 := .close 55 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082a472b132a2814031432197a0974042a782b3b2837092a082a281a4909740b398b986a1b586b37092a082ba818621a2909740a0827082b13261328741618482b3b2839283649271829742928142814231862182302130
private theorem box27704_14_gram99_checked : box27704_14_gram99.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram99_run (by decide +kernel)

def box27704_14_gram95 : Tree 12 := .split 10 0x8490408187418490918461939180908343808130 2 3 (76520715428693) box27704_14_gram96 box27704_14_gram99
private theorem box27704_14_gram95_checked : box27704_14_gram95.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram95_run box27704_14_gram95_left_eq box27704_14_gram95_right_eq box27704_14_gram96_checked box27704_14_gram99_checked

private def box27704_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram94_right.bind (run row27704Orientation.signs 26 0x42a7a274a472a481a28142818490a1b58193ba819140b19881934091914091309083b9824081423184904380a280918082308130))).map Grid.toRows)
private def box27704_14_gram100_run0 : Option (Grid 12) := box27704_14_gram100_run0Rows.map Grid.ofRows
private theorem box27704_14_gram100_run0_eq : (box27704_14_gram94_right.bind (run row27704Orientation.signs 26 0x42a7a274a472a481a28142818490a1b58193ba819140b19881934091914091309083b9824081423184904380a280918082308130)) = box27704_14_gram100_run0 := by decide +kernel

private theorem box27704_14_gram100_run : box27704_14_gram94_right.bind (run row27704Orientation.signs 26 0x42a7a274a472a481a28142818490a1b58193ba819140b19881934091914091309083b9824081423184904380a280918082308130) = box27704_14_gram100_run0 :=
  box27704_14_gram100_run0_eq

def box27704_14_gram100 : Tree 12 := .close 26 0x42a7a274a472a481a28142818490a1b58193ba819140b19881934091914091309083b9824081423184904380a280918082308130
private theorem box27704_14_gram100_checked : box27704_14_gram100.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram100_run (by decide +kernel)

def box27704_14_gram94 : Tree 12 := .split 3 0xb28182302130 0 8 (143099958150569) box27704_14_gram95 box27704_14_gram100
private theorem box27704_14_gram94_checked : box27704_14_gram94.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram94_run box27704_14_gram94_left_eq box27704_14_gram94_right_eq box27704_14_gram95_checked box27704_14_gram100_checked

def box27704_14_gram80 : Tree 12 := .split 2 0xa0839083 2 3 (60606597705365) box27704_14_gram81 box27704_14_gram94
private theorem box27704_14_gram80_checked : box27704_14_gram80.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram80_run box27704_14_gram80_left_eq box27704_14_gram80_right_eq box27704_14_gram81_checked box27704_14_gram94_checked

private def box27704_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram79_right.bind (run row27704Orientation.signs 2 0x91409083))).map Grid.toRows)
private def box27704_14_gram101_run0 : Option (Grid 12) := box27704_14_gram101_run0Rows.map Grid.ofRows
private theorem box27704_14_gram101_run0_eq : (box27704_14_gram79_right.bind (run row27704Orientation.signs 2 0x91409083)) = box27704_14_gram101_run0 := by decide +kernel

private theorem box27704_14_gram101_run : box27704_14_gram79_right.bind (run row27704Orientation.signs 2 0x91409083) = box27704_14_gram101_run0 :=
  box27704_14_gram101_run0_eq

private def box27704_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram101_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box27704_14_gram101_left : Option (Grid 12) := box27704_14_gram101_leftRows.map Grid.ofRows
private theorem box27704_14_gram101_left_eq : splitChild? row27704Orientation.signs box27704_14_gram101_run0 0 0 2 3 (60606597705365) false = box27704_14_gram101_left := by decide +kernel

private def box27704_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram101_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box27704_14_gram101_right : Option (Grid 12) := box27704_14_gram101_rightRows.map Grid.ofRows
private theorem box27704_14_gram101_right_eq : splitChild? row27704Orientation.signs box27704_14_gram101_run0 0 0 2 3 (60606597705365) true = box27704_14_gram101_right := by decide +kernel

private theorem box27704_14_gram102_run : box27704_14_gram101_left.bind (run row27704Orientation.signs 0 0x0) = box27704_14_gram101_left :=
  run_from_zero row27704Orientation.signs 0 box27704_14_gram101_left

private def box27704_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram101_left 0 0 0 8 (187252933878527) false).map Grid.toRows)
private def box27704_14_gram102_left : Option (Grid 12) := box27704_14_gram102_leftRows.map Grid.ofRows
private theorem box27704_14_gram102_left_eq : splitChild? row27704Orientation.signs box27704_14_gram101_left 0 0 0 8 (187252933878527) false = box27704_14_gram102_left := by decide +kernel

private def box27704_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram101_left 0 0 0 8 (187252933878527) true).map Grid.toRows)
private def box27704_14_gram102_right : Option (Grid 12) := box27704_14_gram102_rightRows.map Grid.ofRows
private theorem box27704_14_gram102_right_eq : splitChild? row27704Orientation.signs box27704_14_gram101_left 0 0 0 8 (187252933878527) true = box27704_14_gram102_right := by decide +kernel

private def box27704_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram102_left.bind (run row27704Orientation.signs 4 0x1093918391808130))).map Grid.toRows)
private def box27704_14_gram103_run0 : Option (Grid 12) := box27704_14_gram103_run0Rows.map Grid.ofRows
private theorem box27704_14_gram103_run0_eq : (box27704_14_gram102_left.bind (run row27704Orientation.signs 4 0x1093918391808130)) = box27704_14_gram103_run0 := by decide +kernel

private theorem box27704_14_gram103_run : box27704_14_gram102_left.bind (run row27704Orientation.signs 4 0x1093918391808130) = box27704_14_gram103_run0 :=
  box27704_14_gram103_run0_eq

def box27704_14_gram103 : Tree 12 := .close 4 0x1093918391808130
private theorem box27704_14_gram103_checked : box27704_14_gram103.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram103_run (by decide +kernel)

private def box27704_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram102_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_14_gram104_run0 : Option (Grid 12) := box27704_14_gram104_run0Rows.map Grid.ofRows
private theorem box27704_14_gram104_run0_eq : (box27704_14_gram102_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_14_gram104_run0 := by decide +kernel

private theorem box27704_14_gram104_run : box27704_14_gram102_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_14_gram104_run0 :=
  box27704_14_gram104_run0_eq

def box27704_14_gram104 : Tree 12 := .close 3 0x983191808130
private theorem box27704_14_gram104_checked : box27704_14_gram104.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram104_run (by decide +kernel)

def box27704_14_gram102 : Tree 12 := .split 0 0x0 0 8 (187252933878527) box27704_14_gram103 box27704_14_gram104
private theorem box27704_14_gram102_checked : box27704_14_gram102.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram102_run box27704_14_gram102_left_eq box27704_14_gram102_right_eq box27704_14_gram103_checked box27704_14_gram104_checked

private def box27704_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram101_right.bind (run row27704Orientation.signs 8 0x832032b882b3b3828032b28182302130))).map Grid.toRows)
private def box27704_14_gram105_run0 : Option (Grid 12) := box27704_14_gram105_run0Rows.map Grid.ofRows
private theorem box27704_14_gram105_run0_eq : (box27704_14_gram101_right.bind (run row27704Orientation.signs 8 0x832032b882b3b3828032b28182302130)) = box27704_14_gram105_run0 := by decide +kernel

private theorem box27704_14_gram105_run : box27704_14_gram101_right.bind (run row27704Orientation.signs 8 0x832032b882b3b3828032b28182302130) = box27704_14_gram105_run0 :=
  box27704_14_gram105_run0_eq

def box27704_14_gram105 : Tree 12 := .close 8 0x832032b882b3b3828032b28182302130
private theorem box27704_14_gram105_checked : box27704_14_gram105.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram105_run (by decide +kernel)

def box27704_14_gram101 : Tree 12 := .split 2 0x91409083 2 3 (60606597705365) box27704_14_gram102 box27704_14_gram105
private theorem box27704_14_gram101_checked : box27704_14_gram101.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram101_run box27704_14_gram101_left_eq box27704_14_gram101_right_eq box27704_14_gram102_checked box27704_14_gram105_checked

def box27704_14_gram79 : Tree 12 := .split 1 0x82b3 0 8 (165176446014548) box27704_14_gram80 box27704_14_gram101
private theorem box27704_14_gram79_checked : box27704_14_gram79.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram79_run box27704_14_gram79_left_eq box27704_14_gram79_right_eq box27704_14_gram80_checked box27704_14_gram101_checked

private def box27704_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram78_right.bind (run row27704Orientation.signs 19 0xb982823032b892b6b283b982b3828230321082b3b283803282302130321082b3213032102130))).map Grid.toRows)
private def box27704_14_gram106_run0 : Option (Grid 12) := box27704_14_gram106_run0Rows.map Grid.ofRows
private theorem box27704_14_gram106_run0_eq : (box27704_14_gram78_right.bind (run row27704Orientation.signs 19 0xb982823032b892b6b283b982b3828230321082b3b283803282302130321082b3213032102130)) = box27704_14_gram106_run0 := by decide +kernel

private theorem box27704_14_gram106_run : box27704_14_gram78_right.bind (run row27704Orientation.signs 19 0xb982823032b892b6b283b982b3828230321082b3b283803282302130321082b3213032102130) = box27704_14_gram106_run0 :=
  box27704_14_gram106_run0_eq

def box27704_14_gram106 : Tree 12 := .close 19 0xb982823032b892b6b283b982b3828230321082b3b283803282302130321082b3213032102130
private theorem box27704_14_gram106_checked : box27704_14_gram106.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram106_run (by decide +kernel)

def box27704_14_gram78 : Tree 12 := .split 0 0x0 2 3 (92434833152021) box27704_14_gram79 box27704_14_gram106
theorem box27704_14_gram78_checked : box27704_14_gram78.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram78_run box27704_14_gram78_left_eq box27704_14_gram78_right_eq box27704_14_gram79_checked box27704_14_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
