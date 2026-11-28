module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

/-! # Gram checks for row 12134 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram43_left.bind (run row12134Orientation.signs 3 0x84b9b4a997a4))).map Grid.toRows)
private def box12134_5_gram44_run0 : Option (Grid 12) := box12134_5_gram44_run0Rows.map Grid.ofRows
private theorem box12134_5_gram44_run0_eq : (box12134_5_gram43_left.bind (run row12134Orientation.signs 3 0x84b9b4a997a4)) = box12134_5_gram44_run0 := by decide +kernel

private theorem box12134_5_gram44_run : box12134_5_gram43_left.bind (run row12134Orientation.signs 3 0x84b9b4a997a4) = box12134_5_gram44_run0 :=
  box12134_5_gram44_run0_eq

private def box12134_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram44_run0 0 0 3 9 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram44_left : Option (Grid 12) := box12134_5_gram44_leftRows.map Grid.ofRows
private theorem box12134_5_gram44_left_eq : splitChild? row12134Orientation.signs box12134_5_gram44_run0 0 0 3 9 (65738790323292) false = box12134_5_gram44_left := by decide +kernel

private def box12134_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram44_run0 0 0 3 9 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram44_right : Option (Grid 12) := box12134_5_gram44_rightRows.map Grid.ofRows
private theorem box12134_5_gram44_right_eq : splitChild? row12134Orientation.signs box12134_5_gram44_run0 0 0 3 9 (65738790323292) true = box12134_5_gram44_right := by decide +kernel

private def box12134_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram44_left.bind (run row12134Orientation.signs 2 0x43989083))).map Grid.toRows)
private def box12134_5_gram45_run0 : Option (Grid 12) := box12134_5_gram45_run0Rows.map Grid.ofRows
private theorem box12134_5_gram45_run0_eq : (box12134_5_gram44_left.bind (run row12134Orientation.signs 2 0x43989083)) = box12134_5_gram45_run0 := by decide +kernel

private theorem box12134_5_gram45_run : box12134_5_gram44_left.bind (run row12134Orientation.signs 2 0x43989083) = box12134_5_gram45_run0 :=
  box12134_5_gram45_run0_eq

private def box12134_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram45_run0 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12134_5_gram45_left : Option (Grid 12) := box12134_5_gram45_leftRows.map Grid.ofRows
private theorem box12134_5_gram45_left_eq : splitChild? row12134Orientation.signs box12134_5_gram45_run0 0 0 3 10 (-65738790323292) false = box12134_5_gram45_left := by decide +kernel

private def box12134_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram45_run0 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12134_5_gram45_right : Option (Grid 12) := box12134_5_gram45_rightRows.map Grid.ofRows
private theorem box12134_5_gram45_right_eq : splitChild? row12134Orientation.signs box12134_5_gram45_run0 0 0 3 10 (-65738790323292) true = box12134_5_gram45_right := by decide +kernel

private def box12134_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram45_left.bind (run row12134Orientation.signs 11 0x40314310b394403143109783403143b9b3a787a3a893))).map Grid.toRows)
private def box12134_5_gram46_run0 : Option (Grid 12) := box12134_5_gram46_run0Rows.map Grid.ofRows
private theorem box12134_5_gram46_run0_eq : (box12134_5_gram45_left.bind (run row12134Orientation.signs 11 0x40314310b394403143109783403143b9b3a787a3a893)) = box12134_5_gram46_run0 := by decide +kernel

private theorem box12134_5_gram46_run : box12134_5_gram45_left.bind (run row12134Orientation.signs 11 0x40314310b394403143109783403143b9b3a787a3a893) = box12134_5_gram46_run0 :=
  box12134_5_gram46_run0_eq

private def box12134_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram46_run0 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram46_left : Option (Grid 12) := box12134_5_gram46_leftRows.map Grid.ofRows
private theorem box12134_5_gram46_left_eq : splitChild? row12134Orientation.signs box12134_5_gram46_run0 0 0 9 10 (65738790323292) false = box12134_5_gram46_left := by decide +kernel

private def box12134_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram46_run0 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram46_right : Option (Grid 12) := box12134_5_gram46_rightRows.map Grid.ofRows
private theorem box12134_5_gram46_right_eq : splitChild? row12134Orientation.signs box12134_5_gram46_run0 0 0 9 10 (65738790323292) true = box12134_5_gram46_right := by decide +kernel

private def box12134_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram46_left.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a490434310))).map Grid.toRows)
private def box12134_5_gram47_run0 : Option (Grid 12) := box12134_5_gram47_run0Rows.map Grid.ofRows
private theorem box12134_5_gram47_run0_eq : (box12134_5_gram46_left.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a490434310)) = box12134_5_gram47_run0 := by decide +kernel

private theorem box12134_5_gram47_run : box12134_5_gram46_left.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a490434310) = box12134_5_gram47_run0 :=
  box12134_5_gram47_run0_eq

def box12134_5_gram47 : Tree 12 := .close 15 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a490434310
private theorem box12134_5_gram47_checked : box12134_5_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram47_run (by decide +kernel)

private def box12134_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram46_right.bind (run row12134Orientation.signs 18 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b894b39487a3a893b493849340314310))).map Grid.toRows)
private def box12134_5_gram48_run0 : Option (Grid 12) := box12134_5_gram48_run0Rows.map Grid.ofRows
private theorem box12134_5_gram48_run0_eq : (box12134_5_gram46_right.bind (run row12134Orientation.signs 18 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b894b39487a3a893b493849340314310)) = box12134_5_gram48_run0 := by decide +kernel

private theorem box12134_5_gram48_run : box12134_5_gram46_right.bind (run row12134Orientation.signs 18 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b894b39487a3a893b493849340314310) = box12134_5_gram48_run0 :=
  box12134_5_gram48_run0_eq

def box12134_5_gram48 : Tree 12 := .close 18 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b894b39487a3a893b493849340314310
private theorem box12134_5_gram48_checked : box12134_5_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram48_run (by decide +kernel)

def box12134_5_gram46 : Tree 12 := .split 11 0x40314310b394403143109783403143b9b3a787a3a893 9 10 (65738790323292) box12134_5_gram47 box12134_5_gram48
private theorem box12134_5_gram46_checked : box12134_5_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram45_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram46_run box12134_5_gram46_left_eq box12134_5_gram46_right_eq box12134_5_gram47_checked box12134_5_gram48_checked

private def box12134_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram45_right.bind (run row12134Orientation.signs 29 0xb394431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab39440314310403143b9b3a7))).map Grid.toRows)
private def box12134_5_gram49_run0 : Option (Grid 12) := box12134_5_gram49_run0Rows.map Grid.ofRows
private theorem box12134_5_gram49_run0_eq : (box12134_5_gram45_right.bind (run row12134Orientation.signs 29 0xb394431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab39440314310403143b9b3a7)) = box12134_5_gram49_run0 := by decide +kernel

private theorem box12134_5_gram49_run : box12134_5_gram45_right.bind (run row12134Orientation.signs 29 0xb394431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab39440314310403143b9b3a7) = box12134_5_gram49_run0 :=
  box12134_5_gram49_run0_eq

private def box12134_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram49_run0 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram49_left : Option (Grid 12) := box12134_5_gram49_leftRows.map Grid.ofRows
private theorem box12134_5_gram49_left_eq : splitChild? row12134Orientation.signs box12134_5_gram49_run0 0 0 9 10 (65738790323292) false = box12134_5_gram49_left := by decide +kernel

private def box12134_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram49_run0 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram49_right : Option (Grid 12) := box12134_5_gram49_rightRows.map Grid.ofRows
private theorem box12134_5_gram49_right_eq : splitChild? row12134Orientation.signs box12134_5_gram49_run0 0 0 9 10 (65738790323292) true = box12134_5_gram49_right := by decide +kernel

private def box12134_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram49_left.bind (run row12134Orientation.signs 32 0xb398b3a7a385b7a4b894a8947483b753874084b9b8a9b4a984a9b3a953a995b853a84398a9b4b894a8947084b7a395a3a893849384b9b4a9b3a953a995b853a853984398a9b4b894a894a8938493403184b9b4a995b84398a9b4b89484b9b4a9a9b4b8948493431084b9b4a9b8a34031))).map Grid.toRows)
private def box12134_5_gram50_run0 : Option (Grid 12) := box12134_5_gram50_run0Rows.map Grid.ofRows
private theorem box12134_5_gram50_run0_eq : (box12134_5_gram49_left.bind (run row12134Orientation.signs 32 0xb398b3a7a385b7a4b894a8947483b753874084b9b8a9b4a984a9b3a953a995b853a84398a9b4b894a8947084b7a395a3a893849384b9b4a9b3a953a995b853a853984398a9b4b894a894a8938493403184b9b4a995b84398a9b4b89484b9b4a9a9b4b8948493431084b9b4a9b8a34031)) = box12134_5_gram50_run0 := by decide +kernel

private def box12134_5_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram50_run0.bind (run row12134Orientation.signs 24 0xb398b3a7a385b7a4b894a8947483b753874084b9b8a9b4a984a9b3a953a995b853a84398a9b4b894a8947084b7a395a3))).map Grid.toRows)
private def box12134_5_gram50_run32 : Option (Grid 12) := box12134_5_gram50_run32Rows.map Grid.ofRows
private theorem box12134_5_gram50_run32_eq : (box12134_5_gram50_run0.bind (run row12134Orientation.signs 24 0xb398b3a7a385b7a4b894a8947483b753874084b9b8a9b4a984a9b3a953a995b853a84398a9b4b894a8947084b7a395a3)) = box12134_5_gram50_run32 := by decide +kernel

private theorem box12134_5_gram50_run : box12134_5_gram49_left.bind (run row12134Orientation.signs 56 0xb398b3a7a385b7a4b894a8947483b753874084b9b8a9b4a984a9b3a953a995b853a84398a9b4b894a8947084b7a395a3a893849384b9b4a9b3a953a995b853a853984398a9b4b894a894a8938493403184b9b4a995b84398a9b4b89484b9b4a9a9b4b8948493431084b9b4a9b8a34031) = box12134_5_gram50_run32 :=
  run_from_eq row12134Orientation.signs 32 24 0xb398b3a7a385b7a4b894a8947483b753874084b9b8a9b4a984a9b3a953a995b853a84398a9b4b894a8947084b7a395a3a893849384b9b4a9b3a953a995b853a853984398a9b4b894a894a8938493403184b9b4a995b84398a9b4b89484b9b4a9a9b4b8948493431084b9b4a9b8a34031 box12134_5_gram50_run0_eq (box12134_5_gram50_run32_eq)

def box12134_5_gram50 : Tree 12 := .close 56 0xb398b3a7a385b7a4b894a8947483b753874084b9b8a9b4a984a9b3a953a995b853a84398a9b4b894a8947084b7a395a3a893849384b9b4a9b3a953a995b853a853984398a9b4b894a894a8938493403184b9b4a995b84398a9b4b89484b9b4a9a9b4b8948493431084b9b4a9b8a34031
private theorem box12134_5_gram50_checked : box12134_5_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram50_run (by decide +kernel)

private def box12134_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram49_right.bind (run row12134Orientation.signs 8 0x43104031431040314310403143104031))).map Grid.toRows)
private def box12134_5_gram51_run0 : Option (Grid 12) := box12134_5_gram51_run0Rows.map Grid.ofRows
private theorem box12134_5_gram51_run0_eq : (box12134_5_gram49_right.bind (run row12134Orientation.signs 8 0x43104031431040314310403143104031)) = box12134_5_gram51_run0 := by decide +kernel

private theorem box12134_5_gram51_run : box12134_5_gram49_right.bind (run row12134Orientation.signs 8 0x43104031431040314310403143104031) = box12134_5_gram51_run0 :=
  box12134_5_gram51_run0_eq

private def box12134_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram51_run0 0 0 3 9 (42361172280489) false).map Grid.toRows)
private def box12134_5_gram51_left : Option (Grid 12) := box12134_5_gram51_leftRows.map Grid.ofRows
private theorem box12134_5_gram51_left_eq : splitChild? row12134Orientation.signs box12134_5_gram51_run0 0 0 3 9 (42361172280489) false = box12134_5_gram51_left := by decide +kernel

private def box12134_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram51_run0 0 0 3 9 (42361172280489) true).map Grid.toRows)
private def box12134_5_gram51_right : Option (Grid 12) := box12134_5_gram51_rightRows.map Grid.ofRows
private theorem box12134_5_gram51_right_eq : splitChild? row12134Orientation.signs box12134_5_gram51_run0 0 0 3 9 (42361172280489) true = box12134_5_gram51_right := by decide +kernel

private def box12134_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram51_left.bind (run row12134Orientation.signs 32 0x745242714270217072a5758371838743814370438740421053ba84b953984398b894b49384937043403184b995b84398b894b49384b943b9b3a9b89487a3a893b49384938193))).map Grid.toRows)
private def box12134_5_gram52_run0 : Option (Grid 12) := box12134_5_gram52_run0Rows.map Grid.ofRows
private theorem box12134_5_gram52_run0_eq : (box12134_5_gram51_left.bind (run row12134Orientation.signs 32 0x745242714270217072a5758371838743814370438740421053ba84b953984398b894b49384937043403184b995b84398b894b49384b943b9b3a9b89487a3a893b49384938193)) = box12134_5_gram52_run0 := by decide +kernel

private def box12134_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram52_run0.bind (run row12134Orientation.signs 3 0x745242714270))).map Grid.toRows)
private def box12134_5_gram52_run32 : Option (Grid 12) := box12134_5_gram52_run32Rows.map Grid.ofRows
private theorem box12134_5_gram52_run32_eq : (box12134_5_gram52_run0.bind (run row12134Orientation.signs 3 0x745242714270)) = box12134_5_gram52_run32 := by decide +kernel

private theorem box12134_5_gram52_run : box12134_5_gram51_left.bind (run row12134Orientation.signs 35 0x745242714270217072a5758371838743814370438740421053ba84b953984398b894b49384937043403184b995b84398b894b49384b943b9b3a9b89487a3a893b49384938193) = box12134_5_gram52_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0x745242714270217072a5758371838743814370438740421053ba84b953984398b894b49384937043403184b995b84398b894b49384b943b9b3a9b89487a3a893b49384938193 box12134_5_gram52_run0_eq (box12134_5_gram52_run32_eq)

def box12134_5_gram52 : Tree 12 := .close 35 0x745242714270217072a5758371838743814370438740421053ba84b953984398b894b49384937043403184b995b84398b894b49384b943b9b3a9b89487a3a893b49384938193
private theorem box12134_5_gram52_checked : box12134_5_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram52_run (by decide +kernel)

private theorem box12134_5_gram53_run : box12134_5_gram51_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram51_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram51_right

private def box12134_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram51_right 0 0 3 10 (-42361172280489) false).map Grid.toRows)
private def box12134_5_gram53_left : Option (Grid 12) := box12134_5_gram53_leftRows.map Grid.ofRows
private theorem box12134_5_gram53_left_eq : splitChild? row12134Orientation.signs box12134_5_gram51_right 0 0 3 10 (-42361172280489) false = box12134_5_gram53_left := by decide +kernel

private def box12134_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram51_right 0 0 3 10 (-42361172280489) true).map Grid.toRows)
private def box12134_5_gram53_right : Option (Grid 12) := box12134_5_gram53_rightRows.map Grid.ofRows
private theorem box12134_5_gram53_right_eq : splitChild? row12134Orientation.signs box12134_5_gram51_right 0 0 3 10 (-42361172280489) true = box12134_5_gram53_right := by decide +kernel

private def box12134_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram53_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3))).map Grid.toRows)
private def box12134_5_gram54_run0 : Option (Grid 12) := box12134_5_gram54_run0Rows.map Grid.ofRows
private theorem box12134_5_gram54_run0_eq : (box12134_5_gram53_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3)) = box12134_5_gram54_run0 := by decide +kernel

private theorem box12134_5_gram54_run : box12134_5_gram53_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3) = box12134_5_gram54_run0 :=
  box12134_5_gram54_run0_eq

def box12134_5_gram54 : Tree 12 := .close 3 0xa3b9b3a7b7a3
private theorem box12134_5_gram54_checked : box12134_5_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram53_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram54_run (by decide +kernel)

private def box12134_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram53_right.bind (run row12134Orientation.signs 10 0x304143bab3a7a394b7a34310b394403143bab3a7))).map Grid.toRows)
private def box12134_5_gram55_run0 : Option (Grid 12) := box12134_5_gram55_run0Rows.map Grid.ofRows
private theorem box12134_5_gram55_run0_eq : (box12134_5_gram53_right.bind (run row12134Orientation.signs 10 0x304143bab3a7a394b7a34310b394403143bab3a7)) = box12134_5_gram55_run0 := by decide +kernel

private theorem box12134_5_gram55_run : box12134_5_gram53_right.bind (run row12134Orientation.signs 10 0x304143bab3a7a394b7a34310b394403143bab3a7) = box12134_5_gram55_run0 :=
  box12134_5_gram55_run0_eq

def box12134_5_gram55 : Tree 12 := .close 10 0x304143bab3a7a394b7a34310b394403143bab3a7
private theorem box12134_5_gram55_checked : box12134_5_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram55_run (by decide +kernel)

def box12134_5_gram53 : Tree 12 := .split 0 0x0 3 10 (-42361172280489) box12134_5_gram54 box12134_5_gram55
private theorem box12134_5_gram53_checked : box12134_5_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram51_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram53_run box12134_5_gram53_left_eq box12134_5_gram53_right_eq box12134_5_gram54_checked box12134_5_gram55_checked

def box12134_5_gram51 : Tree 12 := .split 8 0x43104031431040314310403143104031 3 9 (42361172280489) box12134_5_gram52 box12134_5_gram53
private theorem box12134_5_gram51_checked : box12134_5_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram51_run box12134_5_gram51_left_eq box12134_5_gram51_right_eq box12134_5_gram52_checked box12134_5_gram53_checked

def box12134_5_gram49 : Tree 12 := .split 29 0xb394431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab39440314310403143b9b3a7 9 10 (65738790323292) box12134_5_gram50 box12134_5_gram51
private theorem box12134_5_gram49_checked : box12134_5_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram49_run box12134_5_gram49_left_eq box12134_5_gram49_right_eq box12134_5_gram50_checked box12134_5_gram51_checked

def box12134_5_gram45 : Tree 12 := .split 2 0x43989083 3 10 (-65738790323292) box12134_5_gram46 box12134_5_gram49
private theorem box12134_5_gram45_checked : box12134_5_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram44_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram45_run box12134_5_gram45_left_eq box12134_5_gram45_right_eq box12134_5_gram46_checked box12134_5_gram49_checked

private theorem box12134_5_gram56_run : box12134_5_gram44_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram44_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram44_right

private def box12134_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram44_right 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12134_5_gram56_left : Option (Grid 12) := box12134_5_gram56_leftRows.map Grid.ofRows
private theorem box12134_5_gram56_left_eq : splitChild? row12134Orientation.signs box12134_5_gram44_right 0 0 3 10 (-65738790323292) false = box12134_5_gram56_left := by decide +kernel

private def box12134_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram44_right 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12134_5_gram56_right : Option (Grid 12) := box12134_5_gram56_rightRows.map Grid.ofRows
private theorem box12134_5_gram56_right_eq : splitChild? row12134Orientation.signs box12134_5_gram44_right 0 0 3 10 (-65738790323292) true = box12134_5_gram56_right := by decide +kernel

private def box12134_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram56_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_5_gram57_run0 : Option (Grid 12) := box12134_5_gram57_run0Rows.map Grid.ofRows
private theorem box12134_5_gram57_run0_eq : (box12134_5_gram56_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_5_gram57_run0 := by decide +kernel

private theorem box12134_5_gram57_run : box12134_5_gram56_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_5_gram57_run0 :=
  box12134_5_gram57_run0_eq

private def box12134_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram57_run0 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram57_left : Option (Grid 12) := box12134_5_gram57_leftRows.map Grid.ofRows
private theorem box12134_5_gram57_left_eq : splitChild? row12134Orientation.signs box12134_5_gram57_run0 0 0 9 10 (65738790323292) false = box12134_5_gram57_left := by decide +kernel

private def box12134_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram57_run0 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram57_right : Option (Grid 12) := box12134_5_gram57_rightRows.map Grid.ofRows
private theorem box12134_5_gram57_right_eq : splitChild? row12134Orientation.signs box12134_5_gram57_run0 0 0 9 10 (65738790323292) true = box12134_5_gram57_right := by decide +kernel

private def box12134_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram57_left.bind (run row12134Orientation.signs 25 0x304143baa3b9b3a793a7a397a9b4b79497838740403143ba84b9b8a9b4a9b3a943a9a9b4b394a893b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_5_gram58_run0 : Option (Grid 12) := box12134_5_gram58_run0Rows.map Grid.ofRows
private theorem box12134_5_gram58_run0_eq : (box12134_5_gram57_left.bind (run row12134Orientation.signs 25 0x304143baa3b9b3a793a7a397a9b4b79497838740403143ba84b9b8a9b4a9b3a943a9a9b4b394a893b4a943a9a9b4b4a997a4)) = box12134_5_gram58_run0 := by decide +kernel

private theorem box12134_5_gram58_run : box12134_5_gram57_left.bind (run row12134Orientation.signs 25 0x304143baa3b9b3a793a7a397a9b4b79497838740403143ba84b9b8a9b4a9b3a943a9a9b4b394a893b4a943a9a9b4b4a997a4) = box12134_5_gram58_run0 :=
  box12134_5_gram58_run0_eq

def box12134_5_gram58 : Tree 12 := .close 25 0x304143baa3b9b3a793a7a397a9b4b79497838740403143ba84b9b8a9b4a9b3a943a9a9b4b394a893b4a943a9a9b4b4a997a4
private theorem box12134_5_gram58_checked : box12134_5_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram58_run (by decide +kernel)

private theorem box12134_5_gram59_run : box12134_5_gram57_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram57_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram57_right

private def box12134_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram57_right 0 0 3 9 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram59_left : Option (Grid 12) := box12134_5_gram59_leftRows.map Grid.ofRows
private theorem box12134_5_gram59_left_eq : splitChild? row12134Orientation.signs box12134_5_gram57_right 0 0 3 9 (89116408366095) false = box12134_5_gram59_left := by decide +kernel

private def box12134_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram57_right 0 0 3 9 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram59_right : Option (Grid 12) := box12134_5_gram59_rightRows.map Grid.ofRows
private theorem box12134_5_gram59_right_eq : splitChild? row12134Orientation.signs box12134_5_gram57_right 0 0 3 9 (89116408366095) true = box12134_5_gram59_right := by decide +kernel

private theorem box12134_5_gram60_run : box12134_5_gram59_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram59_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram59_left

private def box12134_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram59_left 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram60_left : Option (Grid 12) := box12134_5_gram60_leftRows.map Grid.ofRows
private theorem box12134_5_gram60_left_eq : splitChild? row12134Orientation.signs box12134_5_gram59_left 0 0 3 10 (-89116408366095) false = box12134_5_gram60_left := by decide +kernel

private def box12134_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram59_left 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram60_right : Option (Grid 12) := box12134_5_gram60_rightRows.map Grid.ofRows
private theorem box12134_5_gram60_right_eq : splitChild? row12134Orientation.signs box12134_5_gram59_left 0 0 3 10 (-89116408366095) true = box12134_5_gram60_right := by decide +kernel

private def box12134_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram60_left.bind (run row12134Orientation.signs 10 0xb3a9b3a793a7a397b794a97497a3978387a3a893))).map Grid.toRows)
private def box12134_5_gram61_run0 : Option (Grid 12) := box12134_5_gram61_run0Rows.map Grid.ofRows
private theorem box12134_5_gram61_run0_eq : (box12134_5_gram60_left.bind (run row12134Orientation.signs 10 0xb3a9b3a793a7a397b794a97497a3978387a3a893)) = box12134_5_gram61_run0 := by decide +kernel

private theorem box12134_5_gram61_run : box12134_5_gram60_left.bind (run row12134Orientation.signs 10 0xb3a9b3a793a7a397b794a97497a3978387a3a893) = box12134_5_gram61_run0 :=
  box12134_5_gram61_run0_eq

def box12134_5_gram61 : Tree 12 := .close 10 0xb3a9b3a793a7a397b794a97497a3978387a3a893
private theorem box12134_5_gram61_checked : box12134_5_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram61_run (by decide +kernel)

private def box12134_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram60_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893))).map Grid.toRows)
private def box12134_5_gram62_run0 : Option (Grid 12) := box12134_5_gram62_run0Rows.map Grid.ofRows
private theorem box12134_5_gram62_run0_eq : (box12134_5_gram60_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893)) = box12134_5_gram62_run0 := by decide +kernel

private theorem box12134_5_gram62_run : box12134_5_gram60_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893) = box12134_5_gram62_run0 :=
  box12134_5_gram62_run0_eq

def box12134_5_gram62 : Tree 12 := .close 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893
private theorem box12134_5_gram62_checked : box12134_5_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram62_run (by decide +kernel)

def box12134_5_gram60 : Tree 12 := .split 0 0x0 3 10 (-89116408366095) box12134_5_gram61 box12134_5_gram62
private theorem box12134_5_gram60_checked : box12134_5_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram60_run box12134_5_gram60_left_eq box12134_5_gram60_right_eq box12134_5_gram61_checked box12134_5_gram62_checked

private theorem box12134_5_gram63_run : box12134_5_gram59_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram59_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram59_right

private def box12134_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram59_right 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram63_left : Option (Grid 12) := box12134_5_gram63_leftRows.map Grid.ofRows
private theorem box12134_5_gram63_left_eq : splitChild? row12134Orientation.signs box12134_5_gram59_right 0 0 3 10 (-89116408366095) false = box12134_5_gram63_left := by decide +kernel

private def box12134_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram59_right 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram63_right : Option (Grid 12) := box12134_5_gram63_rightRows.map Grid.ofRows
private theorem box12134_5_gram63_right_eq : splitChild? row12134Orientation.signs box12134_5_gram59_right 0 0 3 10 (-89116408366095) true = box12134_5_gram63_right := by decide +kernel

private def box12134_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram63_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_5_gram64_run0 : Option (Grid 12) := box12134_5_gram64_run0Rows.map Grid.ofRows
private theorem box12134_5_gram64_run0_eq : (box12134_5_gram63_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_5_gram64_run0 := by decide +kernel

private theorem box12134_5_gram64_run : box12134_5_gram63_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_5_gram64_run0 :=
  box12134_5_gram64_run0_eq

def box12134_5_gram64 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_5_gram64_checked : box12134_5_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram64_run (by decide +kernel)

private def box12134_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram63_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_5_gram65_run0 : Option (Grid 12) := box12134_5_gram65_run0Rows.map Grid.ofRows
private theorem box12134_5_gram65_run0_eq : (box12134_5_gram63_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_5_gram65_run0 := by decide +kernel

private theorem box12134_5_gram65_run : box12134_5_gram63_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_5_gram65_run0 :=
  box12134_5_gram65_run0_eq

def box12134_5_gram65 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_5_gram65_checked : box12134_5_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram65_run (by decide +kernel)

def box12134_5_gram63 : Tree 12 := .split 0 0x0 3 10 (-89116408366095) box12134_5_gram64 box12134_5_gram65
private theorem box12134_5_gram63_checked : box12134_5_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram63_run box12134_5_gram63_left_eq box12134_5_gram63_right_eq box12134_5_gram64_checked box12134_5_gram65_checked

def box12134_5_gram59 : Tree 12 := .split 0 0x0 3 9 (89116408366095) box12134_5_gram60 box12134_5_gram63
private theorem box12134_5_gram59_checked : box12134_5_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram57_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram59_run box12134_5_gram59_left_eq box12134_5_gram59_right_eq box12134_5_gram60_checked box12134_5_gram63_checked

def box12134_5_gram57 : Tree 12 := .split 1 0xb3a7 9 10 (65738790323292) box12134_5_gram58 box12134_5_gram59
private theorem box12134_5_gram57_checked : box12134_5_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram57_run box12134_5_gram57_left_eq box12134_5_gram57_right_eq box12134_5_gram58_checked box12134_5_gram59_checked

private def box12134_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram56_right.bind (run row12134Orientation.signs 2 0xb3a787a3))).map Grid.toRows)
private def box12134_5_gram66_run0 : Option (Grid 12) := box12134_5_gram66_run0Rows.map Grid.ofRows
private theorem box12134_5_gram66_run0_eq : (box12134_5_gram56_right.bind (run row12134Orientation.signs 2 0xb3a787a3)) = box12134_5_gram66_run0 := by decide +kernel

private theorem box12134_5_gram66_run : box12134_5_gram56_right.bind (run row12134Orientation.signs 2 0xb3a787a3) = box12134_5_gram66_run0 :=
  box12134_5_gram66_run0_eq

private def box12134_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram66_run0 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram66_left : Option (Grid 12) := box12134_5_gram66_leftRows.map Grid.ofRows
private theorem box12134_5_gram66_left_eq : splitChild? row12134Orientation.signs box12134_5_gram66_run0 0 0 9 10 (65738790323292) false = box12134_5_gram66_left := by decide +kernel

private def box12134_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram66_run0 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram66_right : Option (Grid 12) := box12134_5_gram66_rightRows.map Grid.ofRows
private theorem box12134_5_gram66_right_eq : splitChild? row12134Orientation.signs box12134_5_gram66_run0 0 0 9 10 (65738790323292) true = box12134_5_gram66_right := by decide +kernel

private def box12134_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram66_left.bind (run row12134Orientation.signs 32 0x43b9b3a793a7a39793a4a394978397438740431043bab3a7a9b4b794b394a39497837043403187404310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_5_gram67_run0 : Option (Grid 12) := box12134_5_gram67_run0Rows.map Grid.ofRows
private theorem box12134_5_gram67_run0_eq : (box12134_5_gram66_left.bind (run row12134Orientation.signs 32 0x43b9b3a793a7a39793a4a394978397438740431043bab3a7a9b4b794b394a39497837043403187404310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4)) = box12134_5_gram67_run0 := by decide +kernel

private def box12134_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram67_run0.bind (run row12134Orientation.signs 8 0x43b9b3a793a7a39793a4a39497839743))).map Grid.toRows)
private def box12134_5_gram67_run32 : Option (Grid 12) := box12134_5_gram67_run32Rows.map Grid.ofRows
private theorem box12134_5_gram67_run32_eq : (box12134_5_gram67_run0.bind (run row12134Orientation.signs 8 0x43b9b3a793a7a39793a4a39497839743)) = box12134_5_gram67_run32 := by decide +kernel

private theorem box12134_5_gram67_run : box12134_5_gram66_left.bind (run row12134Orientation.signs 40 0x43b9b3a793a7a39793a4a394978397438740431043bab3a7a9b4b794b394a39497837043403187404310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4) = box12134_5_gram67_run32 :=
  run_from_eq row12134Orientation.signs 32 8 0x43b9b3a793a7a39793a4a394978397438740431043bab3a7a9b4b794b394a39497837043403187404310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4 box12134_5_gram67_run0_eq (box12134_5_gram67_run32_eq)

def box12134_5_gram67 : Tree 12 := .close 40 0x43b9b3a793a7a39793a4a394978397438740431043bab3a7a9b4b794b394a39497837043403187404310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4
private theorem box12134_5_gram67_checked : box12134_5_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram67_run (by decide +kernel)

private def box12134_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram66_right.bind (run row12134Orientation.signs 16 0x4031431040314310403143bab3a9b394431040314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_5_gram68_run0 : Option (Grid 12) := box12134_5_gram68_run0Rows.map Grid.ofRows
private theorem box12134_5_gram68_run0_eq : (box12134_5_gram66_right.bind (run row12134Orientation.signs 16 0x4031431040314310403143bab3a9b394431040314310403143104031b4a943a9)) = box12134_5_gram68_run0 := by decide +kernel

private theorem box12134_5_gram68_run : box12134_5_gram66_right.bind (run row12134Orientation.signs 16 0x4031431040314310403143bab3a9b394431040314310403143104031b4a943a9) = box12134_5_gram68_run0 :=
  box12134_5_gram68_run0_eq

private def box12134_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram68_run0 0 0 3 9 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram68_left : Option (Grid 12) := box12134_5_gram68_leftRows.map Grid.ofRows
private theorem box12134_5_gram68_left_eq : splitChild? row12134Orientation.signs box12134_5_gram68_run0 0 0 3 9 (89116408366095) false = box12134_5_gram68_left := by decide +kernel

private def box12134_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram68_run0 0 0 3 9 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram68_right : Option (Grid 12) := box12134_5_gram68_rightRows.map Grid.ofRows
private theorem box12134_5_gram68_right_eq : splitChild? row12134Orientation.signs box12134_5_gram68_run0 0 0 3 9 (89116408366095) true = box12134_5_gram68_right := by decide +kernel

private def box12134_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram68_left.bind (run row12134Orientation.signs 1 0x8493))).map Grid.toRows)
private def box12134_5_gram69_run0 : Option (Grid 12) := box12134_5_gram69_run0Rows.map Grid.ofRows
private theorem box12134_5_gram69_run0_eq : (box12134_5_gram68_left.bind (run row12134Orientation.signs 1 0x8493)) = box12134_5_gram69_run0 := by decide +kernel

private theorem box12134_5_gram69_run : box12134_5_gram68_left.bind (run row12134Orientation.signs 1 0x8493) = box12134_5_gram69_run0 :=
  box12134_5_gram69_run0_eq

private def box12134_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram69_run0 0 0 3 10 (-42361172280489) false).map Grid.toRows)
private def box12134_5_gram69_left : Option (Grid 12) := box12134_5_gram69_leftRows.map Grid.ofRows
private theorem box12134_5_gram69_left_eq : splitChild? row12134Orientation.signs box12134_5_gram69_run0 0 0 3 10 (-42361172280489) false = box12134_5_gram69_left := by decide +kernel

private def box12134_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram69_run0 0 0 3 10 (-42361172280489) true).map Grid.toRows)
private def box12134_5_gram69_right : Option (Grid 12) := box12134_5_gram69_rightRows.map Grid.ofRows
private theorem box12134_5_gram69_right_eq : splitChild? row12134Orientation.signs box12134_5_gram69_run0 0 0 3 10 (-42361172280489) true = box12134_5_gram69_right := by decide +kernel

private def box12134_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram69_left.bind (run row12134Orientation.signs 7 0x304143baa3b9b3a7b79497838740))).map Grid.toRows)
private def box12134_5_gram70_run0 : Option (Grid 12) := box12134_5_gram70_run0Rows.map Grid.ofRows
private theorem box12134_5_gram70_run0_eq : (box12134_5_gram69_left.bind (run row12134Orientation.signs 7 0x304143baa3b9b3a7b79497838740)) = box12134_5_gram70_run0 := by decide +kernel

private theorem box12134_5_gram70_run : box12134_5_gram69_left.bind (run row12134Orientation.signs 7 0x304143baa3b9b3a7b79497838740) = box12134_5_gram70_run0 :=
  box12134_5_gram70_run0_eq

def box12134_5_gram70 : Tree 12 := .close 7 0x304143baa3b9b3a7b79497838740
private theorem box12134_5_gram70_checked : box12134_5_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram69_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram70_run (by decide +kernel)

private def box12134_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram69_right.bind (run row12134Orientation.signs 8 0xb3a7b3a4a394b7a34310403143bab3a7))).map Grid.toRows)
private def box12134_5_gram71_run0 : Option (Grid 12) := box12134_5_gram71_run0Rows.map Grid.ofRows
private theorem box12134_5_gram71_run0_eq : (box12134_5_gram69_right.bind (run row12134Orientation.signs 8 0xb3a7b3a4a394b7a34310403143bab3a7)) = box12134_5_gram71_run0 := by decide +kernel

private theorem box12134_5_gram71_run : box12134_5_gram69_right.bind (run row12134Orientation.signs 8 0xb3a7b3a4a394b7a34310403143bab3a7) = box12134_5_gram71_run0 :=
  box12134_5_gram71_run0_eq

def box12134_5_gram71 : Tree 12 := .close 8 0xb3a7b3a4a394b7a34310403143bab3a7
private theorem box12134_5_gram71_checked : box12134_5_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram69_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram71_run (by decide +kernel)

def box12134_5_gram69 : Tree 12 := .split 1 0x8493 3 10 (-42361172280489) box12134_5_gram70 box12134_5_gram71
private theorem box12134_5_gram69_checked : box12134_5_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram69_run box12134_5_gram69_left_eq box12134_5_gram69_right_eq box12134_5_gram70_checked box12134_5_gram71_checked

private def box12134_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram68_right.bind (run row12134Orientation.signs 24 0x43b9b3a7b794a394b4a39783a9438740431043bab3a7b794978340318740431043bab3a7b794a3948493978340314310))).map Grid.toRows)
private def box12134_5_gram72_run0 : Option (Grid 12) := box12134_5_gram72_run0Rows.map Grid.ofRows
private theorem box12134_5_gram72_run0_eq : (box12134_5_gram68_right.bind (run row12134Orientation.signs 24 0x43b9b3a7b794a394b4a39783a9438740431043bab3a7b794978340318740431043bab3a7b794a3948493978340314310)) = box12134_5_gram72_run0 := by decide +kernel

private theorem box12134_5_gram72_run : box12134_5_gram68_right.bind (run row12134Orientation.signs 24 0x43b9b3a7b794a394b4a39783a9438740431043bab3a7b794978340318740431043bab3a7b794a3948493978340314310) = box12134_5_gram72_run0 :=
  box12134_5_gram72_run0_eq

def box12134_5_gram72 : Tree 12 := .close 24 0x43b9b3a7b794a394b4a39783a9438740431043bab3a7b794978340318740431043bab3a7b794a3948493978340314310
private theorem box12134_5_gram72_checked : box12134_5_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram72_run (by decide +kernel)

def box12134_5_gram68 : Tree 12 := .split 16 0x4031431040314310403143bab3a9b394431040314310403143104031b4a943a9 3 9 (89116408366095) box12134_5_gram69 box12134_5_gram72
private theorem box12134_5_gram68_checked : box12134_5_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram66_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram68_run box12134_5_gram68_left_eq box12134_5_gram68_right_eq box12134_5_gram69_checked box12134_5_gram72_checked

def box12134_5_gram66 : Tree 12 := .split 2 0xb3a787a3 9 10 (65738790323292) box12134_5_gram67 box12134_5_gram68
private theorem box12134_5_gram66_checked : box12134_5_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram56_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram66_run box12134_5_gram66_left_eq box12134_5_gram66_right_eq box12134_5_gram67_checked box12134_5_gram68_checked

def box12134_5_gram56 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box12134_5_gram57 box12134_5_gram66
private theorem box12134_5_gram56_checked : box12134_5_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram44_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram56_run box12134_5_gram56_left_eq box12134_5_gram56_right_eq box12134_5_gram57_checked box12134_5_gram66_checked

def box12134_5_gram44 : Tree 12 := .split 3 0x84b9b4a997a4 3 9 (65738790323292) box12134_5_gram45 box12134_5_gram56
theorem box12134_5_gram44_checked : box12134_5_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram44_run box12134_5_gram44_left_eq box12134_5_gram44_right_eq box12134_5_gram45_checked box12134_5_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
