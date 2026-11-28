module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

/-! # Gram checks for row 12134 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram43_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_6_gram44_run0 : Option (Grid 12) := box12134_6_gram44_run0Rows.map Grid.ofRows
private theorem box12134_6_gram44_run0_eq : (box12134_6_gram43_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_6_gram44_run0 := by decide +kernel

private theorem box12134_6_gram44_run : box12134_6_gram43_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_6_gram44_run0 :=
  box12134_6_gram44_run0_eq

private def box12134_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram44_run0 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box12134_6_gram44_left : Option (Grid 12) := box12134_6_gram44_leftRows.map Grid.ofRows
private theorem box12134_6_gram44_left_eq : splitChild? row12134Orientation.signs box12134_6_gram44_run0 0 0 3 10 (-66641564686245) false = box12134_6_gram44_left := by decide +kernel

private def box12134_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram44_run0 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box12134_6_gram44_right : Option (Grid 12) := box12134_6_gram44_rightRows.map Grid.ofRows
private theorem box12134_6_gram44_right_eq : splitChild? row12134Orientation.signs box12134_6_gram44_run0 0 0 3 10 (-66641564686245) true = box12134_6_gram44_right := by decide +kernel

private def box12134_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram44_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_6_gram45_run0 : Option (Grid 12) := box12134_6_gram45_run0Rows.map Grid.ofRows
private theorem box12134_6_gram45_run0_eq : (box12134_6_gram44_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_6_gram45_run0 := by decide +kernel

private theorem box12134_6_gram45_run : box12134_6_gram44_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_6_gram45_run0 :=
  box12134_6_gram45_run0_eq

private def box12134_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram45_run0 0 0 3 9 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram45_left : Option (Grid 12) := box12134_6_gram45_leftRows.map Grid.ofRows
private theorem box12134_6_gram45_left_eq : splitChild? row12134Orientation.signs box12134_6_gram45_run0 0 0 3 9 (66641564686244) false = box12134_6_gram45_left := by decide +kernel

private def box12134_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram45_run0 0 0 3 9 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram45_right : Option (Grid 12) := box12134_6_gram45_rightRows.map Grid.ofRows
private theorem box12134_6_gram45_right_eq : splitChild? row12134Orientation.signs box12134_6_gram45_run0 0 0 3 9 (66641564686244) true = box12134_6_gram45_right := by decide +kernel

private def box12134_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram45_left.bind (run row12134Orientation.signs 10 0x40314310b394403143109783403143b943a99083))).map Grid.toRows)
private def box12134_6_gram46_run0 : Option (Grid 12) := box12134_6_gram46_run0Rows.map Grid.ofRows
private theorem box12134_6_gram46_run0_eq : (box12134_6_gram45_left.bind (run row12134Orientation.signs 10 0x40314310b394403143109783403143b943a99083)) = box12134_6_gram46_run0 := by decide +kernel

private theorem box12134_6_gram46_run : box12134_6_gram45_left.bind (run row12134Orientation.signs 10 0x40314310b394403143109783403143b943a99083) = box12134_6_gram46_run0 :=
  box12134_6_gram46_run0_eq

private def box12134_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram46_run0 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram46_left : Option (Grid 12) := box12134_6_gram46_leftRows.map Grid.ofRows
private theorem box12134_6_gram46_left_eq : splitChild? row12134Orientation.signs box12134_6_gram46_run0 0 0 9 10 (66641564686244) false = box12134_6_gram46_left := by decide +kernel

private def box12134_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram46_run0 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram46_right : Option (Grid 12) := box12134_6_gram46_rightRows.map Grid.ofRows
private theorem box12134_6_gram46_right_eq : splitChild? row12134Orientation.signs box12134_6_gram46_run0 0 0 9 10 (66641564686244) true = box12134_6_gram46_right := by decide +kernel

private def box12134_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram46_left.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a490434310))).map Grid.toRows)
private def box12134_6_gram47_run0 : Option (Grid 12) := box12134_6_gram47_run0Rows.map Grid.ofRows
private theorem box12134_6_gram47_run0_eq : (box12134_6_gram46_left.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a490434310)) = box12134_6_gram47_run0 := by decide +kernel

private theorem box12134_6_gram47_run : box12134_6_gram46_left.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a490434310) = box12134_6_gram47_run0 :=
  box12134_6_gram47_run0_eq

def box12134_6_gram47 : Tree 12 := .close 15 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a490434310
private theorem box12134_6_gram47_checked : box12134_6_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram47_run (by decide +kernel)

private def box12134_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram46_right.bind (run row12134Orientation.signs 18 0xb3a7b794b4939783874093ba84b9a3b9b3a9b894a9b38493b3a9b39487a3a893b4934310))).map Grid.toRows)
private def box12134_6_gram48_run0 : Option (Grid 12) := box12134_6_gram48_run0Rows.map Grid.ofRows
private theorem box12134_6_gram48_run0_eq : (box12134_6_gram46_right.bind (run row12134Orientation.signs 18 0xb3a7b794b4939783874093ba84b9a3b9b3a9b894a9b38493b3a9b39487a3a893b4934310)) = box12134_6_gram48_run0 := by decide +kernel

private theorem box12134_6_gram48_run : box12134_6_gram46_right.bind (run row12134Orientation.signs 18 0xb3a7b794b4939783874093ba84b9a3b9b3a9b894a9b38493b3a9b39487a3a893b4934310) = box12134_6_gram48_run0 :=
  box12134_6_gram48_run0_eq

def box12134_6_gram48 : Tree 12 := .close 18 0xb3a7b794b4939783874093ba84b9a3b9b3a9b894a9b38493b3a9b39487a3a893b4934310
private theorem box12134_6_gram48_checked : box12134_6_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram48_run (by decide +kernel)

def box12134_6_gram46 : Tree 12 := .split 10 0x40314310b394403143109783403143b943a99083 9 10 (66641564686244) box12134_6_gram47 box12134_6_gram48
private theorem box12134_6_gram46_checked : box12134_6_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram46_run box12134_6_gram46_left_eq box12134_6_gram46_right_eq box12134_6_gram47_checked box12134_6_gram48_checked

private theorem box12134_6_gram49_run : box12134_6_gram45_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram45_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram45_right

private def box12134_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram45_right 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram49_left : Option (Grid 12) := box12134_6_gram49_leftRows.map Grid.ofRows
private theorem box12134_6_gram49_left_eq : splitChild? row12134Orientation.signs box12134_6_gram45_right 0 0 9 10 (66641564686244) false = box12134_6_gram49_left := by decide +kernel

private def box12134_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram45_right 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram49_right : Option (Grid 12) := box12134_6_gram49_rightRows.map Grid.ofRows
private theorem box12134_6_gram49_right_eq : splitChild? row12134Orientation.signs box12134_6_gram45_right 0 0 9 10 (66641564686244) true = box12134_6_gram49_right := by decide +kernel

private def box12134_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram49_left.bind (run row12134Orientation.signs 32 0xa3b9b3a793a7a397a9b4b794978393bab4a9b3a7a397a9b4b7949783874084b9b4a9a9b4b8a3a893403143bab4a9b3a943a9a9b4b394b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_6_gram50_run0 : Option (Grid 12) := box12134_6_gram50_run0Rows.map Grid.ofRows
private theorem box12134_6_gram50_run0_eq : (box12134_6_gram49_left.bind (run row12134Orientation.signs 32 0xa3b9b3a793a7a397a9b4b794978393bab4a9b3a7a397a9b4b7949783874084b9b4a9a9b4b8a3a893403143bab4a9b3a943a9a9b4b394b4a943a9a9b4b4a997a4)) = box12134_6_gram50_run0 := by decide +kernel

private theorem box12134_6_gram50_run : box12134_6_gram49_left.bind (run row12134Orientation.signs 32 0xa3b9b3a793a7a397a9b4b794978393bab4a9b3a7a397a9b4b7949783874084b9b4a9a9b4b8a3a893403143bab4a9b3a943a9a9b4b394b4a943a9a9b4b4a997a4) = box12134_6_gram50_run0 :=
  box12134_6_gram50_run0_eq

def box12134_6_gram50 : Tree 12 := .close 32 0xa3b9b3a793a7a397a9b4b794978393bab4a9b3a7a397a9b4b7949783874084b9b4a9a9b4b8a3a893403143bab4a9b3a943a9a9b4b394b4a943a9a9b4b4a997a4
private theorem box12134_6_gram50_checked : box12134_6_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram50_run (by decide +kernel)

private def box12134_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram49_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_6_gram51_run0 : Option (Grid 12) := box12134_6_gram51_run0Rows.map Grid.ofRows
private theorem box12134_6_gram51_run0_eq : (box12134_6_gram49_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_6_gram51_run0 := by decide +kernel

private theorem box12134_6_gram51_run : box12134_6_gram49_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_6_gram51_run0 :=
  box12134_6_gram51_run0_eq

private def box12134_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram51_run0 0 0 3 9 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram51_left : Option (Grid 12) := box12134_6_gram51_leftRows.map Grid.ofRows
private theorem box12134_6_gram51_left_eq : splitChild? row12134Orientation.signs box12134_6_gram51_run0 0 0 3 9 (89930292986377) false = box12134_6_gram51_left := by decide +kernel

private def box12134_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram51_run0 0 0 3 9 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram51_right : Option (Grid 12) := box12134_6_gram51_rightRows.map Grid.ofRows
private theorem box12134_6_gram51_right_eq : splitChild? row12134Orientation.signs box12134_6_gram51_run0 0 0 3 9 (89930292986377) true = box12134_6_gram51_right := by decide +kernel

private def box12134_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram51_left.bind (run row12134Orientation.signs 2 0xb39443a9))).map Grid.toRows)
private def box12134_6_gram52_run0 : Option (Grid 12) := box12134_6_gram52_run0Rows.map Grid.ofRows
private theorem box12134_6_gram52_run0_eq : (box12134_6_gram51_left.bind (run row12134Orientation.signs 2 0xb39443a9)) = box12134_6_gram52_run0 := by decide +kernel

private theorem box12134_6_gram52_run : box12134_6_gram51_left.bind (run row12134Orientation.signs 2 0xb39443a9) = box12134_6_gram52_run0 :=
  box12134_6_gram52_run0_eq

private def box12134_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram52_run0 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram52_left : Option (Grid 12) := box12134_6_gram52_leftRows.map Grid.ofRows
private theorem box12134_6_gram52_left_eq : splitChild? row12134Orientation.signs box12134_6_gram52_run0 0 0 3 10 (-89930292986378) false = box12134_6_gram52_left := by decide +kernel

private def box12134_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram52_run0 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram52_right : Option (Grid 12) := box12134_6_gram52_rightRows.map Grid.ofRows
private theorem box12134_6_gram52_right_eq : splitChild? row12134Orientation.signs box12134_6_gram52_run0 0 0 3 10 (-89930292986378) true = box12134_6_gram52_right := by decide +kernel

private def box12134_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram52_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893))).map Grid.toRows)
private def box12134_6_gram53_run0 : Option (Grid 12) := box12134_6_gram53_run0Rows.map Grid.ofRows
private theorem box12134_6_gram53_run0_eq : (box12134_6_gram52_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893)) = box12134_6_gram53_run0 := by decide +kernel

private theorem box12134_6_gram53_run : box12134_6_gram52_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893) = box12134_6_gram53_run0 :=
  box12134_6_gram53_run0_eq

def box12134_6_gram53 : Tree 12 := .close 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893
private theorem box12134_6_gram53_checked : box12134_6_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram53_run (by decide +kernel)

private def box12134_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram52_right.bind (run row12134Orientation.signs 11 0xb3a9b3a7b794b394a97497a3978343b9b3a787a3a893))).map Grid.toRows)
private def box12134_6_gram54_run0 : Option (Grid 12) := box12134_6_gram54_run0Rows.map Grid.ofRows
private theorem box12134_6_gram54_run0_eq : (box12134_6_gram52_right.bind (run row12134Orientation.signs 11 0xb3a9b3a7b794b394a97497a3978343b9b3a787a3a893)) = box12134_6_gram54_run0 := by decide +kernel

private theorem box12134_6_gram54_run : box12134_6_gram52_right.bind (run row12134Orientation.signs 11 0xb3a9b3a7b794b394a97497a3978343b9b3a787a3a893) = box12134_6_gram54_run0 :=
  box12134_6_gram54_run0_eq

def box12134_6_gram54 : Tree 12 := .close 11 0xb3a9b3a7b794b394a97497a3978343b9b3a787a3a893
private theorem box12134_6_gram54_checked : box12134_6_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram54_run (by decide +kernel)

def box12134_6_gram52 : Tree 12 := .split 2 0xb39443a9 3 10 (-89930292986378) box12134_6_gram53 box12134_6_gram54
private theorem box12134_6_gram52_checked : box12134_6_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram52_run box12134_6_gram52_left_eq box12134_6_gram52_right_eq box12134_6_gram53_checked box12134_6_gram54_checked

private theorem box12134_6_gram55_run : box12134_6_gram51_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram51_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram51_right

private def box12134_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram51_right 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram55_left : Option (Grid 12) := box12134_6_gram55_leftRows.map Grid.ofRows
private theorem box12134_6_gram55_left_eq : splitChild? row12134Orientation.signs box12134_6_gram51_right 0 0 3 10 (-89930292986378) false = box12134_6_gram55_left := by decide +kernel

private def box12134_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram51_right 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram55_right : Option (Grid 12) := box12134_6_gram55_rightRows.map Grid.ofRows
private theorem box12134_6_gram55_right_eq : splitChild? row12134Orientation.signs box12134_6_gram51_right 0 0 3 10 (-89930292986378) true = box12134_6_gram55_right := by decide +kernel

private def box12134_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram55_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_6_gram56_run0 : Option (Grid 12) := box12134_6_gram56_run0Rows.map Grid.ofRows
private theorem box12134_6_gram56_run0_eq : (box12134_6_gram55_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_6_gram56_run0 := by decide +kernel

private theorem box12134_6_gram56_run : box12134_6_gram55_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_6_gram56_run0 :=
  box12134_6_gram56_run0_eq

def box12134_6_gram56 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_6_gram56_checked : box12134_6_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram56_run (by decide +kernel)

private def box12134_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram55_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_6_gram57_run0 : Option (Grid 12) := box12134_6_gram57_run0Rows.map Grid.ofRows
private theorem box12134_6_gram57_run0_eq : (box12134_6_gram55_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_6_gram57_run0 := by decide +kernel

private theorem box12134_6_gram57_run : box12134_6_gram55_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_6_gram57_run0 :=
  box12134_6_gram57_run0_eq

def box12134_6_gram57 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_6_gram57_checked : box12134_6_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram57_run (by decide +kernel)

def box12134_6_gram55 : Tree 12 := .split 0 0x0 3 10 (-89930292986378) box12134_6_gram56 box12134_6_gram57
private theorem box12134_6_gram55_checked : box12134_6_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram51_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram55_run box12134_6_gram55_left_eq box12134_6_gram55_right_eq box12134_6_gram56_checked box12134_6_gram57_checked

def box12134_6_gram51 : Tree 12 := .split 1 0xb4a9 3 9 (89930292986377) box12134_6_gram52 box12134_6_gram55
private theorem box12134_6_gram51_checked : box12134_6_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram51_run box12134_6_gram51_left_eq box12134_6_gram51_right_eq box12134_6_gram52_checked box12134_6_gram55_checked

def box12134_6_gram49 : Tree 12 := .split 0 0x0 9 10 (66641564686244) box12134_6_gram50 box12134_6_gram51
private theorem box12134_6_gram49_checked : box12134_6_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram49_run box12134_6_gram49_left_eq box12134_6_gram49_right_eq box12134_6_gram50_checked box12134_6_gram51_checked

def box12134_6_gram45 : Tree 12 := .split 1 0xb3a7 3 9 (66641564686244) box12134_6_gram46 box12134_6_gram49
private theorem box12134_6_gram45_checked : box12134_6_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram45_run box12134_6_gram45_left_eq box12134_6_gram45_right_eq box12134_6_gram46_checked box12134_6_gram49_checked

private def box12134_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram44_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_6_gram58_run0 : Option (Grid 12) := box12134_6_gram58_run0Rows.map Grid.ofRows
private theorem box12134_6_gram58_run0_eq : (box12134_6_gram44_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_6_gram58_run0 := by decide +kernel

private theorem box12134_6_gram58_run : box12134_6_gram44_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_6_gram58_run0 :=
  box12134_6_gram58_run0_eq

private def box12134_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram58_run0 0 0 3 9 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram58_left : Option (Grid 12) := box12134_6_gram58_leftRows.map Grid.ofRows
private theorem box12134_6_gram58_left_eq : splitChild? row12134Orientation.signs box12134_6_gram58_run0 0 0 3 9 (66641564686244) false = box12134_6_gram58_left := by decide +kernel

private def box12134_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram58_run0 0 0 3 9 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram58_right : Option (Grid 12) := box12134_6_gram58_rightRows.map Grid.ofRows
private theorem box12134_6_gram58_right_eq : splitChild? row12134Orientation.signs box12134_6_gram58_run0 0 0 3 9 (66641564686244) true = box12134_6_gram58_right := by decide +kernel

private def box12134_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram58_left.bind (run row12134Orientation.signs 2 0x43b9b398))).map Grid.toRows)
private def box12134_6_gram59_run0 : Option (Grid 12) := box12134_6_gram59_run0Rows.map Grid.ofRows
private theorem box12134_6_gram59_run0_eq : (box12134_6_gram58_left.bind (run row12134Orientation.signs 2 0x43b9b398)) = box12134_6_gram59_run0 := by decide +kernel

private theorem box12134_6_gram59_run : box12134_6_gram58_left.bind (run row12134Orientation.signs 2 0x43b9b398) = box12134_6_gram59_run0 :=
  box12134_6_gram59_run0_eq

private def box12134_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram59_run0 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram59_left : Option (Grid 12) := box12134_6_gram59_leftRows.map Grid.ofRows
private theorem box12134_6_gram59_left_eq : splitChild? row12134Orientation.signs box12134_6_gram59_run0 0 0 9 10 (66641564686244) false = box12134_6_gram59_left := by decide +kernel

private def box12134_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram59_run0 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram59_right : Option (Grid 12) := box12134_6_gram59_rightRows.map Grid.ofRows
private theorem box12134_6_gram59_right_eq : splitChild? row12134Orientation.signs box12134_6_gram59_run0 0 0 9 10 (66641564686244) true = box12134_6_gram59_right := by decide +kernel

private def box12134_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram59_left.bind (run row12134Orientation.signs 32 0x43baa3b94398b3a7a385b7a4a8947483874084b9b8a984a953a995b853984398b765a9b4b894a894708495a3a89375938493403184b9b4a943a995b853a853984398a9b4b894a89497a375a3a893849384b9b4a995b853984398a9b4b8948493431084b9b4a9a9b4b8948493403143ba84b9b4a9b3a943a995b8a9b4b894b394849384b9b4a943a997a4))).map Grid.toRows)
private def box12134_6_gram60_run0 : Option (Grid 12) := box12134_6_gram60_run0Rows.map Grid.ofRows
private theorem box12134_6_gram60_run0_eq : (box12134_6_gram59_left.bind (run row12134Orientation.signs 32 0x43baa3b94398b3a7a385b7a4a8947483874084b9b8a984a953a995b853984398b765a9b4b894a894708495a3a89375938493403184b9b4a943a995b853a853984398a9b4b894a89497a375a3a893849384b9b4a995b853984398a9b4b8948493431084b9b4a9a9b4b8948493403143ba84b9b4a9b3a943a995b8a9b4b894b394849384b9b4a943a997a4)) = box12134_6_gram60_run0 := by decide +kernel

private def box12134_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram60_run0.bind (run row12134Orientation.signs 32 0x43baa3b94398b3a7a385b7a4a8947483874084b9b8a984a953a995b853984398b765a9b4b894a894708495a3a89375938493403184b9b4a943a995b853a853984398a9b4b894a89497a3))).map Grid.toRows)
private def box12134_6_gram60_run32 : Option (Grid 12) := box12134_6_gram60_run32Rows.map Grid.ofRows
private theorem box12134_6_gram60_run32_eq : (box12134_6_gram60_run0.bind (run row12134Orientation.signs 32 0x43baa3b94398b3a7a385b7a4a8947483874084b9b8a984a953a995b853984398b765a9b4b894a894708495a3a89375938493403184b9b4a943a995b853a853984398a9b4b894a89497a3)) = box12134_6_gram60_run32 := by decide +kernel

private def box12134_6_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram60_run32.bind (run row12134Orientation.signs 5 0x43baa3b94398b3a7a385))).map Grid.toRows)
private def box12134_6_gram60_run64 : Option (Grid 12) := box12134_6_gram60_run64Rows.map Grid.ofRows
private theorem box12134_6_gram60_run64_eq : (box12134_6_gram60_run32.bind (run row12134Orientation.signs 5 0x43baa3b94398b3a7a385)) = box12134_6_gram60_run64 := by decide +kernel

private theorem box12134_6_gram60_run : box12134_6_gram59_left.bind (run row12134Orientation.signs 69 0x43baa3b94398b3a7a385b7a4a8947483874084b9b8a984a953a995b853984398b765a9b4b894a894708495a3a89375938493403184b9b4a943a995b853a853984398a9b4b894a89497a375a3a893849384b9b4a995b853984398a9b4b8948493431084b9b4a9a9b4b8948493403143ba84b9b4a9b3a943a995b8a9b4b894b394849384b9b4a943a997a4) = box12134_6_gram60_run64 :=
  run_from_eq row12134Orientation.signs 32 37 0x43baa3b94398b3a7a385b7a4a8947483874084b9b8a984a953a995b853984398b765a9b4b894a894708495a3a89375938493403184b9b4a943a995b853a853984398a9b4b894a89497a375a3a893849384b9b4a995b853984398a9b4b8948493431084b9b4a9a9b4b8948493403143ba84b9b4a9b3a943a995b8a9b4b894b394849384b9b4a943a997a4 box12134_6_gram60_run0_eq (run_from_eq row12134Orientation.signs 32 5 0x43baa3b94398b3a7a385b7a4a8947483874084b9b8a984a953a995b853984398b765a9b4b894a894708495a3a89375938493403184b9b4a943a995b853a853984398a9b4b894a89497a3 box12134_6_gram60_run32_eq (box12134_6_gram60_run64_eq))

def box12134_6_gram60 : Tree 12 := .close 69 0x43baa3b94398b3a7a385b7a4a8947483874084b9b8a984a953a995b853984398b765a9b4b894a894708495a3a89375938493403184b9b4a943a995b853a853984398a9b4b894a89497a375a3a893849384b9b4a995b853984398a9b4b8948493431084b9b4a9a9b4b8948493403143ba84b9b4a9b3a943a995b8a9b4b894b394849384b9b4a943a997a4
private theorem box12134_6_gram60_checked : box12134_6_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram59_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram60_run (by decide +kernel)

private def box12134_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram59_right.bind (run row12134Orientation.signs 30 0x4031431043bab3a9b3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031439884b9b4a943a9))).map Grid.toRows)
private def box12134_6_gram61_run0 : Option (Grid 12) := box12134_6_gram61_run0Rows.map Grid.ofRows
private theorem box12134_6_gram61_run0_eq : (box12134_6_gram59_right.bind (run row12134Orientation.signs 30 0x4031431043bab3a9b3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031439884b9b4a943a9)) = box12134_6_gram61_run0 := by decide +kernel

private theorem box12134_6_gram61_run : box12134_6_gram59_right.bind (run row12134Orientation.signs 30 0x4031431043bab3a9b3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031439884b9b4a943a9) = box12134_6_gram61_run0 :=
  box12134_6_gram61_run0_eq

private def box12134_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram61_run0 0 0 3 10 (-43352836386112) false).map Grid.toRows)
private def box12134_6_gram61_left : Option (Grid 12) := box12134_6_gram61_leftRows.map Grid.ofRows
private theorem box12134_6_gram61_left_eq : splitChild? row12134Orientation.signs box12134_6_gram61_run0 0 0 3 10 (-43352836386112) false = box12134_6_gram61_left := by decide +kernel

private def box12134_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram61_run0 0 0 3 10 (-43352836386112) true).map Grid.toRows)
private def box12134_6_gram61_right : Option (Grid 12) := box12134_6_gram61_rightRows.map Grid.ofRows
private theorem box12134_6_gram61_right_eq : splitChild? row12134Orientation.signs box12134_6_gram61_run0 0 0 3 10 (-43352836386112) true = box12134_6_gram61_right := by decide +kernel

private def box12134_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram61_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3))).map Grid.toRows)
private def box12134_6_gram62_run0 : Option (Grid 12) := box12134_6_gram62_run0Rows.map Grid.ofRows
private theorem box12134_6_gram62_run0_eq : (box12134_6_gram61_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3)) = box12134_6_gram62_run0 := by decide +kernel

private theorem box12134_6_gram62_run : box12134_6_gram61_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3) = box12134_6_gram62_run0 :=
  box12134_6_gram62_run0_eq

def box12134_6_gram62 : Tree 12 := .close 3 0xa3b9b3a7b7a3
private theorem box12134_6_gram62_checked : box12134_6_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram62_run (by decide +kernel)

private def box12134_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram61_right.bind (run row12134Orientation.signs 32 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a84075405340431084b964b953985098b276b07696b564b572a5b3a493a491a490a4b894b0845074b8a3b7a3b4a354a3849375837483a873a0738743a143a04380437043403154a095808740431053ba84b953985098b0a490a4b894b394b4a38493a073a04370434031431084b995b8b8a3b4a3a19391434031431043bab3a740314310))).map Grid.toRows)
private def box12134_6_gram63_run0 : Option (Grid 12) := box12134_6_gram63_run0Rows.map Grid.ofRows
private theorem box12134_6_gram63_run0_eq : (box12134_6_gram61_right.bind (run row12134Orientation.signs 32 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a84075405340431084b964b953985098b276b07696b564b572a5b3a493a491a490a4b894b0845074b8a3b7a3b4a354a3849375837483a873a0738743a143a04380437043403154a095808740431053ba84b953985098b0a490a4b894b394b4a38493a073a04370434031431084b995b8b8a3b4a3a19391434031431043bab3a740314310)) = box12134_6_gram63_run0 := by decide +kernel

private def box12134_6_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram63_run0.bind (run row12134Orientation.signs 32 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a84075405340431084b964b953985098b276b07696b564b572a5b3a493a491a490a4b894b0845074b8a3b7a3b4a354a3849375837483a873a0738743a143a04380437043))).map Grid.toRows)
private def box12134_6_gram63_run32 : Option (Grid 12) := box12134_6_gram63_run32Rows.map Grid.ofRows
private theorem box12134_6_gram63_run32_eq : (box12134_6_gram63_run0.bind (run row12134Orientation.signs 32 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a84075405340431084b964b953985098b276b07696b564b572a5b3a493a491a490a4b894b0845074b8a3b7a3b4a354a3849375837483a873a0738743a143a04380437043)) = box12134_6_gram63_run32 := by decide +kernel

private def box12134_6_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram63_run32.bind (run row12134Orientation.signs 21 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a8407540))).map Grid.toRows)
private def box12134_6_gram63_run64 : Option (Grid 12) := box12134_6_gram63_run64Rows.map Grid.ofRows
private theorem box12134_6_gram63_run64_eq : (box12134_6_gram63_run32.bind (run row12134Orientation.signs 21 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a8407540)) = box12134_6_gram63_run64 := by decide +kernel

private theorem box12134_6_gram63_run : box12134_6_gram61_right.bind (run row12134Orientation.signs 85 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a84075405340431084b964b953985098b276b07696b564b572a5b3a493a491a490a4b894b0845074b8a3b7a3b4a354a3849375837483a873a0738743a143a04380437043403154a095808740431053ba84b953985098b0a490a4b894b394b4a38493a073a04370434031431084b995b8b8a3b4a3a19391434031431043bab3a740314310) = box12134_6_gram63_run64 :=
  run_from_eq row12134Orientation.signs 32 53 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a84075405340431084b964b953985098b276b07696b564b572a5b3a493a491a490a4b894b0845074b8a3b7a3b4a354a3849375837483a873a0738743a143a04380437043403154a095808740431053ba84b953985098b0a490a4b894b394b4a38493a073a04370434031431084b995b8b8a3b4a3a19391434031431043bab3a740314310 box12134_6_gram63_run0_eq (run_from_eq row12134Orientation.signs 32 21 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a84075405340431084b964b953985098b276b07696b564b572a5b3a493a491a490a4b894b0845074b8a3b7a3b4a354a3849375837483a873a0738743a143a04380437043 box12134_6_gram63_run32_eq (box12134_6_gram63_run64_eq))

def box12134_6_gram63 : Tree 12 := .close 85 0xb076b084607470546054b8a3b7a3b4a354a3804365b25092905260529231403132b095802170a84075405340431084b964b953985098b276b07696b564b572a5b3a493a491a490a4b894b0845074b8a3b7a3b4a354a3849375837483a873a0738743a143a04380437043403154a095808740431053ba84b953985098b0a490a4b894b394b4a38493a073a04370434031431084b995b8b8a3b4a3a19391434031431043bab3a740314310
private theorem box12134_6_gram63_checked : box12134_6_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram63_run (by decide +kernel)

def box12134_6_gram61 : Tree 12 := .split 30 0x4031431043bab3a9b3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031431043bab3944031439884b9b4a943a9 3 10 (-43352836386112) box12134_6_gram62 box12134_6_gram63
private theorem box12134_6_gram61_checked : box12134_6_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram59_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram61_run box12134_6_gram61_left_eq box12134_6_gram61_right_eq box12134_6_gram62_checked box12134_6_gram63_checked

def box12134_6_gram59 : Tree 12 := .split 2 0x43b9b398 9 10 (66641564686244) box12134_6_gram60 box12134_6_gram61
private theorem box12134_6_gram59_checked : box12134_6_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram59_run box12134_6_gram59_left_eq box12134_6_gram59_right_eq box12134_6_gram60_checked box12134_6_gram61_checked

private theorem box12134_6_gram64_run : box12134_6_gram58_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram58_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram58_right

private def box12134_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram58_right 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram64_left : Option (Grid 12) := box12134_6_gram64_leftRows.map Grid.ofRows
private theorem box12134_6_gram64_left_eq : splitChild? row12134Orientation.signs box12134_6_gram58_right 0 0 9 10 (66641564686244) false = box12134_6_gram64_left := by decide +kernel

private def box12134_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram58_right 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram64_right : Option (Grid 12) := box12134_6_gram64_rightRows.map Grid.ofRows
private theorem box12134_6_gram64_right_eq : splitChild? row12134Orientation.signs box12134_6_gram58_right 0 0 9 10 (66641564686244) true = box12134_6_gram64_right := by decide +kernel

private def box12134_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram64_left.bind (run row12134Orientation.signs 32 0xb076b0a4b794a0947084904380437043403174808740431043ba84b9b3a790a4b894b394a3948473a073a04380437043403184708740431043ba84b9b4a9b3a7a9b4b794b394a394b8a39783704340318740431084b9b4a943a9a9b4b39440314310b4a943a9a9b4b8a3a89340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a9))).map Grid.toRows)
private def box12134_6_gram65_run0 : Option (Grid 12) := box12134_6_gram65_run0Rows.map Grid.ofRows
private theorem box12134_6_gram65_run0_eq : (box12134_6_gram64_left.bind (run row12134Orientation.signs 32 0xb076b0a4b794a0947084904380437043403174808740431043ba84b9b3a790a4b894b394a3948473a073a04380437043403184708740431043ba84b9b4a9b3a7a9b4b794b394a394b8a39783704340318740431084b9b4a943a9a9b4b39440314310b4a943a9a9b4b8a3a89340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a9)) = box12134_6_gram65_run0 := by decide +kernel

private def box12134_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram65_run0.bind (run row12134Orientation.signs 32 0xb076b0a4b794a0947084904380437043403174808740431043ba84b9b3a790a4b894b394a3948473a073a04380437043403184708740431043ba84b9b4a9b3a7a9b4b794))).map Grid.toRows)
private def box12134_6_gram65_run32 : Option (Grid 12) := box12134_6_gram65_run32Rows.map Grid.ofRows
private theorem box12134_6_gram65_run32_eq : (box12134_6_gram65_run0.bind (run row12134Orientation.signs 32 0xb076b0a4b794a0947084904380437043403174808740431043ba84b9b3a790a4b894b394a3948473a073a04380437043403184708740431043ba84b9b4a9b3a7a9b4b794)) = box12134_6_gram65_run32 := by decide +kernel

private def box12134_6_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram65_run32.bind (run row12134Orientation.signs 2 0xb076b0a4))).map Grid.toRows)
private def box12134_6_gram65_run64 : Option (Grid 12) := box12134_6_gram65_run64Rows.map Grid.ofRows
private theorem box12134_6_gram65_run64_eq : (box12134_6_gram65_run32.bind (run row12134Orientation.signs 2 0xb076b0a4)) = box12134_6_gram65_run64 := by decide +kernel

private theorem box12134_6_gram65_run : box12134_6_gram64_left.bind (run row12134Orientation.signs 66 0xb076b0a4b794a0947084904380437043403174808740431043ba84b9b3a790a4b894b394a3948473a073a04380437043403184708740431043ba84b9b4a9b3a7a9b4b794b394a394b8a39783704340318740431084b9b4a943a9a9b4b39440314310b4a943a9a9b4b8a3a89340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a9) = box12134_6_gram65_run64 :=
  run_from_eq row12134Orientation.signs 32 34 0xb076b0a4b794a0947084904380437043403174808740431043ba84b9b3a790a4b894b394a3948473a073a04380437043403184708740431043ba84b9b4a9b3a7a9b4b794b394a394b8a39783704340318740431084b9b4a943a9a9b4b39440314310b4a943a9a9b4b8a3a89340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a9 box12134_6_gram65_run0_eq (run_from_eq row12134Orientation.signs 32 2 0xb076b0a4b794a0947084904380437043403174808740431043ba84b9b3a790a4b894b394a3948473a073a04380437043403184708740431043ba84b9b4a9b3a7a9b4b794 box12134_6_gram65_run32_eq (box12134_6_gram65_run64_eq))

def box12134_6_gram65 : Tree 12 := .close 66 0xb076b0a4b794a0947084904380437043403174808740431043ba84b9b3a790a4b894b394a3948473a073a04380437043403184708740431043ba84b9b4a9b3a7a9b4b794b394a394b8a39783704340318740431084b9b4a943a9a9b4b39440314310b4a943a9a9b4b8a3a89340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a9
private theorem box12134_6_gram65_checked : box12134_6_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram65_run (by decide +kernel)

private def box12134_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram64_right.bind (run row12134Orientation.signs 16 0x4031431043bab3a9b39440314310403143bab3944310403143104031b4a943a9))).map Grid.toRows)
private def box12134_6_gram66_run0 : Option (Grid 12) := box12134_6_gram66_run0Rows.map Grid.ofRows
private theorem box12134_6_gram66_run0_eq : (box12134_6_gram64_right.bind (run row12134Orientation.signs 16 0x4031431043bab3a9b39440314310403143bab3944310403143104031b4a943a9)) = box12134_6_gram66_run0 := by decide +kernel

private theorem box12134_6_gram66_run : box12134_6_gram64_right.bind (run row12134Orientation.signs 16 0x4031431043bab3a9b39440314310403143bab3944310403143104031b4a943a9) = box12134_6_gram66_run0 :=
  box12134_6_gram66_run0_eq

private def box12134_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram66_run0 0 0 3 10 (-43352836386112) false).map Grid.toRows)
private def box12134_6_gram66_left : Option (Grid 12) := box12134_6_gram66_leftRows.map Grid.ofRows
private theorem box12134_6_gram66_left_eq : splitChild? row12134Orientation.signs box12134_6_gram66_run0 0 0 3 10 (-43352836386112) false = box12134_6_gram66_left := by decide +kernel

private def box12134_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram66_run0 0 0 3 10 (-43352836386112) true).map Grid.toRows)
private def box12134_6_gram66_right : Option (Grid 12) := box12134_6_gram66_rightRows.map Grid.ofRows
private theorem box12134_6_gram66_right_eq : splitChild? row12134Orientation.signs box12134_6_gram66_run0 0 0 3 10 (-43352836386112) true = box12134_6_gram66_right := by decide +kernel

private def box12134_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram66_left.bind (run row12134Orientation.signs 19 0xa09490a3a073a04370434031431043bab3a7b7a34031431043bab3a9b3a7b76590a475a3a073))).map Grid.toRows)
private def box12134_6_gram67_run0 : Option (Grid 12) := box12134_6_gram67_run0Rows.map Grid.ofRows
private theorem box12134_6_gram67_run0_eq : (box12134_6_gram66_left.bind (run row12134Orientation.signs 19 0xa09490a3a073a04370434031431043bab3a7b7a34031431043bab3a9b3a7b76590a475a3a073)) = box12134_6_gram67_run0 := by decide +kernel

private theorem box12134_6_gram67_run : box12134_6_gram66_left.bind (run row12134Orientation.signs 19 0xa09490a3a073a04370434031431043bab3a7b7a34031431043bab3a9b3a7b76590a475a3a073) = box12134_6_gram67_run0 :=
  box12134_6_gram67_run0_eq

def box12134_6_gram67 : Tree 12 := .close 19 0xa09490a3a073a04370434031431043bab3a7b7a34031431043bab3a9b3a7b76590a475a3a073
private theorem box12134_6_gram67_checked : box12134_6_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram66_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram67_run (by decide +kernel)

private def box12134_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram66_right.bind (run row12134Orientation.signs 14 0x43b9b3a793a4a394b7a34310b3a4b3944031431043bab3a740314310))).map Grid.toRows)
private def box12134_6_gram68_run0 : Option (Grid 12) := box12134_6_gram68_run0Rows.map Grid.ofRows
private theorem box12134_6_gram68_run0_eq : (box12134_6_gram66_right.bind (run row12134Orientation.signs 14 0x43b9b3a793a4a394b7a34310b3a4b3944031431043bab3a740314310)) = box12134_6_gram68_run0 := by decide +kernel

private theorem box12134_6_gram68_run : box12134_6_gram66_right.bind (run row12134Orientation.signs 14 0x43b9b3a793a4a394b7a34310b3a4b3944031431043bab3a740314310) = box12134_6_gram68_run0 :=
  box12134_6_gram68_run0_eq

def box12134_6_gram68 : Tree 12 := .close 14 0x43b9b3a793a4a394b7a34310b3a4b3944031431043bab3a740314310
private theorem box12134_6_gram68_checked : box12134_6_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram68_run (by decide +kernel)

def box12134_6_gram66 : Tree 12 := .split 16 0x4031431043bab3a9b39440314310403143bab3944310403143104031b4a943a9 3 10 (-43352836386112) box12134_6_gram67 box12134_6_gram68
private theorem box12134_6_gram66_checked : box12134_6_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram64_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram66_run box12134_6_gram66_left_eq box12134_6_gram66_right_eq box12134_6_gram67_checked box12134_6_gram68_checked

def box12134_6_gram64 : Tree 12 := .split 0 0x0 9 10 (66641564686244) box12134_6_gram65 box12134_6_gram66
private theorem box12134_6_gram64_checked : box12134_6_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram58_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram64_run box12134_6_gram64_left_eq box12134_6_gram64_right_eq box12134_6_gram65_checked box12134_6_gram66_checked

def box12134_6_gram58 : Tree 12 := .split 1 0xb3a7 3 9 (66641564686244) box12134_6_gram59 box12134_6_gram64
private theorem box12134_6_gram58_checked : box12134_6_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram58_run box12134_6_gram58_left_eq box12134_6_gram58_right_eq box12134_6_gram59_checked box12134_6_gram64_checked

def box12134_6_gram44 : Tree 12 := .split 2 0xb4a997a4 3 10 (-66641564686245) box12134_6_gram45 box12134_6_gram58
theorem box12134_6_gram44_checked : box12134_6_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram44_run box12134_6_gram44_left_eq box12134_6_gram44_right_eq box12134_6_gram45_checked box12134_6_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
