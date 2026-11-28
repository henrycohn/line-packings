module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram736_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_1_gram788_run0 : Option (Grid 12) := box27686_1_gram788_run0Rows.map Grid.ofRows
private theorem box27686_1_gram788_run0_eq : (box27686_1_gram736_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_1_gram788_run0 := by decide +kernel

private theorem box27686_1_gram788_run : box27686_1_gram736_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_1_gram788_run0 :=
  box27686_1_gram788_run0_eq

private def box27686_1_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram788_run0 0 0 1 7 (-90748299523320) false).map Grid.toRows)
private def box27686_1_gram788_left : Option (Grid 12) := box27686_1_gram788_leftRows.map Grid.ofRows
private theorem box27686_1_gram788_left_eq : splitChild? row27686Orientation.signs box27686_1_gram788_run0 0 0 1 7 (-90748299523320) false = box27686_1_gram788_left := by decide +kernel

private def box27686_1_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram788_run0 0 0 1 7 (-90748299523320) true).map Grid.toRows)
private def box27686_1_gram788_right : Option (Grid 12) := box27686_1_gram788_rightRows.map Grid.ofRows
private theorem box27686_1_gram788_right_eq : splitChild? row27686Orientation.signs box27686_1_gram788_run0 0 0 1 7 (-90748299523320) true = box27686_1_gram788_right := by decide +kernel

private def box27686_1_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram788_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531))).map Grid.toRows)
private def box27686_1_gram789_run0 : Option (Grid 12) := box27686_1_gram789_run0Rows.map Grid.ofRows
private theorem box27686_1_gram789_run0_eq : (box27686_1_gram788_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531)) = box27686_1_gram789_run0 := by decide +kernel

private theorem box27686_1_gram789_run : box27686_1_gram788_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531) = box27686_1_gram789_run0 :=
  box27686_1_gram789_run0_eq

def box27686_1_gram789 : Tree 12 := .close 5 0x71a5a175719491737531
private theorem box27686_1_gram789_checked : box27686_1_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram788_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram789_run (by decide +kernel)

private theorem box27686_1_gram790_run : box27686_1_gram788_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram788_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram788_right

private def box27686_1_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram788_right 0 0 3 7 (155583234677238) false).map Grid.toRows)
private def box27686_1_gram790_left : Option (Grid 12) := box27686_1_gram790_leftRows.map Grid.ofRows
private theorem box27686_1_gram790_left_eq : splitChild? row27686Orientation.signs box27686_1_gram788_right 0 0 3 7 (155583234677238) false = box27686_1_gram790_left := by decide +kernel

private def box27686_1_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram788_right 0 0 3 7 (155583234677238) true).map Grid.toRows)
private def box27686_1_gram790_right : Option (Grid 12) := box27686_1_gram790_rightRows.map Grid.ofRows
private theorem box27686_1_gram790_right_eq : splitChild? row27686Orientation.signs box27686_1_gram788_right 0 0 3 7 (155583234677238) true = box27686_1_gram790_right := by decide +kernel

private theorem box27686_1_gram791_run : box27686_1_gram790_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram790_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram790_left

private def box27686_1_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram790_left 0 0 1 10 (156654255211450) false).map Grid.toRows)
private def box27686_1_gram791_left : Option (Grid 12) := box27686_1_gram791_leftRows.map Grid.ofRows
private theorem box27686_1_gram791_left_eq : splitChild? row27686Orientation.signs box27686_1_gram790_left 0 0 1 10 (156654255211450) false = box27686_1_gram791_left := by decide +kernel

private def box27686_1_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram790_left 0 0 1 10 (156654255211450) true).map Grid.toRows)
private def box27686_1_gram791_right : Option (Grid 12) := box27686_1_gram791_rightRows.map Grid.ofRows
private theorem box27686_1_gram791_right_eq : splitChild? row27686Orientation.signs box27686_1_gram790_left 0 0 1 10 (156654255211450) true = box27686_1_gram791_right := by decide +kernel

private theorem box27686_1_gram792_run : box27686_1_gram791_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram791_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram791_left

private def box27686_1_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram791_left 0 0 1 7 (-52446681616391) false).map Grid.toRows)
private def box27686_1_gram792_left : Option (Grid 12) := box27686_1_gram792_leftRows.map Grid.ofRows
private theorem box27686_1_gram792_left_eq : splitChild? row27686Orientation.signs box27686_1_gram791_left 0 0 1 7 (-52446681616391) false = box27686_1_gram792_left := by decide +kernel

private def box27686_1_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram791_left 0 0 1 7 (-52446681616391) true).map Grid.toRows)
private def box27686_1_gram792_right : Option (Grid 12) := box27686_1_gram792_rightRows.map Grid.ofRows
private theorem box27686_1_gram792_right_eq : splitChild? row27686Orientation.signs box27686_1_gram791_left 0 0 1 7 (-52446681616391) true = box27686_1_gram792_right := by decide +kernel

private def box27686_1_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram792_left.bind (run row27686Orientation.signs 7 0x321021303210213075a132717531))).map Grid.toRows)
private def box27686_1_gram793_run0 : Option (Grid 12) := box27686_1_gram793_run0Rows.map Grid.ofRows
private theorem box27686_1_gram793_run0_eq : (box27686_1_gram792_left.bind (run row27686Orientation.signs 7 0x321021303210213075a132717531)) = box27686_1_gram793_run0 := by decide +kernel

private theorem box27686_1_gram793_run : box27686_1_gram792_left.bind (run row27686Orientation.signs 7 0x321021303210213075a132717531) = box27686_1_gram793_run0 :=
  box27686_1_gram793_run0_eq

private def box27686_1_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram793_run0 0 0 3 7 (131296192493134) false).map Grid.toRows)
private def box27686_1_gram793_left : Option (Grid 12) := box27686_1_gram793_leftRows.map Grid.ofRows
private theorem box27686_1_gram793_left_eq : splitChild? row27686Orientation.signs box27686_1_gram793_run0 0 0 3 7 (131296192493134) false = box27686_1_gram793_left := by decide +kernel

private def box27686_1_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram793_run0 0 0 3 7 (131296192493134) true).map Grid.toRows)
private def box27686_1_gram793_right : Option (Grid 12) := box27686_1_gram793_rightRows.map Grid.ofRows
private theorem box27686_1_gram793_right_eq : splitChild? row27686Orientation.signs box27686_1_gram793_run0 0 0 3 7 (131296192493134) true = box27686_1_gram793_right := by decide +kernel

private def box27686_1_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram793_left.bind (run row27686Orientation.signs 6 0x9830a2739173807350737031))).map Grid.toRows)
private def box27686_1_gram794_run0 : Option (Grid 12) := box27686_1_gram794_run0Rows.map Grid.ofRows
private theorem box27686_1_gram794_run0_eq : (box27686_1_gram793_left.bind (run row27686Orientation.signs 6 0x9830a2739173807350737031)) = box27686_1_gram794_run0 := by decide +kernel

private theorem box27686_1_gram794_run : box27686_1_gram793_left.bind (run row27686Orientation.signs 6 0x9830a2739173807350737031) = box27686_1_gram794_run0 :=
  box27686_1_gram794_run0_eq

private def box27686_1_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram794_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram794_left : Option (Grid 12) := box27686_1_gram794_leftRows.map Grid.ofRows
private theorem box27686_1_gram794_left_eq : splitChild? row27686Orientation.signs box27686_1_gram794_run0 0 0 1 10 (132902723294452) false = box27686_1_gram794_left := by decide +kernel

private def box27686_1_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram794_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram794_right : Option (Grid 12) := box27686_1_gram794_rightRows.map Grid.ofRows
private theorem box27686_1_gram794_right_eq : splitChild? row27686Orientation.signs box27686_1_gram794_run0 0 0 1 10 (132902723294452) true = box27686_1_gram794_right := by decide +kernel

private def box27686_1_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram794_left.bind (run row27686Orientation.signs 6 0x435175a154a1a471a051a941))).map Grid.toRows)
private def box27686_1_gram795_run0 : Option (Grid 12) := box27686_1_gram795_run0Rows.map Grid.ofRows
private theorem box27686_1_gram795_run0_eq : (box27686_1_gram794_left.bind (run row27686Orientation.signs 6 0x435175a154a1a471a051a941)) = box27686_1_gram795_run0 := by decide +kernel

private theorem box27686_1_gram795_run : box27686_1_gram794_left.bind (run row27686Orientation.signs 6 0x435175a154a1a471a051a941) = box27686_1_gram795_run0 :=
  box27686_1_gram795_run0_eq

private def box27686_1_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram795_run0 0 0 1 7 (-71597490569856) false).map Grid.toRows)
private def box27686_1_gram795_left : Option (Grid 12) := box27686_1_gram795_leftRows.map Grid.ofRows
private theorem box27686_1_gram795_left_eq : splitChild? row27686Orientation.signs box27686_1_gram795_run0 0 0 1 7 (-71597490569856) false = box27686_1_gram795_left := by decide +kernel

private def box27686_1_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram795_run0 0 0 1 7 (-71597490569856) true).map Grid.toRows)
private def box27686_1_gram795_right : Option (Grid 12) := box27686_1_gram795_rightRows.map Grid.ofRows
private theorem box27686_1_gram795_right_eq : splitChild? row27686Orientation.signs box27686_1_gram795_run0 0 0 1 7 (-71597490569856) true = box27686_1_gram795_right := by decide +kernel

private def box27686_1_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram795_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_1_gram796_run0 : Option (Grid 12) := box27686_1_gram796_run0Rows.map Grid.ofRows
private theorem box27686_1_gram796_run0_eq : (box27686_1_gram795_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_1_gram796_run0 := by decide +kernel

private theorem box27686_1_gram796_run : box27686_1_gram795_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_1_gram796_run0 :=
  box27686_1_gram796_run0_eq

def box27686_1_gram796 : Tree 12 := .close 2 0xa7517531
private theorem box27686_1_gram796_checked : box27686_1_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram795_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram796_run (by decide +kernel)

private def box27686_1_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram795_right.bind (run row27686Orientation.signs 32 0x309490848043408184a0a4908490a98090a843a780a4a084819391438043403184a08490a480a940984043a78043403184a0a4908490a980984043a78493807387a18741403184a0a49043a787a38493a983a3514351a05150314031a490a375a983547153714351403198a0a940a375a073a37275a154a1a471a37153714371a2717031))).map Grid.toRows)
private def box27686_1_gram797_run0 : Option (Grid 12) := box27686_1_gram797_run0Rows.map Grid.ofRows
private theorem box27686_1_gram797_run0_eq : (box27686_1_gram795_right.bind (run row27686Orientation.signs 32 0x309490848043408184a0a4908490a98090a843a780a4a084819391438043403184a08490a480a940984043a78043403184a0a4908490a980984043a78493807387a18741403184a0a49043a787a38493a983a3514351a05150314031a490a375a983547153714351403198a0a940a375a073a37275a154a1a471a37153714371a2717031)) = box27686_1_gram797_run0 := by decide +kernel

private def box27686_1_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram797_run0.bind (run row27686Orientation.signs 32 0x309490848043408184a0a4908490a98090a843a780a4a084819391438043403184a08490a480a940984043a78043403184a0a4908490a980984043a78493807387a18741))).map Grid.toRows)
private def box27686_1_gram797_run32 : Option (Grid 12) := box27686_1_gram797_run32Rows.map Grid.ofRows
private theorem box27686_1_gram797_run32_eq : (box27686_1_gram797_run0.bind (run row27686Orientation.signs 32 0x309490848043408184a0a4908490a98090a843a780a4a084819391438043403184a08490a480a940984043a78043403184a0a4908490a980984043a78493807387a18741)) = box27686_1_gram797_run32 := by decide +kernel

private def box27686_1_gram797_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram797_run32.bind (run row27686Orientation.signs 2 0x30949084))).map Grid.toRows)
private def box27686_1_gram797_run64 : Option (Grid 12) := box27686_1_gram797_run64Rows.map Grid.ofRows
private theorem box27686_1_gram797_run64_eq : (box27686_1_gram797_run32.bind (run row27686Orientation.signs 2 0x30949084)) = box27686_1_gram797_run64 := by decide +kernel

private theorem box27686_1_gram797_run : box27686_1_gram795_right.bind (run row27686Orientation.signs 66 0x309490848043408184a0a4908490a98090a843a780a4a084819391438043403184a08490a480a940984043a78043403184a0a4908490a980984043a78493807387a18741403184a0a49043a787a38493a983a3514351a05150314031a490a375a983547153714351403198a0a940a375a073a37275a154a1a471a37153714371a2717031) = box27686_1_gram797_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x309490848043408184a0a4908490a98090a843a780a4a084819391438043403184a08490a480a940984043a78043403184a0a4908490a980984043a78493807387a18741403184a0a49043a787a38493a983a3514351a05150314031a490a375a983547153714351403198a0a940a375a073a37275a154a1a471a37153714371a2717031 box27686_1_gram797_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x309490848043408184a0a4908490a98090a843a780a4a084819391438043403184a08490a480a940984043a78043403184a0a4908490a980984043a78493807387a18741 box27686_1_gram797_run32_eq (box27686_1_gram797_run64_eq))

def box27686_1_gram797 : Tree 12 := .close 66 0x309490848043408184a0a4908490a98090a843a780a4a084819391438043403184a08490a480a940984043a78043403184a0a4908490a980984043a78493807387a18741403184a0a49043a787a38493a983a3514351a05150314031a490a375a983547153714351403198a0a940a375a073a37275a154a1a471a37153714371a2717031
private theorem box27686_1_gram797_checked : box27686_1_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram795_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram797_run (by decide +kernel)

def box27686_1_gram795 : Tree 12 := .split 6 0x435175a154a1a471a051a941 1 7 (-71597490569856) box27686_1_gram796 box27686_1_gram797
private theorem box27686_1_gram795_checked : box27686_1_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram794_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram795_run box27686_1_gram795_left_eq box27686_1_gram795_right_eq box27686_1_gram796_checked box27686_1_gram797_checked

private def box27686_1_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram794_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_1_gram798_run0 : Option (Grid 12) := box27686_1_gram798_run0Rows.map Grid.ofRows
private theorem box27686_1_gram798_run0_eq : (box27686_1_gram794_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_1_gram798_run0 := by decide +kernel

private theorem box27686_1_gram798_run : box27686_1_gram794_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_1_gram798_run0 :=
  box27686_1_gram798_run0_eq

def box27686_1_gram798 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_1_gram798_checked : box27686_1_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram794_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram798_run (by decide +kernel)

def box27686_1_gram794 : Tree 12 := .split 6 0x9830a2739173807350737031 1 10 (132902723294452) box27686_1_gram795 box27686_1_gram798
private theorem box27686_1_gram794_checked : box27686_1_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram793_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram794_run box27686_1_gram794_left_eq box27686_1_gram794_right_eq box27686_1_gram795_checked box27686_1_gram798_checked

private def box27686_1_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram793_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_1_gram799_run0 : Option (Grid 12) := box27686_1_gram799_run0Rows.map Grid.ofRows
private theorem box27686_1_gram799_run0_eq : (box27686_1_gram793_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_1_gram799_run0 := by decide +kernel

private theorem box27686_1_gram799_run : box27686_1_gram793_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_1_gram799_run0 :=
  box27686_1_gram799_run0_eq

def box27686_1_gram799 : Tree 12 := .close 2 0xa1757531
private theorem box27686_1_gram799_checked : box27686_1_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram793_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram799_run (by decide +kernel)

def box27686_1_gram793 : Tree 12 := .split 7 0x321021303210213075a132717531 3 7 (131296192493134) box27686_1_gram794 box27686_1_gram799
private theorem box27686_1_gram793_checked : box27686_1_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram792_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram793_run box27686_1_gram793_left_eq box27686_1_gram793_right_eq box27686_1_gram794_checked box27686_1_gram799_checked

private theorem box27686_1_gram800_run : box27686_1_gram792_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram792_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram792_right

private def box27686_1_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram792_right 0 0 3 7 (131296192493134) false).map Grid.toRows)
private def box27686_1_gram800_left : Option (Grid 12) := box27686_1_gram800_leftRows.map Grid.ofRows
private theorem box27686_1_gram800_left_eq : splitChild? row27686Orientation.signs box27686_1_gram792_right 0 0 3 7 (131296192493134) false = box27686_1_gram800_left := by decide +kernel

private def box27686_1_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram792_right 0 0 3 7 (131296192493134) true).map Grid.toRows)
private def box27686_1_gram800_right : Option (Grid 12) := box27686_1_gram800_rightRows.map Grid.ofRows
private theorem box27686_1_gram800_right_eq : splitChild? row27686Orientation.signs box27686_1_gram792_right 0 0 3 7 (131296192493134) true = box27686_1_gram800_right := by decide +kernel

private theorem box27686_1_gram801_run : box27686_1_gram800_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram800_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram800_left

private def box27686_1_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram800_left 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram801_left : Option (Grid 12) := box27686_1_gram801_leftRows.map Grid.ofRows
private theorem box27686_1_gram801_left_eq : splitChild? row27686Orientation.signs box27686_1_gram800_left 0 0 1 10 (132902723294452) false = box27686_1_gram801_left := by decide +kernel

private def box27686_1_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram800_left 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram801_right : Option (Grid 12) := box27686_1_gram801_rightRows.map Grid.ofRows
private theorem box27686_1_gram801_right_eq : splitChild? row27686Orientation.signs box27686_1_gram800_left 0 0 1 10 (132902723294452) true = box27686_1_gram801_right := by decide +kernel

private theorem box27686_1_gram802_run : box27686_1_gram801_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram801_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram801_left

private def box27686_1_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram801_left 0 0 1 7 (-33295872662927) false).map Grid.toRows)
private def box27686_1_gram802_left : Option (Grid 12) := box27686_1_gram802_leftRows.map Grid.ofRows
private theorem box27686_1_gram802_left_eq : splitChild? row27686Orientation.signs box27686_1_gram801_left 0 0 1 7 (-33295872662927) false = box27686_1_gram802_left := by decide +kernel

private def box27686_1_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram801_left 0 0 1 7 (-33295872662927) true).map Grid.toRows)
private def box27686_1_gram802_right : Option (Grid 12) := box27686_1_gram802_rightRows.map Grid.ofRows
private theorem box27686_1_gram802_right_eq : splitChild? row27686Orientation.signs box27686_1_gram801_left 0 0 1 7 (-33295872662927) true = box27686_1_gram802_right := by decide +kernel

private def box27686_1_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram802_left.bind (run row27686Orientation.signs 18 0xa2714351a051327092302130607254717051327032a7a273507375a1a471a37187317031))).map Grid.toRows)
private def box27686_1_gram803_run0 : Option (Grid 12) := box27686_1_gram803_run0Rows.map Grid.ofRows
private theorem box27686_1_gram803_run0_eq : (box27686_1_gram802_left.bind (run row27686Orientation.signs 18 0xa2714351a051327092302130607254717051327032a7a273507375a1a471a37187317031)) = box27686_1_gram803_run0 := by decide +kernel

private theorem box27686_1_gram803_run : box27686_1_gram802_left.bind (run row27686Orientation.signs 18 0xa2714351a051327092302130607254717051327032a7a273507375a1a471a37187317031) = box27686_1_gram803_run0 :=
  box27686_1_gram803_run0_eq

private def box27686_1_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram803_run0 0 0 3 7 (119152671401082) false).map Grid.toRows)
private def box27686_1_gram803_left : Option (Grid 12) := box27686_1_gram803_leftRows.map Grid.ofRows
private theorem box27686_1_gram803_left_eq : splitChild? row27686Orientation.signs box27686_1_gram803_run0 0 0 3 7 (119152671401082) false = box27686_1_gram803_left := by decide +kernel

private def box27686_1_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram803_run0 0 0 3 7 (119152671401082) true).map Grid.toRows)
private def box27686_1_gram803_right : Option (Grid 12) := box27686_1_gram803_rightRows.map Grid.ofRows
private theorem box27686_1_gram803_right_eq : splitChild? row27686Orientation.signs box27686_1_gram803_run0 0 0 3 7 (119152671401082) true = box27686_1_gram803_right := by decide +kernel

private def box27686_1_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram803_left.bind (run row27686Orientation.signs 15 0x9840849384a0213040313270983084a743a732a7a0738073a37143717031))).map Grid.toRows)
private def box27686_1_gram804_run0 : Option (Grid 12) := box27686_1_gram804_run0Rows.map Grid.ofRows
private theorem box27686_1_gram804_run0_eq : (box27686_1_gram803_left.bind (run row27686Orientation.signs 15 0x9840849384a0213040313270983084a743a732a7a0738073a37143717031)) = box27686_1_gram804_run0 := by decide +kernel

private theorem box27686_1_gram804_run : box27686_1_gram803_left.bind (run row27686Orientation.signs 15 0x9840849384a0213040313270983084a743a732a7a0738073a37143717031) = box27686_1_gram804_run0 :=
  box27686_1_gram804_run0_eq

private def box27686_1_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram804_run0 0 0 1 10 (121026957335953) false).map Grid.toRows)
private def box27686_1_gram804_left : Option (Grid 12) := box27686_1_gram804_leftRows.map Grid.ofRows
private theorem box27686_1_gram804_left_eq : splitChild? row27686Orientation.signs box27686_1_gram804_run0 0 0 1 10 (121026957335953) false = box27686_1_gram804_left := by decide +kernel

private def box27686_1_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram804_run0 0 0 1 10 (121026957335953) true).map Grid.toRows)
private def box27686_1_gram804_right : Option (Grid 12) := box27686_1_gram804_rightRows.map Grid.ofRows
private theorem box27686_1_gram804_right_eq : splitChild? row27686Orientation.signs box27686_1_gram804_run0 0 0 1 10 (121026957335953) true = box27686_1_gram804_right := by decide +kernel

private def box27686_1_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram804_left.bind (run row27686Orientation.signs 32 0x21656182827186b982a78193967287a152a18741973184a092a08490a98098402130917481939783817380737692967287a14081a0518731503184a092a08490a9803270a94091748193978352738073975391435371705187419541403184a0849043a791749783a073807387a175a1a471a371a271a051))).map Grid.toRows)
private def box27686_1_gram805_run0 : Option (Grid 12) := box27686_1_gram805_run0Rows.map Grid.ofRows
private theorem box27686_1_gram805_run0_eq : (box27686_1_gram804_left.bind (run row27686Orientation.signs 32 0x21656182827186b982a78193967287a152a18741973184a092a08490a98098402130917481939783817380737692967287a14081a0518731503184a092a08490a9803270a94091748193978352738073975391435371705187419541403184a0849043a791749783a073807387a175a1a471a371a271a051)) = box27686_1_gram805_run0 := by decide +kernel

private def box27686_1_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram805_run0.bind (run row27686Orientation.signs 28 0x21656182827186b982a78193967287a152a18741973184a092a08490a98098402130917481939783817380737692967287a14081a0518731))).map Grid.toRows)
private def box27686_1_gram805_run32 : Option (Grid 12) := box27686_1_gram805_run32Rows.map Grid.ofRows
private theorem box27686_1_gram805_run32_eq : (box27686_1_gram805_run0.bind (run row27686Orientation.signs 28 0x21656182827186b982a78193967287a152a18741973184a092a08490a98098402130917481939783817380737692967287a14081a0518731)) = box27686_1_gram805_run32 := by decide +kernel

private theorem box27686_1_gram805_run : box27686_1_gram804_left.bind (run row27686Orientation.signs 60 0x21656182827186b982a78193967287a152a18741973184a092a08490a98098402130917481939783817380737692967287a14081a0518731503184a092a08490a9803270a94091748193978352738073975391435371705187419541403184a0849043a791749783a073807387a175a1a471a371a271a051) = box27686_1_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x21656182827186b982a78193967287a152a18741973184a092a08490a98098402130917481939783817380737692967287a14081a0518731503184a092a08490a9803270a94091748193978352738073975391435371705187419541403184a0849043a791749783a073807387a175a1a471a371a271a051 box27686_1_gram805_run0_eq (box27686_1_gram805_run32_eq)

def box27686_1_gram805 : Tree 12 := .close 60 0x21656182827186b982a78193967287a152a18741973184a092a08490a98098402130917481939783817380737692967287a14081a0518731503184a092a08490a9803270a94091748193978352738073975391435371705187419541403184a0849043a791749783a073807387a175a1a471a371a271a051
private theorem box27686_1_gram805_checked : box27686_1_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram804_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram805_run (by decide +kernel)

private def box27686_1_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram804_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_1_gram806_run0 : Option (Grid 12) := box27686_1_gram806_run0Rows.map Grid.ofRows
private theorem box27686_1_gram806_run0_eq : (box27686_1_gram804_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271)) = box27686_1_gram806_run0 := by decide +kernel

private theorem box27686_1_gram806_run : box27686_1_gram804_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271) = box27686_1_gram806_run0 :=
  box27686_1_gram806_run0_eq

def box27686_1_gram806 : Tree 12 := .close 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_1_gram806_checked : box27686_1_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram804_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram806_run (by decide +kernel)

def box27686_1_gram804 : Tree 12 := .split 15 0x9840849384a0213040313270983084a743a732a7a0738073a37143717031 1 10 (121026957335953) box27686_1_gram805 box27686_1_gram806
private theorem box27686_1_gram804_checked : box27686_1_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram803_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram804_run box27686_1_gram804_left_eq box27686_1_gram804_right_eq box27686_1_gram805_checked box27686_1_gram806_checked

private def box27686_1_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram803_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a5957195415431a621862182a0a980a940984021a761a59783a0738073914387a1a2714031a62184a08490a9802130612043a78493807387a2a37282a1a271403182a0327098308230213032a7a0738073a371437175317031))).map Grid.toRows)
private def box27686_1_gram807_run0 : Option (Grid 12) := box27686_1_gram807_run0Rows.map Grid.ofRows
private theorem box27686_1_gram807_run0_eq : (box27686_1_gram803_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a5957195415431a621862182a0a980a940984021a761a59783a0738073914387a1a2714031a62184a08490a9802130612043a78493807387a2a37282a1a271403182a0327098308230213032a7a0738073a371437175317031)) = box27686_1_gram807_run0 := by decide +kernel

private def box27686_1_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram807_run0.bind (run row27686Orientation.signs 17 0x826186b996b896a561a5957195415431a621862182a0a980a940984021a761a59783))).map Grid.toRows)
private def box27686_1_gram807_run32 : Option (Grid 12) := box27686_1_gram807_run32Rows.map Grid.ofRows
private theorem box27686_1_gram807_run32_eq : (box27686_1_gram807_run0.bind (run row27686Orientation.signs 17 0x826186b996b896a561a5957195415431a621862182a0a980a940984021a761a59783)) = box27686_1_gram807_run32 := by decide +kernel

private theorem box27686_1_gram807_run : box27686_1_gram803_right.bind (run row27686Orientation.signs 49 0x826186b996b896a561a5957195415431a621862182a0a980a940984021a761a59783a0738073914387a1a2714031a62184a08490a9802130612043a78493807387a2a37282a1a271403182a0327098308230213032a7a0738073a371437175317031) = box27686_1_gram807_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x826186b996b896a561a5957195415431a621862182a0a980a940984021a761a59783a0738073914387a1a2714031a62184a08490a9802130612043a78493807387a2a37282a1a271403182a0327098308230213032a7a0738073a371437175317031 box27686_1_gram807_run0_eq (box27686_1_gram807_run32_eq)

def box27686_1_gram807 : Tree 12 := .close 49 0x826186b996b896a561a5957195415431a621862182a0a980a940984021a761a59783a0738073914387a1a2714031a62184a08490a9802130612043a78493807387a2a37282a1a271403182a0327098308230213032a7a0738073a371437175317031
private theorem box27686_1_gram807_checked : box27686_1_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram807_run (by decide +kernel)

def box27686_1_gram803 : Tree 12 := .split 18 0xa2714351a051327092302130607254717051327032a7a273507375a1a471a37187317031 3 7 (119152671401082) box27686_1_gram804 box27686_1_gram807
private theorem box27686_1_gram803_checked : box27686_1_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram802_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram803_run box27686_1_gram803_left_eq box27686_1_gram803_right_eq box27686_1_gram804_checked box27686_1_gram807_checked

private def box27686_1_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram802_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_1_gram808_run0 : Option (Grid 12) := box27686_1_gram808_run0Rows.map Grid.ofRows
private theorem box27686_1_gram808_run0_eq : (box27686_1_gram802_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_1_gram808_run0 := by decide +kernel

private theorem box27686_1_gram808_run : box27686_1_gram802_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_1_gram808_run0 :=
  box27686_1_gram808_run0_eq

def box27686_1_gram808 : Tree 12 := .close 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_1_gram808_checked : box27686_1_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram802_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram808_run (by decide +kernel)

def box27686_1_gram802 : Tree 12 := .split 0 0x0 1 7 (-33295872662927) box27686_1_gram803 box27686_1_gram808
private theorem box27686_1_gram802_checked : box27686_1_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram801_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram802_run box27686_1_gram802_left_eq box27686_1_gram802_right_eq box27686_1_gram803_checked box27686_1_gram808_checked

private def box27686_1_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram801_right.bind (run row27686Orientation.signs 11 0x32a7a35153412130321043a7213032a7a27354a1a351))).map Grid.toRows)
private def box27686_1_gram809_run0 : Option (Grid 12) := box27686_1_gram809_run0Rows.map Grid.ofRows
private theorem box27686_1_gram809_run0_eq : (box27686_1_gram801_right.bind (run row27686Orientation.signs 11 0x32a7a35153412130321043a7213032a7a27354a1a351)) = box27686_1_gram809_run0 := by decide +kernel

private theorem box27686_1_gram809_run : box27686_1_gram801_right.bind (run row27686Orientation.signs 11 0x32a7a35153412130321043a7213032a7a27354a1a351) = box27686_1_gram809_run0 :=
  box27686_1_gram809_run0_eq

private def box27686_1_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram809_run0 0 0 1 7 (-33295872662927) false).map Grid.toRows)
private def box27686_1_gram809_left : Option (Grid 12) := box27686_1_gram809_leftRows.map Grid.ofRows
private theorem box27686_1_gram809_left_eq : splitChild? row27686Orientation.signs box27686_1_gram809_run0 0 0 1 7 (-33295872662927) false = box27686_1_gram809_left := by decide +kernel

private def box27686_1_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram809_run0 0 0 1 7 (-33295872662927) true).map Grid.toRows)
private def box27686_1_gram809_right : Option (Grid 12) := box27686_1_gram809_rightRows.map Grid.ofRows
private theorem box27686_1_gram809_right_eq : splitChild? row27686Orientation.signs box27686_1_gram809_run0 0 0 1 7 (-33295872662927) true = box27686_1_gram809_right := by decide +kernel

private def box27686_1_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram809_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_1_gram810_run0 : Option (Grid 12) := box27686_1_gram810_run0Rows.map Grid.ofRows
private theorem box27686_1_gram810_run0_eq : (box27686_1_gram809_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210)) = box27686_1_gram810_run0 := by decide +kernel

private theorem box27686_1_gram810_run : box27686_1_gram809_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210) = box27686_1_gram810_run0 :=
  box27686_1_gram810_run0_eq

def box27686_1_gram810 : Tree 12 := .close 11 0x10a3a372a2712130321032a721a7a371a27121303210
private theorem box27686_1_gram810_checked : box27686_1_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram809_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram810_run (by decide +kernel)

private def box27686_1_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram809_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_1_gram811_run0 : Option (Grid 12) := box27686_1_gram811_run0Rows.map Grid.ofRows
private theorem box27686_1_gram811_run0_eq : (box27686_1_gram809_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_1_gram811_run0 := by decide +kernel

private theorem box27686_1_gram811_run : box27686_1_gram809_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_1_gram811_run0 :=
  box27686_1_gram811_run0_eq

def box27686_1_gram811 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_1_gram811_checked : box27686_1_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram809_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram811_run (by decide +kernel)

def box27686_1_gram809 : Tree 12 := .split 11 0x32a7a35153412130321043a7213032a7a27354a1a351 1 7 (-33295872662927) box27686_1_gram810 box27686_1_gram811
private theorem box27686_1_gram809_checked : box27686_1_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram801_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram809_run box27686_1_gram809_left_eq box27686_1_gram809_right_eq box27686_1_gram810_checked box27686_1_gram811_checked

def box27686_1_gram801 : Tree 12 := .split 0 0x0 1 10 (132902723294452) box27686_1_gram802 box27686_1_gram809
private theorem box27686_1_gram801_checked : box27686_1_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram800_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram801_run box27686_1_gram801_left_eq box27686_1_gram801_right_eq box27686_1_gram802_checked box27686_1_gram809_checked

private def box27686_1_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram800_right.bind (run row27686Orientation.signs 19 0x321054312130321043a7a372a271a451543121303210a273213032108273213032a743718731))).map Grid.toRows)
private def box27686_1_gram812_run0 : Option (Grid 12) := box27686_1_gram812_run0Rows.map Grid.ofRows
private theorem box27686_1_gram812_run0_eq : (box27686_1_gram800_right.bind (run row27686Orientation.signs 19 0x321054312130321043a7a372a271a451543121303210a273213032108273213032a743718731)) = box27686_1_gram812_run0 := by decide +kernel

private theorem box27686_1_gram812_run : box27686_1_gram800_right.bind (run row27686Orientation.signs 19 0x321054312130321043a7a372a271a451543121303210a273213032108273213032a743718731) = box27686_1_gram812_run0 :=
  box27686_1_gram812_run0_eq

private def box27686_1_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram812_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram812_left : Option (Grid 12) := box27686_1_gram812_leftRows.map Grid.ofRows
private theorem box27686_1_gram812_left_eq : splitChild? row27686Orientation.signs box27686_1_gram812_run0 0 0 1 10 (132902723294452) false = box27686_1_gram812_left := by decide +kernel

private def box27686_1_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram812_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram812_right : Option (Grid 12) := box27686_1_gram812_rightRows.map Grid.ofRows
private theorem box27686_1_gram812_right_eq : splitChild? row27686Orientation.signs box27686_1_gram812_run0 0 0 1 10 (132902723294452) true = box27686_1_gram812_right := by decide +kernel

private def box27686_1_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram812_left.bind (run row27686Orientation.signs 32 0x862182302130321086b996b832a798b661a596759753827195415431a62186217621a321532198a0a980a940983082302130321043a732a761a58073914370a2a372a032703287a182a152a1a271a4514051a94154315031a621a32153212130321043a732a787a2a372615282a152a1a2718271a4515231a32182302130321032a7a271a3212130321032a7a271a051a321213032a7504375a154a1a271a321))).map Grid.toRows)
private def box27686_1_gram813_run0 : Option (Grid 12) := box27686_1_gram813_run0Rows.map Grid.ofRows
private theorem box27686_1_gram813_run0_eq : (box27686_1_gram812_left.bind (run row27686Orientation.signs 32 0x862182302130321086b996b832a798b661a596759753827195415431a62186217621a321532198a0a980a940983082302130321043a732a761a58073914370a2a372a032703287a182a152a1a271a4514051a94154315031a621a32153212130321043a732a787a2a372615282a152a1a2718271a4515231a32182302130321032a7a271a3212130321032a7a271a051a321213032a7504375a154a1a271a321)) = box27686_1_gram813_run0 := by decide +kernel

private def box27686_1_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram813_run0.bind (run row27686Orientation.signs 32 0x862182302130321086b996b832a798b661a596759753827195415431a62186217621a321532198a0a980a940983082302130321043a732a761a58073914370a2a372a032703287a182a152a1a271a4514051a94154315031a621a32153212130))).map Grid.toRows)
private def box27686_1_gram813_run32 : Option (Grid 12) := box27686_1_gram813_run32Rows.map Grid.ofRows
private theorem box27686_1_gram813_run32_eq : (box27686_1_gram813_run0.bind (run row27686Orientation.signs 32 0x862182302130321086b996b832a798b661a596759753827195415431a62186217621a321532198a0a980a940983082302130321043a732a761a58073914370a2a372a032703287a182a152a1a271a4514051a94154315031a621a32153212130)) = box27686_1_gram813_run32 := by decide +kernel

private def box27686_1_gram813_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram813_run32.bind (run row27686Orientation.signs 16 0x862182302130321086b996b832a798b661a596759753827195415431a6218621))).map Grid.toRows)
private def box27686_1_gram813_run64 : Option (Grid 12) := box27686_1_gram813_run64Rows.map Grid.ofRows
private theorem box27686_1_gram813_run64_eq : (box27686_1_gram813_run32.bind (run row27686Orientation.signs 16 0x862182302130321086b996b832a798b661a596759753827195415431a6218621)) = box27686_1_gram813_run64 := by decide +kernel

private theorem box27686_1_gram813_run : box27686_1_gram812_left.bind (run row27686Orientation.signs 80 0x862182302130321086b996b832a798b661a596759753827195415431a62186217621a321532198a0a980a940983082302130321043a732a761a58073914370a2a372a032703287a182a152a1a271a4514051a94154315031a621a32153212130321043a732a787a2a372615282a152a1a2718271a4515231a32182302130321032a7a271a3212130321032a7a271a051a321213032a7504375a154a1a271a321) = box27686_1_gram813_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x862182302130321086b996b832a798b661a596759753827195415431a62186217621a321532198a0a980a940983082302130321043a732a761a58073914370a2a372a032703287a182a152a1a271a4514051a94154315031a621a32153212130321043a732a787a2a372615282a152a1a2718271a4515231a32182302130321032a7a271a3212130321032a7a271a051a321213032a7504375a154a1a271a321 box27686_1_gram813_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x862182302130321086b996b832a798b661a596759753827195415431a62186217621a321532198a0a980a940983082302130321043a732a761a58073914370a2a372a032703287a182a152a1a271a4514051a94154315031a621a32153212130 box27686_1_gram813_run32_eq (box27686_1_gram813_run64_eq))

def box27686_1_gram813 : Tree 12 := .close 80 0x862182302130321086b996b832a798b661a596759753827195415431a62186217621a321532198a0a980a940983082302130321043a732a761a58073914370a2a372a032703287a182a152a1a271a4514051a94154315031a621a32153212130321043a732a787a2a372615282a152a1a2718271a4515231a32182302130321032a7a271a3212130321032a7a271a051a321213032a7504375a154a1a271a321
private theorem box27686_1_gram813_checked : box27686_1_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram812_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram813_run (by decide +kernel)

private def box27686_1_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram812_right.bind (run row27686Orientation.signs 9 0xa251a2415231a421213042a732a7a451a351))).map Grid.toRows)
private def box27686_1_gram814_run0 : Option (Grid 12) := box27686_1_gram814_run0Rows.map Grid.ofRows
private theorem box27686_1_gram814_run0_eq : (box27686_1_gram812_right.bind (run row27686Orientation.signs 9 0xa251a2415231a421213042a732a7a451a351)) = box27686_1_gram814_run0 := by decide +kernel

private theorem box27686_1_gram814_run : box27686_1_gram812_right.bind (run row27686Orientation.signs 9 0xa251a2415231a421213042a732a7a451a351) = box27686_1_gram814_run0 :=
  box27686_1_gram814_run0_eq

def box27686_1_gram814 : Tree 12 := .close 9 0xa251a2415231a421213042a732a7a451a351
private theorem box27686_1_gram814_checked : box27686_1_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram812_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram814_run (by decide +kernel)

def box27686_1_gram812 : Tree 12 := .split 19 0x321054312130321043a7a372a271a451543121303210a273213032108273213032a743718731 1 10 (132902723294452) box27686_1_gram813 box27686_1_gram814
private theorem box27686_1_gram812_checked : box27686_1_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram800_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram812_run box27686_1_gram812_left_eq box27686_1_gram812_right_eq box27686_1_gram813_checked box27686_1_gram814_checked

def box27686_1_gram800 : Tree 12 := .split 0 0x0 3 7 (131296192493134) box27686_1_gram801 box27686_1_gram812
private theorem box27686_1_gram800_checked : box27686_1_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram792_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram800_run box27686_1_gram800_left_eq box27686_1_gram800_right_eq box27686_1_gram801_checked box27686_1_gram812_checked

def box27686_1_gram792 : Tree 12 := .split 0 0x0 1 7 (-52446681616391) box27686_1_gram793 box27686_1_gram800
private theorem box27686_1_gram792_checked : box27686_1_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram791_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram792_run box27686_1_gram792_left_eq box27686_1_gram792_right_eq box27686_1_gram793_checked box27686_1_gram800_checked

private def box27686_1_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram791_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_1_gram815_run0 : Option (Grid 12) := box27686_1_gram815_run0Rows.map Grid.ofRows
private theorem box27686_1_gram815_run0_eq : (box27686_1_gram791_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_1_gram815_run0 := by decide +kernel

private theorem box27686_1_gram815_run : box27686_1_gram791_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_1_gram815_run0 :=
  box27686_1_gram815_run0_eq

def box27686_1_gram815 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_1_gram815_checked : box27686_1_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram791_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram815_run (by decide +kernel)

def box27686_1_gram791 : Tree 12 := .split 0 0x0 1 10 (156654255211450) box27686_1_gram792 box27686_1_gram815
private theorem box27686_1_gram791_checked : box27686_1_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram791_run box27686_1_gram791_left_eq box27686_1_gram791_right_eq box27686_1_gram792_checked box27686_1_gram815_checked

private def box27686_1_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram790_right.bind (run row27686Orientation.signs 3 0x703171a57531))).map Grid.toRows)
private def box27686_1_gram816_run0 : Option (Grid 12) := box27686_1_gram816_run0Rows.map Grid.ofRows
private theorem box27686_1_gram816_run0_eq : (box27686_1_gram790_right.bind (run row27686Orientation.signs 3 0x703171a57531)) = box27686_1_gram816_run0 := by decide +kernel

private theorem box27686_1_gram816_run : box27686_1_gram790_right.bind (run row27686Orientation.signs 3 0x703171a57531) = box27686_1_gram816_run0 :=
  box27686_1_gram816_run0_eq

def box27686_1_gram816 : Tree 12 := .close 3 0x703171a57531
private theorem box27686_1_gram816_checked : box27686_1_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram790_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram816_run (by decide +kernel)

def box27686_1_gram790 : Tree 12 := .split 0 0x0 3 7 (155583234677238) box27686_1_gram791 box27686_1_gram816
private theorem box27686_1_gram790_checked : box27686_1_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram788_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram790_run box27686_1_gram790_left_eq box27686_1_gram790_right_eq box27686_1_gram791_checked box27686_1_gram816_checked

def box27686_1_gram788 : Tree 12 := .split 1 0xa351 1 7 (-90748299523320) box27686_1_gram789 box27686_1_gram790
theorem box27686_1_gram788_checked : box27686_1_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram736_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram788_run box27686_1_gram788_left_eq box27686_1_gram788_right_eq box27686_1_gram789_checked box27686_1_gram790_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
