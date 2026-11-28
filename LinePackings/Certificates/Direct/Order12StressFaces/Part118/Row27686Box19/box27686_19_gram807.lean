module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram807_run : box27686_19_gram806_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram806_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram806_left

private def box27686_19_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram806_left 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram807_left : Option (Grid 12) := box27686_19_gram807_leftRows.map Grid.ofRows
private theorem box27686_19_gram807_left_eq : splitChild? row27686Orientation.signs box27686_19_gram806_left 0 0 1 10 (69766550867536) false = box27686_19_gram807_left := by decide +kernel

private def box27686_19_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram806_left 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram807_right : Option (Grid 12) := box27686_19_gram807_rightRows.map Grid.ofRows
private theorem box27686_19_gram807_right_eq : splitChild? row27686Orientation.signs box27686_19_gram806_left 0 0 1 10 (69766550867536) true = box27686_19_gram807_right := by decide +kernel

private theorem box27686_19_gram808_run : box27686_19_gram807_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram807_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram807_left

private def box27686_19_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram807_left 0 0 3 7 (88537680917979) false).map Grid.toRows)
private def box27686_19_gram808_left : Option (Grid 12) := box27686_19_gram808_leftRows.map Grid.ofRows
private theorem box27686_19_gram808_left_eq : splitChild? row27686Orientation.signs box27686_19_gram807_left 0 0 3 7 (88537680917979) false = box27686_19_gram808_left := by decide +kernel

private def box27686_19_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram807_left 0 0 3 7 (88537680917979) true).map Grid.toRows)
private def box27686_19_gram808_right : Option (Grid 12) := box27686_19_gram808_rightRows.map Grid.ofRows
private theorem box27686_19_gram808_right_eq : splitChild? row27686Orientation.signs box27686_19_gram807_left 0 0 3 7 (88537680917979) true = box27686_19_gram808_right := by decide +kernel

private theorem box27686_19_gram809_run : box27686_19_gram808_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram808_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram808_left

private def box27686_19_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram808_left 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram809_left : Option (Grid 12) := box27686_19_gram809_leftRows.map Grid.ofRows
private theorem box27686_19_gram809_left_eq : splitChild? row27686Orientation.signs box27686_19_gram808_left 0 0 1 7 (-92719166090921) false = box27686_19_gram809_left := by decide +kernel

private def box27686_19_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram808_left 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram809_right : Option (Grid 12) := box27686_19_gram809_rightRows.map Grid.ofRows
private theorem box27686_19_gram809_right_eq : splitChild? row27686Orientation.signs box27686_19_gram808_left 0 0 1 7 (-92719166090921) true = box27686_19_gram809_right := by decide +kernel

private def box27686_19_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram809_left.bind (run row27686Orientation.signs 17 0x213032102130321021303210827321303210a2519230823021303210217332718731))).map Grid.toRows)
private def box27686_19_gram810_run0 : Option (Grid 12) := box27686_19_gram810_run0Rows.map Grid.ofRows
private theorem box27686_19_gram810_run0_eq : (box27686_19_gram809_left.bind (run row27686Orientation.signs 17 0x213032102130321021303210827321303210a2519230823021303210217332718731)) = box27686_19_gram810_run0 := by decide +kernel

private theorem box27686_19_gram810_run : box27686_19_gram809_left.bind (run row27686Orientation.signs 17 0x213032102130321021303210827321303210a2519230823021303210217332718731) = box27686_19_gram810_run0 :=
  box27686_19_gram810_run0_eq

private def box27686_19_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram810_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram810_left : Option (Grid 12) := box27686_19_gram810_leftRows.map Grid.ofRows
private theorem box27686_19_gram810_left_eq : splitChild? row27686Orientation.signs box27686_19_gram810_run0 0 0 1 10 (46813935644152) false = box27686_19_gram810_left := by decide +kernel

private def box27686_19_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram810_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram810_right : Option (Grid 12) := box27686_19_gram810_rightRows.map Grid.ofRows
private theorem box27686_19_gram810_right_eq : splitChild? row27686Orientation.signs box27686_19_gram810_run0 0 0 1 10 (46813935644152) true = box27686_19_gram810_right := by decide +kernel

private def box27686_19_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram810_left.bind (run row27686Orientation.signs 7 0xa1877183817387a1872182a1a271))).map Grid.toRows)
private def box27686_19_gram811_run0 : Option (Grid 12) := box27686_19_gram811_run0Rows.map Grid.ofRows
private theorem box27686_19_gram811_run0_eq : (box27686_19_gram810_left.bind (run row27686Orientation.signs 7 0xa1877183817387a1872182a1a271)) = box27686_19_gram811_run0 := by decide +kernel

private theorem box27686_19_gram811_run : box27686_19_gram810_left.bind (run row27686Orientation.signs 7 0xa1877183817387a1872182a1a271) = box27686_19_gram811_run0 :=
  box27686_19_gram811_run0_eq

def box27686_19_gram811 : Tree 12 := .close 7 0xa1877183817387a1872182a1a271
private theorem box27686_19_gram811_checked : box27686_19_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram810_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram811_run (by decide +kernel)

private def box27686_19_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram810_right.bind (run row27686Orientation.signs 5 0x4351a32154a1a471a271))).map Grid.toRows)
private def box27686_19_gram812_run0 : Option (Grid 12) := box27686_19_gram812_run0Rows.map Grid.ofRows
private theorem box27686_19_gram812_run0_eq : (box27686_19_gram810_right.bind (run row27686Orientation.signs 5 0x4351a32154a1a471a271)) = box27686_19_gram812_run0 := by decide +kernel

private theorem box27686_19_gram812_run : box27686_19_gram810_right.bind (run row27686Orientation.signs 5 0x4351a32154a1a471a271) = box27686_19_gram812_run0 :=
  box27686_19_gram812_run0_eq

private def box27686_19_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram812_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram812_left : Option (Grid 12) := box27686_19_gram812_leftRows.map Grid.ofRows
private theorem box27686_19_gram812_left_eq : splitChild? row27686Orientation.signs box27686_19_gram812_run0 0 0 3 7 (76643224788993) false = box27686_19_gram812_left := by decide +kernel

private def box27686_19_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram812_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram812_right : Option (Grid 12) := box27686_19_gram812_rightRows.map Grid.ofRows
private theorem box27686_19_gram812_right_eq : splitChild? row27686Orientation.signs box27686_19_gram812_run0 0 0 3 7 (76643224788993) true = box27686_19_gram812_right := by decide +kernel

private def box27686_19_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram812_left.bind (run row27686Orientation.signs 3 0x923182739173))).map Grid.toRows)
private def box27686_19_gram813_run0 : Option (Grid 12) := box27686_19_gram813_run0Rows.map Grid.ofRows
private theorem box27686_19_gram813_run0_eq : (box27686_19_gram812_left.bind (run row27686Orientation.signs 3 0x923182739173)) = box27686_19_gram813_run0 := by decide +kernel

private theorem box27686_19_gram813_run : box27686_19_gram812_left.bind (run row27686Orientation.signs 3 0x923182739173) = box27686_19_gram813_run0 :=
  box27686_19_gram813_run0_eq

private def box27686_19_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram813_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram813_left : Option (Grid 12) := box27686_19_gram813_leftRows.map Grid.ofRows
private theorem box27686_19_gram813_left_eq : splitChild? row27686Orientation.signs box27686_19_gram813_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram813_left := by decide +kernel

private def box27686_19_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram813_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram813_right : Option (Grid 12) := box27686_19_gram813_rightRows.map Grid.ofRows
private theorem box27686_19_gram813_right_eq : splitChild? row27686Orientation.signs box27686_19_gram813_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram813_right := by decide +kernel

private def box27686_19_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram813_left.bind (run row27686Orientation.signs 19 0x10a881a780a4a0848493a083a073807398328732843282a1a471a3714371a271327187317031))).map Grid.toRows)
private def box27686_19_gram814_run0 : Option (Grid 12) := box27686_19_gram814_run0Rows.map Grid.ofRows
private theorem box27686_19_gram814_run0_eq : (box27686_19_gram813_left.bind (run row27686Orientation.signs 19 0x10a881a780a4a0848493a083a073807398328732843282a1a471a3714371a271327187317031)) = box27686_19_gram814_run0 := by decide +kernel

private theorem box27686_19_gram814_run : box27686_19_gram813_left.bind (run row27686Orientation.signs 19 0x10a881a780a4a0848493a083a073807398328732843282a1a471a3714371a271327187317031) = box27686_19_gram814_run0 :=
  box27686_19_gram814_run0_eq

def box27686_19_gram814 : Tree 12 := .close 19 0x10a881a780a4a0848493a083a073807398328732843282a1a471a3714371a271327187317031
private theorem box27686_19_gram814_checked : box27686_19_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram813_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram814_run (by decide +kernel)

private def box27686_19_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram813_right.bind (run row27686Orientation.signs 19 0x30414031431040a884a787a38493a083a07380739832873282a1a471a3714371a27187317031))).map Grid.toRows)
private def box27686_19_gram815_run0 : Option (Grid 12) := box27686_19_gram815_run0Rows.map Grid.ofRows
private theorem box27686_19_gram815_run0_eq : (box27686_19_gram813_right.bind (run row27686Orientation.signs 19 0x30414031431040a884a787a38493a083a07380739832873282a1a471a3714371a27187317031)) = box27686_19_gram815_run0 := by decide +kernel

private theorem box27686_19_gram815_run : box27686_19_gram813_right.bind (run row27686Orientation.signs 19 0x30414031431040a884a787a38493a083a07380739832873282a1a471a3714371a27187317031) = box27686_19_gram815_run0 :=
  box27686_19_gram815_run0_eq

def box27686_19_gram815 : Tree 12 := .close 19 0x30414031431040a884a787a38493a083a07380739832873282a1a471a3714371a27187317031
private theorem box27686_19_gram815_checked : box27686_19_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram813_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram815_run (by decide +kernel)

def box27686_19_gram813 : Tree 12 := .split 3 0x923182739173 1 7 (-104195473702613) box27686_19_gram814 box27686_19_gram815
private theorem box27686_19_gram813_checked : box27686_19_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram812_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram813_run box27686_19_gram813_left_eq box27686_19_gram813_right_eq box27686_19_gram814_checked box27686_19_gram815_checked

private def box27686_19_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram812_right.bind (run row27686Orientation.signs 18 0xa1949174a983978387a2a372983282a1a281a271a94192318230213082739173a3713271))).map Grid.toRows)
private def box27686_19_gram816_run0 : Option (Grid 12) := box27686_19_gram816_run0Rows.map Grid.ofRows
private theorem box27686_19_gram816_run0_eq : (box27686_19_gram812_right.bind (run row27686Orientation.signs 18 0xa1949174a983978387a2a372983282a1a281a271a94192318230213082739173a3713271)) = box27686_19_gram816_run0 := by decide +kernel

private theorem box27686_19_gram816_run : box27686_19_gram812_right.bind (run row27686Orientation.signs 18 0xa1949174a983978387a2a372983282a1a281a271a94192318230213082739173a3713271) = box27686_19_gram816_run0 :=
  box27686_19_gram816_run0_eq

def box27686_19_gram816 : Tree 12 := .close 18 0xa1949174a983978387a2a372983282a1a281a271a94192318230213082739173a3713271
private theorem box27686_19_gram816_checked : box27686_19_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram812_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram816_run (by decide +kernel)

def box27686_19_gram812 : Tree 12 := .split 5 0x4351a32154a1a471a271 3 7 (76643224788993) box27686_19_gram813 box27686_19_gram816
private theorem box27686_19_gram812_checked : box27686_19_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram810_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram812_run box27686_19_gram812_left_eq box27686_19_gram812_right_eq box27686_19_gram813_checked box27686_19_gram816_checked

def box27686_19_gram810 : Tree 12 := .split 17 0x213032102130321021303210827321303210a2519230823021303210217332718731 1 10 (46813935644152) box27686_19_gram811 box27686_19_gram812
private theorem box27686_19_gram810_checked : box27686_19_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram809_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram810_run box27686_19_gram810_left_eq box27686_19_gram810_right_eq box27686_19_gram811_checked box27686_19_gram812_checked

private def box27686_19_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram809_right.bind (run row27686Orientation.signs 4 0xa471847143717031))).map Grid.toRows)
private def box27686_19_gram817_run0 : Option (Grid 12) := box27686_19_gram817_run0Rows.map Grid.ofRows
private theorem box27686_19_gram817_run0_eq : (box27686_19_gram809_right.bind (run row27686Orientation.signs 4 0xa471847143717031)) = box27686_19_gram817_run0 := by decide +kernel

private theorem box27686_19_gram817_run : box27686_19_gram809_right.bind (run row27686Orientation.signs 4 0xa471847143717031) = box27686_19_gram817_run0 :=
  box27686_19_gram817_run0_eq

private def box27686_19_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram817_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram817_left : Option (Grid 12) := box27686_19_gram817_leftRows.map Grid.ofRows
private theorem box27686_19_gram817_left_eq : splitChild? row27686Orientation.signs box27686_19_gram817_run0 0 0 1 10 (46813935644152) false = box27686_19_gram817_left := by decide +kernel

private def box27686_19_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram817_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram817_right : Option (Grid 12) := box27686_19_gram817_rightRows.map Grid.ofRows
private theorem box27686_19_gram817_right_eq : splitChild? row27686Orientation.signs box27686_19_gram817_run0 0 0 1 10 (46813935644152) true = box27686_19_gram817_right := by decide +kernel

private def box27686_19_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram817_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_19_gram818_run0 : Option (Grid 12) := box27686_19_gram818_run0Rows.map Grid.ofRows
private theorem box27686_19_gram818_run0_eq : (box27686_19_gram817_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_19_gram818_run0 := by decide +kernel

private theorem box27686_19_gram818_run : box27686_19_gram817_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_19_gram818_run0 :=
  box27686_19_gram818_run0_eq

def box27686_19_gram818 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_19_gram818_checked : box27686_19_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram817_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram818_run (by decide +kernel)

private def box27686_19_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram817_right.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_19_gram819_run0 : Option (Grid 12) := box27686_19_gram819_run0Rows.map Grid.ofRows
private theorem box27686_19_gram819_run0_eq : (box27686_19_gram817_right.bind (run row27686Orientation.signs 1 0xa341)) = box27686_19_gram819_run0 := by decide +kernel

private theorem box27686_19_gram819_run : box27686_19_gram817_right.bind (run row27686Orientation.signs 1 0xa341) = box27686_19_gram819_run0 :=
  box27686_19_gram819_run0_eq

private def box27686_19_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram819_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram819_left : Option (Grid 12) := box27686_19_gram819_leftRows.map Grid.ofRows
private theorem box27686_19_gram819_left_eq : splitChild? row27686Orientation.signs box27686_19_gram819_run0 0 0 3 7 (76643224788993) false = box27686_19_gram819_left := by decide +kernel

private def box27686_19_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram819_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram819_right : Option (Grid 12) := box27686_19_gram819_rightRows.map Grid.ofRows
private theorem box27686_19_gram819_right_eq : splitChild? row27686Orientation.signs box27686_19_gram819_run0 0 0 3 7 (76643224788993) true = box27686_19_gram819_right := by decide +kernel

private def box27686_19_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram819_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_19_gram820_run0 : Option (Grid 12) := box27686_19_gram820_run0Rows.map Grid.ofRows
private theorem box27686_19_gram820_run0_eq : (box27686_19_gram819_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_19_gram820_run0 := by decide +kernel

private theorem box27686_19_gram820_run : box27686_19_gram819_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_19_gram820_run0 :=
  box27686_19_gram820_run0_eq

def box27686_19_gram820 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_19_gram820_checked : box27686_19_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram819_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram820_run (by decide +kernel)

private def box27686_19_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram819_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_19_gram821_run0 : Option (Grid 12) := box27686_19_gram821_run0Rows.map Grid.ofRows
private theorem box27686_19_gram821_run0_eq : (box27686_19_gram819_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_19_gram821_run0 := by decide +kernel

private theorem box27686_19_gram821_run : box27686_19_gram819_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_19_gram821_run0 :=
  box27686_19_gram821_run0_eq

def box27686_19_gram821 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_19_gram821_checked : box27686_19_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram819_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram821_run (by decide +kernel)

def box27686_19_gram819 : Tree 12 := .split 1 0xa341 3 7 (76643224788993) box27686_19_gram820 box27686_19_gram821
private theorem box27686_19_gram819_checked : box27686_19_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram817_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram819_run box27686_19_gram819_left_eq box27686_19_gram819_right_eq box27686_19_gram820_checked box27686_19_gram821_checked

def box27686_19_gram817 : Tree 12 := .split 4 0xa471847143717031 1 10 (46813935644152) box27686_19_gram818 box27686_19_gram819
private theorem box27686_19_gram817_checked : box27686_19_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram809_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram817_run box27686_19_gram817_left_eq box27686_19_gram817_right_eq box27686_19_gram818_checked box27686_19_gram819_checked

def box27686_19_gram809 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram810 box27686_19_gram817
private theorem box27686_19_gram809_checked : box27686_19_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram808_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram809_run box27686_19_gram809_left_eq box27686_19_gram809_right_eq box27686_19_gram810_checked box27686_19_gram817_checked

private def box27686_19_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram808_right.bind (run row27686Orientation.signs 12 0x82a1a27182732130321021303210a2512130321021303271))).map Grid.toRows)
private def box27686_19_gram822_run0 : Option (Grid 12) := box27686_19_gram822_run0Rows.map Grid.ofRows
private theorem box27686_19_gram822_run0_eq : (box27686_19_gram808_right.bind (run row27686Orientation.signs 12 0x82a1a27182732130321021303210a2512130321021303271)) = box27686_19_gram822_run0 := by decide +kernel

private theorem box27686_19_gram822_run : box27686_19_gram808_right.bind (run row27686Orientation.signs 12 0x82a1a27182732130321021303210a2512130321021303271) = box27686_19_gram822_run0 :=
  box27686_19_gram822_run0_eq

private def box27686_19_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram822_run0 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram822_left : Option (Grid 12) := box27686_19_gram822_leftRows.map Grid.ofRows
private theorem box27686_19_gram822_left_eq : splitChild? row27686Orientation.signs box27686_19_gram822_run0 0 0 1 7 (-92719166090921) false = box27686_19_gram822_left := by decide +kernel

private def box27686_19_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram822_run0 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram822_right : Option (Grid 12) := box27686_19_gram822_rightRows.map Grid.ofRows
private theorem box27686_19_gram822_right_eq : splitChild? row27686Orientation.signs box27686_19_gram822_run0 0 0 1 7 (-92719166090921) true = box27686_19_gram822_right := by decide +kernel

private def box27686_19_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram822_left.bind (run row27686Orientation.signs 3 0x87a187318721))).map Grid.toRows)
private def box27686_19_gram823_run0 : Option (Grid 12) := box27686_19_gram823_run0Rows.map Grid.ofRows
private theorem box27686_19_gram823_run0_eq : (box27686_19_gram822_left.bind (run row27686Orientation.signs 3 0x87a187318721)) = box27686_19_gram823_run0 := by decide +kernel

private theorem box27686_19_gram823_run : box27686_19_gram822_left.bind (run row27686Orientation.signs 3 0x87a187318721) = box27686_19_gram823_run0 :=
  box27686_19_gram823_run0_eq

def box27686_19_gram823 : Tree 12 := .close 3 0x87a187318721
private theorem box27686_19_gram823_checked : box27686_19_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram822_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram823_run (by decide +kernel)

private def box27686_19_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram822_right.bind (run row27686Orientation.signs 4 0x71a887a187318721))).map Grid.toRows)
private def box27686_19_gram824_run0 : Option (Grid 12) := box27686_19_gram824_run0Rows.map Grid.ofRows
private theorem box27686_19_gram824_run0_eq : (box27686_19_gram822_right.bind (run row27686Orientation.signs 4 0x71a887a187318721)) = box27686_19_gram824_run0 := by decide +kernel

private theorem box27686_19_gram824_run : box27686_19_gram822_right.bind (run row27686Orientation.signs 4 0x71a887a187318721) = box27686_19_gram824_run0 :=
  box27686_19_gram824_run0_eq

def box27686_19_gram824 : Tree 12 := .close 4 0x71a887a187318721
private theorem box27686_19_gram824_checked : box27686_19_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram822_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram824_run (by decide +kernel)

def box27686_19_gram822 : Tree 12 := .split 12 0x82a1a27182732130321021303210a2512130321021303271 1 7 (-92719166090921) box27686_19_gram823 box27686_19_gram824
private theorem box27686_19_gram822_checked : box27686_19_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram808_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram822_run box27686_19_gram822_left_eq box27686_19_gram822_right_eq box27686_19_gram823_checked box27686_19_gram824_checked

def box27686_19_gram808 : Tree 12 := .split 0 0x0 3 7 (88537680917979) box27686_19_gram809 box27686_19_gram822
private theorem box27686_19_gram808_checked : box27686_19_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram807_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram808_run box27686_19_gram808_left_eq box27686_19_gram808_right_eq box27686_19_gram809_checked box27686_19_gram822_checked

private theorem box27686_19_gram825_run : box27686_19_gram807_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram807_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram807_right

private def box27686_19_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram807_right 0 0 3 7 (88537680917979) false).map Grid.toRows)
private def box27686_19_gram825_left : Option (Grid 12) := box27686_19_gram825_leftRows.map Grid.ofRows
private theorem box27686_19_gram825_left_eq : splitChild? row27686Orientation.signs box27686_19_gram807_right 0 0 3 7 (88537680917979) false = box27686_19_gram825_left := by decide +kernel

private def box27686_19_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram807_right 0 0 3 7 (88537680917979) true).map Grid.toRows)
private def box27686_19_gram825_right : Option (Grid 12) := box27686_19_gram825_rightRows.map Grid.ofRows
private theorem box27686_19_gram825_right_eq : splitChild? row27686Orientation.signs box27686_19_gram807_right 0 0 3 7 (88537680917979) true = box27686_19_gram825_right := by decide +kernel

private theorem box27686_19_gram826_run : box27686_19_gram825_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram825_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram825_left

private def box27686_19_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram825_left 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram826_left : Option (Grid 12) := box27686_19_gram826_leftRows.map Grid.ofRows
private theorem box27686_19_gram826_left_eq : splitChild? row27686Orientation.signs box27686_19_gram825_left 0 0 1 7 (-92719166090921) false = box27686_19_gram826_left := by decide +kernel

private def box27686_19_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram825_left 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram826_right : Option (Grid 12) := box27686_19_gram826_rightRows.map Grid.ofRows
private theorem box27686_19_gram826_right_eq : splitChild? row27686Orientation.signs box27686_19_gram825_left 0 0 1 7 (-92719166090921) true = box27686_19_gram826_right := by decide +kernel

private def box27686_19_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram826_left.bind (run row27686Orientation.signs 3 0xa47143717031))).map Grid.toRows)
private def box27686_19_gram827_run0 : Option (Grid 12) := box27686_19_gram827_run0Rows.map Grid.ofRows
private theorem box27686_19_gram827_run0_eq : (box27686_19_gram826_left.bind (run row27686Orientation.signs 3 0xa47143717031)) = box27686_19_gram827_run0 := by decide +kernel

private theorem box27686_19_gram827_run : box27686_19_gram826_left.bind (run row27686Orientation.signs 3 0xa47143717031) = box27686_19_gram827_run0 :=
  box27686_19_gram827_run0_eq

private def box27686_19_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram827_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram827_left : Option (Grid 12) := box27686_19_gram827_leftRows.map Grid.ofRows
private theorem box27686_19_gram827_left_eq : splitChild? row27686Orientation.signs box27686_19_gram827_run0 0 0 1 10 (92719166090920) false = box27686_19_gram827_left := by decide +kernel

private def box27686_19_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram827_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram827_right : Option (Grid 12) := box27686_19_gram827_rightRows.map Grid.ofRows
private theorem box27686_19_gram827_right_eq : splitChild? row27686Orientation.signs box27686_19_gram827_run0 0 0 1 10 (92719166090920) true = box27686_19_gram827_right := by decide +kernel

private def box27686_19_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram827_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471))).map Grid.toRows)
private def box27686_19_gram828_run0 : Option (Grid 12) := box27686_19_gram828_run0Rows.map Grid.ofRows
private theorem box27686_19_gram828_run0_eq : (box27686_19_gram827_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471)) = box27686_19_gram828_run0 := by decide +kernel

private theorem box27686_19_gram828_run : box27686_19_gram827_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471) = box27686_19_gram828_run0 :=
  box27686_19_gram828_run0_eq

private def box27686_19_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram828_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram828_left : Option (Grid 12) := box27686_19_gram828_leftRows.map Grid.ofRows
private theorem box27686_19_gram828_left_eq : splitChild? row27686Orientation.signs box27686_19_gram828_run0 0 0 3 7 (76643224788993) false = box27686_19_gram828_left := by decide +kernel

private def box27686_19_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram828_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram828_right : Option (Grid 12) := box27686_19_gram828_rightRows.map Grid.ofRows
private theorem box27686_19_gram828_right_eq : splitChild? row27686Orientation.signs box27686_19_gram828_run0 0 0 3 7 (76643224788993) true = box27686_19_gram828_right := by decide +kernel

private def box27686_19_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram828_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_19_gram829_run0 : Option (Grid 12) := box27686_19_gram829_run0Rows.map Grid.ofRows
private theorem box27686_19_gram829_run0_eq : (box27686_19_gram828_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_19_gram829_run0 := by decide +kernel

private theorem box27686_19_gram829_run : box27686_19_gram828_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_19_gram829_run0 :=
  box27686_19_gram829_run0_eq

private def box27686_19_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram829_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram829_left : Option (Grid 12) := box27686_19_gram829_leftRows.map Grid.ofRows
private theorem box27686_19_gram829_left_eq : splitChild? row27686Orientation.signs box27686_19_gram829_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram829_left := by decide +kernel

private def box27686_19_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram829_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram829_right : Option (Grid 12) := box27686_19_gram829_rightRows.map Grid.ofRows
private theorem box27686_19_gram829_right_eq : splitChild? row27686Orientation.signs box27686_19_gram829_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram829_right := by decide +kernel

private def box27686_19_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram829_left.bind (run row27686Orientation.signs 11 0x987387a19840974084a787a384938073a37187317031))).map Grid.toRows)
private def box27686_19_gram830_run0 : Option (Grid 12) := box27686_19_gram830_run0Rows.map Grid.ofRows
private theorem box27686_19_gram830_run0_eq : (box27686_19_gram829_left.bind (run row27686Orientation.signs 11 0x987387a19840974084a787a384938073a37187317031)) = box27686_19_gram830_run0 := by decide +kernel

private theorem box27686_19_gram830_run : box27686_19_gram829_left.bind (run row27686Orientation.signs 11 0x987387a19840974084a787a384938073a37187317031) = box27686_19_gram830_run0 :=
  box27686_19_gram830_run0_eq

def box27686_19_gram830 : Tree 12 := .close 11 0x987387a19840974084a787a384938073a37187317031
private theorem box27686_19_gram830_checked : box27686_19_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram829_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram830_run (by decide +kernel)

private def box27686_19_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram829_right.bind (run row27686Orientation.signs 17 0x8074849387a19841403184a0983084a787a38493a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram831_run0 : Option (Grid 12) := box27686_19_gram831_run0Rows.map Grid.ofRows
private theorem box27686_19_gram831_run0_eq : (box27686_19_gram829_right.bind (run row27686Orientation.signs 17 0x8074849387a19841403184a0983084a787a38493a07380739143a471a37143717031)) = box27686_19_gram831_run0 := by decide +kernel

private theorem box27686_19_gram831_run : box27686_19_gram829_right.bind (run row27686Orientation.signs 17 0x8074849387a19841403184a0983084a787a38493a07380739143a471a37143717031) = box27686_19_gram831_run0 :=
  box27686_19_gram831_run0_eq

def box27686_19_gram831 : Tree 12 := .close 17 0x8074849387a19841403184a0983084a787a38493a07380739143a471a37143717031
private theorem box27686_19_gram831_checked : box27686_19_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram829_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram831_run (by decide +kernel)

def box27686_19_gram829 : Tree 12 := .split 2 0x40314371 1 7 (-104195473702613) box27686_19_gram830 box27686_19_gram831
private theorem box27686_19_gram829_checked : box27686_19_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram828_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram829_run box27686_19_gram829_left_eq box27686_19_gram829_right_eq box27686_19_gram830_checked box27686_19_gram831_checked

private def box27686_19_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram828_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031))).map Grid.toRows)
private def box27686_19_gram832_run0 : Option (Grid 12) := box27686_19_gram832_run0Rows.map Grid.ofRows
private theorem box27686_19_gram832_run0_eq : (box27686_19_gram828_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031)) = box27686_19_gram832_run0 := by decide +kernel

private theorem box27686_19_gram832_run : box27686_19_gram828_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031) = box27686_19_gram832_run0 :=
  box27686_19_gram832_run0_eq

def box27686_19_gram832 : Tree 12 := .close 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031
private theorem box27686_19_gram832_checked : box27686_19_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram828_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram832_run (by decide +kernel)

def box27686_19_gram828 : Tree 12 := .split 8 0xa34140314351a051507375a154a1a471 3 7 (76643224788993) box27686_19_gram829 box27686_19_gram832
private theorem box27686_19_gram828_checked : box27686_19_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram827_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram828_run box27686_19_gram828_left_eq box27686_19_gram828_right_eq box27686_19_gram829_checked box27686_19_gram832_checked

private def box27686_19_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram827_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_19_gram833_run0 : Option (Grid 12) := box27686_19_gram833_run0Rows.map Grid.ofRows
private theorem box27686_19_gram833_run0_eq : (box27686_19_gram827_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941)) = box27686_19_gram833_run0 := by decide +kernel

private theorem box27686_19_gram833_run : box27686_19_gram827_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941) = box27686_19_gram833_run0 :=
  box27686_19_gram833_run0_eq

private def box27686_19_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram833_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram833_left : Option (Grid 12) := box27686_19_gram833_leftRows.map Grid.ofRows
private theorem box27686_19_gram833_left_eq : splitChild? row27686Orientation.signs box27686_19_gram833_run0 0 0 3 7 (76643224788993) false = box27686_19_gram833_left := by decide +kernel

private def box27686_19_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram833_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram833_right : Option (Grid 12) := box27686_19_gram833_rightRows.map Grid.ofRows
private theorem box27686_19_gram833_right_eq : splitChild? row27686Orientation.signs box27686_19_gram833_run0 0 0 3 7 (76643224788993) true = box27686_19_gram833_right := by decide +kernel

private def box27686_19_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram833_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0807387a0a983807387a0a9409830807387a09173a07380737031))).map Grid.toRows)
private def box27686_19_gram834_run0 : Option (Grid 12) := box27686_19_gram834_run0Rows.map Grid.ofRows
private theorem box27686_19_gram834_run0_eq : (box27686_19_gram833_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0807387a0a983807387a0a9409830807387a09173a07380737031)) = box27686_19_gram834_run0 := by decide +kernel

private theorem box27686_19_gram834_run : box27686_19_gram833_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0807387a0a983807387a0a9409830807387a09173a07380737031) = box27686_19_gram834_run0 :=
  box27686_19_gram834_run0_eq

def box27686_19_gram834 : Tree 12 := .close 18 0x9174978387a198a087a0807387a0a983807387a0a9409830807387a09173a07380737031
private theorem box27686_19_gram834_checked : box27686_19_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram833_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram834_run (by decide +kernel)

private def box27686_19_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram833_right.bind (run row27686Orientation.signs 16 0x913090a8a98380739841843187a084a0a94084a79173a0738073437187317031))).map Grid.toRows)
private def box27686_19_gram835_run0 : Option (Grid 12) := box27686_19_gram835_run0Rows.map Grid.ofRows
private theorem box27686_19_gram835_run0_eq : (box27686_19_gram833_right.bind (run row27686Orientation.signs 16 0x913090a8a98380739841843187a084a0a94084a79173a0738073437187317031)) = box27686_19_gram835_run0 := by decide +kernel

private theorem box27686_19_gram835_run : box27686_19_gram833_right.bind (run row27686Orientation.signs 16 0x913090a8a98380739841843187a084a0a94084a79173a0738073437187317031) = box27686_19_gram835_run0 :=
  box27686_19_gram835_run0_eq

def box27686_19_gram835 : Tree 12 := .close 16 0x913090a8a98380739841843187a084a0a94084a79173a0738073437187317031
private theorem box27686_19_gram835_checked : box27686_19_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram833_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram835_run (by decide +kernel)

def box27686_19_gram833 : Tree 12 := .split 9 0xa34140314351a051507375a154a1a471a941 3 7 (76643224788993) box27686_19_gram834 box27686_19_gram835
private theorem box27686_19_gram833_checked : box27686_19_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram827_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram833_run box27686_19_gram833_left_eq box27686_19_gram833_right_eq box27686_19_gram834_checked box27686_19_gram835_checked

def box27686_19_gram827 : Tree 12 := .split 3 0xa47143717031 1 10 (92719166090920) box27686_19_gram828 box27686_19_gram833
private theorem box27686_19_gram827_checked : box27686_19_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram826_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram827_run box27686_19_gram827_left_eq box27686_19_gram827_right_eq box27686_19_gram828_checked box27686_19_gram833_checked

private def box27686_19_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram826_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_19_gram836_run0 : Option (Grid 12) := box27686_19_gram836_run0Rows.map Grid.ofRows
private theorem box27686_19_gram836_run0_eq : (box27686_19_gram826_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram836_run0 := by decide +kernel

private theorem box27686_19_gram836_run : box27686_19_gram826_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram836_run0 :=
  box27686_19_gram836_run0_eq

private def box27686_19_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram836_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram836_left : Option (Grid 12) := box27686_19_gram836_leftRows.map Grid.ofRows
private theorem box27686_19_gram836_left_eq : splitChild? row27686Orientation.signs box27686_19_gram836_run0 0 0 1 10 (92719166090920) false = box27686_19_gram836_left := by decide +kernel

private def box27686_19_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram836_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram836_right : Option (Grid 12) := box27686_19_gram836_rightRows.map Grid.ofRows
private theorem box27686_19_gram836_right_eq : splitChild? row27686Orientation.signs box27686_19_gram836_run0 0 0 1 10 (92719166090920) true = box27686_19_gram836_right := by decide +kernel

private def box27686_19_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram836_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_19_gram837_run0 : Option (Grid 12) := box27686_19_gram837_run0Rows.map Grid.ofRows
private theorem box27686_19_gram837_run0_eq : (box27686_19_gram836_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_19_gram837_run0 := by decide +kernel

private theorem box27686_19_gram837_run : box27686_19_gram836_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_19_gram837_run0 :=
  box27686_19_gram837_run0_eq

private def box27686_19_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram837_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram837_left : Option (Grid 12) := box27686_19_gram837_leftRows.map Grid.ofRows
private theorem box27686_19_gram837_left_eq : splitChild? row27686Orientation.signs box27686_19_gram837_run0 0 0 3 7 (76643224788993) false = box27686_19_gram837_left := by decide +kernel

private def box27686_19_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram837_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram837_right : Option (Grid 12) := box27686_19_gram837_rightRows.map Grid.ofRows
private theorem box27686_19_gram837_right_eq : splitChild? row27686Orientation.signs box27686_19_gram837_run0 0 0 3 7 (76643224788993) true = box27686_19_gram837_right := by decide +kernel

private def box27686_19_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram837_left.bind (run row27686Orientation.signs 14 0x8174817387a18490983084a78173807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_19_gram838_run0 : Option (Grid 12) := box27686_19_gram838_run0Rows.map Grid.ofRows
private theorem box27686_19_gram838_run0_eq : (box27686_19_gram837_left.bind (run row27686Orientation.signs 14 0x8174817387a18490983084a78173807387a187a38493a37143717031)) = box27686_19_gram838_run0 := by decide +kernel

private theorem box27686_19_gram838_run : box27686_19_gram837_left.bind (run row27686Orientation.signs 14 0x8174817387a18490983084a78173807387a187a38493a37143717031) = box27686_19_gram838_run0 :=
  box27686_19_gram838_run0_eq

def box27686_19_gram838 : Tree 12 := .close 14 0x8174817387a18490983084a78173807387a187a38493a37143717031
private theorem box27686_19_gram838_checked : box27686_19_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram837_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram838_run (by decide +kernel)

private def box27686_19_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram837_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_19_gram839_run0 : Option (Grid 12) := box27686_19_gram839_run0Rows.map Grid.ofRows
private theorem box27686_19_gram839_run0_eq : (box27686_19_gram837_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_19_gram839_run0 := by decide +kernel

private theorem box27686_19_gram839_run : box27686_19_gram837_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_19_gram839_run0 :=
  box27686_19_gram839_run0_eq

private def box27686_19_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram839_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram839_left : Option (Grid 12) := box27686_19_gram839_leftRows.map Grid.ofRows
private theorem box27686_19_gram839_left_eq : splitChild? row27686Orientation.signs box27686_19_gram839_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram839_left := by decide +kernel

private def box27686_19_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram839_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram839_right : Option (Grid 12) := box27686_19_gram839_rightRows.map Grid.ofRows
private theorem box27686_19_gram839_right_eq : splitChild? row27686Orientation.signs box27686_19_gram839_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram839_right := by decide +kernel

private def box27686_19_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram839_left.bind (run row27686Orientation.signs 14 0x8074849387a14031984084a787a384938073a471a371437187317031))).map Grid.toRows)
private def box27686_19_gram840_run0 : Option (Grid 12) := box27686_19_gram840_run0Rows.map Grid.ofRows
private theorem box27686_19_gram840_run0_eq : (box27686_19_gram839_left.bind (run row27686Orientation.signs 14 0x8074849387a14031984084a787a384938073a471a371437187317031)) = box27686_19_gram840_run0 := by decide +kernel

private theorem box27686_19_gram840_run : box27686_19_gram839_left.bind (run row27686Orientation.signs 14 0x8074849387a14031984084a787a384938073a471a371437187317031) = box27686_19_gram840_run0 :=
  box27686_19_gram840_run0_eq

def box27686_19_gram840 : Tree 12 := .close 14 0x8074849387a14031984084a787a384938073a471a371437187317031
private theorem box27686_19_gram840_checked : box27686_19_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram839_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram840_run (by decide +kernel)

private def box27686_19_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram839_right.bind (run row27686Orientation.signs 14 0x874184a08490983084738173a073807387a1a471a371437187317031))).map Grid.toRows)
private def box27686_19_gram841_run0 : Option (Grid 12) := box27686_19_gram841_run0Rows.map Grid.ofRows
private theorem box27686_19_gram841_run0_eq : (box27686_19_gram839_right.bind (run row27686Orientation.signs 14 0x874184a08490983084738173a073807387a1a471a371437187317031)) = box27686_19_gram841_run0 := by decide +kernel

private theorem box27686_19_gram841_run : box27686_19_gram839_right.bind (run row27686Orientation.signs 14 0x874184a08490983084738173a073807387a1a471a371437187317031) = box27686_19_gram841_run0 :=
  box27686_19_gram841_run0_eq

def box27686_19_gram841 : Tree 12 := .close 14 0x874184a08490983084738173a073807387a1a471a371437187317031
private theorem box27686_19_gram841_checked : box27686_19_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram839_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram841_run (by decide +kernel)

def box27686_19_gram839 : Tree 12 := .split 2 0x87a3a371 1 7 (-81242858479229) box27686_19_gram840 box27686_19_gram841
private theorem box27686_19_gram839_checked : box27686_19_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram837_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram839_run box27686_19_gram839_left_eq box27686_19_gram839_right_eq box27686_19_gram840_checked box27686_19_gram841_checked

def box27686_19_gram837 : Tree 12 := .split 1 0xa471 3 7 (76643224788993) box27686_19_gram838 box27686_19_gram839
private theorem box27686_19_gram837_checked : box27686_19_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram836_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram837_run box27686_19_gram837_left_eq box27686_19_gram837_right_eq box27686_19_gram838_checked box27686_19_gram839_checked

private def box27686_19_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram836_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471))).map Grid.toRows)
private def box27686_19_gram842_run0 : Option (Grid 12) := box27686_19_gram842_run0Rows.map Grid.ofRows
private theorem box27686_19_gram842_run0_eq : (box27686_19_gram836_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471)) = box27686_19_gram842_run0 := by decide +kernel

private theorem box27686_19_gram842_run : box27686_19_gram836_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471) = box27686_19_gram842_run0 :=
  box27686_19_gram842_run0_eq

private def box27686_19_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram842_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram842_left : Option (Grid 12) := box27686_19_gram842_leftRows.map Grid.ofRows
private theorem box27686_19_gram842_left_eq : splitChild? row27686Orientation.signs box27686_19_gram842_run0 0 0 3 7 (76643224788993) false = box27686_19_gram842_left := by decide +kernel

private def box27686_19_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram842_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram842_right : Option (Grid 12) := box27686_19_gram842_rightRows.map Grid.ofRows
private theorem box27686_19_gram842_right_eq : splitChild? row27686Orientation.signs box27686_19_gram842_run0 0 0 3 7 (76643224788993) true = box27686_19_gram842_right := by decide +kernel

private def box27686_19_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram842_left.bind (run row27686Orientation.signs 3 0x403191734371))).map Grid.toRows)
private def box27686_19_gram843_run0 : Option (Grid 12) := box27686_19_gram843_run0Rows.map Grid.ofRows
private theorem box27686_19_gram843_run0_eq : (box27686_19_gram842_left.bind (run row27686Orientation.signs 3 0x403191734371)) = box27686_19_gram843_run0 := by decide +kernel

private theorem box27686_19_gram843_run : box27686_19_gram842_left.bind (run row27686Orientation.signs 3 0x403191734371) = box27686_19_gram843_run0 :=
  box27686_19_gram843_run0_eq

private def box27686_19_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram843_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram843_left : Option (Grid 12) := box27686_19_gram843_leftRows.map Grid.ofRows
private theorem box27686_19_gram843_left_eq : splitChild? row27686Orientation.signs box27686_19_gram843_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram843_left := by decide +kernel

private def box27686_19_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram843_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram843_right : Option (Grid 12) := box27686_19_gram843_rightRows.map Grid.ofRows
private theorem box27686_19_gram843_right_eq : splitChild? row27686Orientation.signs box27686_19_gram843_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram843_right := by decide +kernel

private def box27686_19_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram843_left.bind (run row27686Orientation.signs 24 0x40a550a4a0848493807387a1987184715431403184a0974084a787a380a39173a0739143a4715471a371437197417031))).map Grid.toRows)
private def box27686_19_gram844_run0 : Option (Grid 12) := box27686_19_gram844_run0Rows.map Grid.ofRows
private theorem box27686_19_gram844_run0_eq : (box27686_19_gram843_left.bind (run row27686Orientation.signs 24 0x40a550a4a0848493807387a1987184715431403184a0974084a787a380a39173a0739143a4715471a371437197417031)) = box27686_19_gram844_run0 := by decide +kernel

private theorem box27686_19_gram844_run : box27686_19_gram843_left.bind (run row27686Orientation.signs 24 0x40a550a4a0848493807387a1987184715431403184a0974084a787a380a39173a0739143a4715471a371437197417031) = box27686_19_gram844_run0 :=
  box27686_19_gram844_run0_eq

def box27686_19_gram844 : Tree 12 := .close 24 0x40a550a4a0848493807387a1987184715431403184a0974084a787a380a39173a0739143a4715471a371437197417031
private theorem box27686_19_gram844_checked : box27686_19_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram843_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram844_run (by decide +kernel)

private def box27686_19_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram843_right.bind (run row27686Orientation.signs 32 0xa84184a081a0a4908490a190a980984080a4a08491748493819397839873917387419731903184a0a480918084309810917484939783807387a198714031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_19_gram845_run0 : Option (Grid 12) := box27686_19_gram845_run0Rows.map Grid.ofRows
private theorem box27686_19_gram845_run0_eq : (box27686_19_gram843_right.bind (run row27686Orientation.signs 32 0xa84184a081a0a4908490a190a980984080a4a08491748493819397839873917387419731903184a0a480918084309810917484939783807387a198714031974087a3a0739143a471a371437197417031)) = box27686_19_gram845_run0 := by decide +kernel

private def box27686_19_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram845_run0.bind (run row27686Orientation.signs 8 0xa84184a081a0a4908490a190a9809840))).map Grid.toRows)
private def box27686_19_gram845_run32 : Option (Grid 12) := box27686_19_gram845_run32Rows.map Grid.ofRows
private theorem box27686_19_gram845_run32_eq : (box27686_19_gram845_run0.bind (run row27686Orientation.signs 8 0xa84184a081a0a4908490a190a9809840)) = box27686_19_gram845_run32 := by decide +kernel

private theorem box27686_19_gram845_run : box27686_19_gram843_right.bind (run row27686Orientation.signs 40 0xa84184a081a0a4908490a190a980984080a4a08491748493819397839873917387419731903184a0a480918084309810917484939783807387a198714031974087a3a0739143a471a371437197417031) = box27686_19_gram845_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa84184a081a0a4908490a190a980984080a4a08491748493819397839873917387419731903184a0a480918084309810917484939783807387a198714031974087a3a0739143a471a371437197417031 box27686_19_gram845_run0_eq (box27686_19_gram845_run32_eq)

def box27686_19_gram845 : Tree 12 := .close 40 0xa84184a081a0a4908490a190a980984080a4a08491748493819397839873917387419731903184a0a480918084309810917484939783807387a198714031974087a3a0739143a471a371437197417031
private theorem box27686_19_gram845_checked : box27686_19_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram843_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram845_run (by decide +kernel)

def box27686_19_gram843 : Tree 12 := .split 3 0x403191734371 1 7 (-81242858479229) box27686_19_gram844 box27686_19_gram845
private theorem box27686_19_gram843_checked : box27686_19_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram842_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram843_run box27686_19_gram843_left_eq box27686_19_gram843_right_eq box27686_19_gram844_checked box27686_19_gram845_checked

private def box27686_19_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram842_right.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_19_gram846_run0 : Option (Grid 12) := box27686_19_gram846_run0Rows.map Grid.ofRows
private theorem box27686_19_gram846_run0_eq : (box27686_19_gram842_right.bind (run row27686Orientation.signs 1 0xa941)) = box27686_19_gram846_run0 := by decide +kernel

private theorem box27686_19_gram846_run : box27686_19_gram842_right.bind (run row27686Orientation.signs 1 0xa941) = box27686_19_gram846_run0 :=
  box27686_19_gram846_run0_eq

private def box27686_19_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram846_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram846_left : Option (Grid 12) := box27686_19_gram846_leftRows.map Grid.ofRows
private theorem box27686_19_gram846_left_eq : splitChild? row27686Orientation.signs box27686_19_gram846_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram846_left := by decide +kernel

private def box27686_19_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram846_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram846_right : Option (Grid 12) := box27686_19_gram846_rightRows.map Grid.ofRows
private theorem box27686_19_gram846_right_eq : splitChild? row27686Orientation.signs box27686_19_gram846_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram846_right := by decide +kernel

private def box27686_19_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram846_left.bind (run row27686Orientation.signs 19 0xa0848493807387a198a084a0a940984084a787a38493a983a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_19_gram847_run0 : Option (Grid 12) := box27686_19_gram847_run0Rows.map Grid.ofRows
private theorem box27686_19_gram847_run0_eq : (box27686_19_gram846_left.bind (run row27686Orientation.signs 19 0xa0848493807387a198a084a0a940984084a787a38493a983a0738073a471a371437187317031)) = box27686_19_gram847_run0 := by decide +kernel

private theorem box27686_19_gram847_run : box27686_19_gram846_left.bind (run row27686Orientation.signs 19 0xa0848493807387a198a084a0a940984084a787a38493a983a0738073a471a371437187317031) = box27686_19_gram847_run0 :=
  box27686_19_gram847_run0_eq

def box27686_19_gram847 : Tree 12 := .close 19 0xa0848493807387a198a084a0a940984084a787a38493a983a0738073a471a371437187317031
private theorem box27686_19_gram847_checked : box27686_19_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram846_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram847_run (by decide +kernel)

private def box27686_19_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram846_right.bind (run row27686Orientation.signs 23 0xa81080a4a0848193917384a084909830917484939783807387a198719741403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram848_run0 : Option (Grid 12) := box27686_19_gram848_run0Rows.map Grid.ofRows
private theorem box27686_19_gram848_run0_eq : (box27686_19_gram846_right.bind (run row27686Orientation.signs 23 0xa81080a4a0848193917384a084909830917484939783807387a198719741403187a3a0739143a471a37143717031)) = box27686_19_gram848_run0 := by decide +kernel

private theorem box27686_19_gram848_run : box27686_19_gram846_right.bind (run row27686Orientation.signs 23 0xa81080a4a0848193917384a084909830917484939783807387a198719741403187a3a0739143a471a37143717031) = box27686_19_gram848_run0 :=
  box27686_19_gram848_run0_eq

def box27686_19_gram848 : Tree 12 := .close 23 0xa81080a4a0848193917384a084909830917484939783807387a198719741403187a3a0739143a471a37143717031
private theorem box27686_19_gram848_checked : box27686_19_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram846_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram848_run (by decide +kernel)

def box27686_19_gram846 : Tree 12 := .split 1 0xa941 1 7 (-81242858479229) box27686_19_gram847 box27686_19_gram848
private theorem box27686_19_gram846_checked : box27686_19_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram842_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram846_run box27686_19_gram846_left_eq box27686_19_gram846_right_eq box27686_19_gram847_checked box27686_19_gram848_checked

def box27686_19_gram842 : Tree 12 := .split 6 0x4351a051507375a154a1a471 3 7 (76643224788993) box27686_19_gram843 box27686_19_gram846
private theorem box27686_19_gram842_checked : box27686_19_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram842_run box27686_19_gram842_left_eq box27686_19_gram842_right_eq box27686_19_gram843_checked box27686_19_gram846_checked

def box27686_19_gram836 : Tree 12 := .split 1 0x7031 1 10 (92719166090920) box27686_19_gram837 box27686_19_gram842
private theorem box27686_19_gram836_checked : box27686_19_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram826_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram836_run box27686_19_gram836_left_eq box27686_19_gram836_right_eq box27686_19_gram837_checked box27686_19_gram842_checked

def box27686_19_gram826 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram827 box27686_19_gram836
private theorem box27686_19_gram826_checked : box27686_19_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram825_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram826_run box27686_19_gram826_left_eq box27686_19_gram826_right_eq box27686_19_gram827_checked box27686_19_gram836_checked

private def box27686_19_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram825_right.bind (run row27686Orientation.signs 14 0x82733210213032102130321021303210a27382302130321021733271))).map Grid.toRows)
private def box27686_19_gram849_run0 : Option (Grid 12) := box27686_19_gram849_run0Rows.map Grid.ofRows
private theorem box27686_19_gram849_run0_eq : (box27686_19_gram825_right.bind (run row27686Orientation.signs 14 0x82733210213032102130321021303210a27382302130321021733271)) = box27686_19_gram849_run0 := by decide +kernel

private theorem box27686_19_gram849_run : box27686_19_gram825_right.bind (run row27686Orientation.signs 14 0x82733210213032102130321021303210a27382302130321021733271) = box27686_19_gram849_run0 :=
  box27686_19_gram849_run0_eq

private def box27686_19_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram849_run0 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram849_left : Option (Grid 12) := box27686_19_gram849_leftRows.map Grid.ofRows
private theorem box27686_19_gram849_left_eq : splitChild? row27686Orientation.signs box27686_19_gram849_run0 0 0 1 7 (-92719166090921) false = box27686_19_gram849_left := by decide +kernel

private def box27686_19_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram849_run0 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram849_right : Option (Grid 12) := box27686_19_gram849_rightRows.map Grid.ofRows
private theorem box27686_19_gram849_right_eq : splitChild? row27686Orientation.signs box27686_19_gram849_run0 0 0 1 7 (-92719166090921) true = box27686_19_gram849_right := by decide +kernel

private def box27686_19_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram849_left.bind (run row27686Orientation.signs 29 0x9183914381a24372a152983282a152a14371a2714271923182315231732142302130321081a243727132a2719230823021303210917321733271))).map Grid.toRows)
private def box27686_19_gram850_run0 : Option (Grid 12) := box27686_19_gram850_run0Rows.map Grid.ofRows
private theorem box27686_19_gram850_run0_eq : (box27686_19_gram849_left.bind (run row27686Orientation.signs 29 0x9183914381a24372a152983282a152a14371a2714271923182315231732142302130321081a243727132a2719230823021303210917321733271)) = box27686_19_gram850_run0 := by decide +kernel

private theorem box27686_19_gram850_run : box27686_19_gram849_left.bind (run row27686Orientation.signs 29 0x9183914381a24372a152983282a152a14371a2714271923182315231732142302130321081a243727132a2719230823021303210917321733271) = box27686_19_gram850_run0 :=
  box27686_19_gram850_run0_eq

def box27686_19_gram850 : Tree 12 := .close 29 0x9183914381a24372a152983282a152a14371a2714271923182315231732142302130321081a243727132a2719230823021303210917321733271
private theorem box27686_19_gram850_checked : box27686_19_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram849_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram850_run (by decide +kernel)

private def box27686_19_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram849_right.bind (run row27686Orientation.signs 4 0x8471437187317031))).map Grid.toRows)
private def box27686_19_gram851_run0 : Option (Grid 12) := box27686_19_gram851_run0Rows.map Grid.ofRows
private theorem box27686_19_gram851_run0_eq : (box27686_19_gram849_right.bind (run row27686Orientation.signs 4 0x8471437187317031)) = box27686_19_gram851_run0 := by decide +kernel

private theorem box27686_19_gram851_run : box27686_19_gram849_right.bind (run row27686Orientation.signs 4 0x8471437187317031) = box27686_19_gram851_run0 :=
  box27686_19_gram851_run0_eq

private def box27686_19_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram851_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram851_left : Option (Grid 12) := box27686_19_gram851_leftRows.map Grid.ofRows
private theorem box27686_19_gram851_left_eq : splitChild? row27686Orientation.signs box27686_19_gram851_run0 0 0 1 10 (92719166090920) false = box27686_19_gram851_left := by decide +kernel

private def box27686_19_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram851_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram851_right : Option (Grid 12) := box27686_19_gram851_rightRows.map Grid.ofRows
private theorem box27686_19_gram851_right_eq : splitChild? row27686Orientation.signs box27686_19_gram851_run0 0 0 1 10 (92719166090920) true = box27686_19_gram851_right := by decide +kernel

private def box27686_19_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram851_left.bind (run row27686Orientation.signs 21 0x874184a08490984084a7a08770838173a073807387a1a081a051a3218073507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_19_gram852_run0 : Option (Grid 12) := box27686_19_gram852_run0Rows.map Grid.ofRows
private theorem box27686_19_gram852_run0_eq : (box27686_19_gram851_left.bind (run row27686Orientation.signs 21 0x874184a08490984084a7a08770838173a073807387a1a081a051a3218073507387a275a182a1a471a271)) = box27686_19_gram852_run0 := by decide +kernel

private theorem box27686_19_gram852_run : box27686_19_gram851_left.bind (run row27686Orientation.signs 21 0x874184a08490984084a7a08770838173a073807387a1a081a051a3218073507387a275a182a1a471a271) = box27686_19_gram852_run0 :=
  box27686_19_gram852_run0_eq

def box27686_19_gram852 : Tree 12 := .close 21 0x874184a08490984084a7a08770838173a073807387a1a081a051a3218073507387a275a182a1a471a271
private theorem box27686_19_gram852_checked : box27686_19_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram851_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram852_run (by decide +kernel)

private def box27686_19_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram851_right.bind (run row27686Orientation.signs 10 0x40314351a0517051a94184a7507375a154a1a471))).map Grid.toRows)
private def box27686_19_gram853_run0 : Option (Grid 12) := box27686_19_gram853_run0Rows.map Grid.ofRows
private theorem box27686_19_gram853_run0_eq : (box27686_19_gram851_right.bind (run row27686Orientation.signs 10 0x40314351a0517051a94184a7507375a154a1a471)) = box27686_19_gram853_run0 := by decide +kernel

private theorem box27686_19_gram853_run : box27686_19_gram851_right.bind (run row27686Orientation.signs 10 0x40314351a0517051a94184a7507375a154a1a471) = box27686_19_gram853_run0 :=
  box27686_19_gram853_run0_eq

private def box27686_19_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram853_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
private def box27686_19_gram853_left : Option (Grid 12) := box27686_19_gram853_leftRows.map Grid.ofRows
private theorem box27686_19_gram853_left_eq : splitChild? row27686Orientation.signs box27686_19_gram853_run0 0 0 3 7 (100432137046965) false = box27686_19_gram853_left := by decide +kernel

private def box27686_19_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram853_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
private def box27686_19_gram853_right : Option (Grid 12) := box27686_19_gram853_rightRows.map Grid.ofRows
private theorem box27686_19_gram853_right_eq : splitChild? row27686Orientation.signs box27686_19_gram853_run0 0 0 3 7 (100432137046965) true = box27686_19_gram853_right := by decide +kernel

private def box27686_19_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram853_left.bind (run row27686Orientation.signs 19 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_19_gram854_run0 : Option (Grid 12) := box27686_19_gram854_run0Rows.map Grid.ofRows
private theorem box27686_19_gram854_run0_eq : (box27686_19_gram853_left.bind (run row27686Orientation.signs 19 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_19_gram854_run0 := by decide +kernel

private theorem box27686_19_gram854_run : box27686_19_gram853_left.bind (run row27686Orientation.signs 19 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_19_gram854_run0 :=
  box27686_19_gram854_run0_eq

private def box27686_19_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram854_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram854_left : Option (Grid 12) := box27686_19_gram854_leftRows.map Grid.ofRows
private theorem box27686_19_gram854_left_eq : splitChild? row27686Orientation.signs box27686_19_gram854_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram854_left := by decide +kernel

private def box27686_19_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram854_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram854_right : Option (Grid 12) := box27686_19_gram854_rightRows.map Grid.ofRows
private theorem box27686_19_gram854_right_eq : splitChild? row27686Orientation.signs box27686_19_gram854_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram854_right := by decide +kernel

private def box27686_19_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram854_left.bind (run row27686Orientation.signs 12 0x87a187a081a0873080a4a08484938073a471437170319840))).map Grid.toRows)
private def box27686_19_gram855_run0 : Option (Grid 12) := box27686_19_gram855_run0Rows.map Grid.ofRows
private theorem box27686_19_gram855_run0_eq : (box27686_19_gram854_left.bind (run row27686Orientation.signs 12 0x87a187a081a0873080a4a08484938073a471437170319840)) = box27686_19_gram855_run0 := by decide +kernel

private theorem box27686_19_gram855_run : box27686_19_gram854_left.bind (run row27686Orientation.signs 12 0x87a187a081a0873080a4a08484938073a471437170319840) = box27686_19_gram855_run0 :=
  box27686_19_gram855_run0_eq

def box27686_19_gram855 : Tree 12 := .close 12 0x87a187a081a0873080a4a08484938073a471437170319840
private theorem box27686_19_gram855_checked : box27686_19_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram854_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram855_run (by decide +kernel)

private def box27686_19_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram854_right.bind (run row27686Orientation.signs 17 0xa971973191a0a980a08491748493a9839783a073807387a1a4714371703187a09840))).map Grid.toRows)
private def box27686_19_gram856_run0 : Option (Grid 12) := box27686_19_gram856_run0Rows.map Grid.ofRows
private theorem box27686_19_gram856_run0_eq : (box27686_19_gram854_right.bind (run row27686Orientation.signs 17 0xa971973191a0a980a08491748493a9839783a073807387a1a4714371703187a09840)) = box27686_19_gram856_run0 := by decide +kernel

private theorem box27686_19_gram856_run : box27686_19_gram854_right.bind (run row27686Orientation.signs 17 0xa971973191a0a980a08491748493a9839783a073807387a1a4714371703187a09840) = box27686_19_gram856_run0 :=
  box27686_19_gram856_run0_eq

def box27686_19_gram856 : Tree 12 := .close 17 0xa971973191a0a980a08491748493a9839783a073807387a1a4714371703187a09840
private theorem box27686_19_gram856_checked : box27686_19_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram854_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram856_run (by decide +kernel)

def box27686_19_gram854 : Tree 12 := .split 19 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-81242858479229) box27686_19_gram855 box27686_19_gram856
private theorem box27686_19_gram854_checked : box27686_19_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram853_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram854_run box27686_19_gram854_left_eq box27686_19_gram854_right_eq box27686_19_gram855_checked box27686_19_gram856_checked

private def box27686_19_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram853_right.bind (run row27686Orientation.signs 20 0x97a19731a980981071949174978391838173807387a198a087a0a94098409173a0738073a3717031))).map Grid.toRows)
private def box27686_19_gram857_run0 : Option (Grid 12) := box27686_19_gram857_run0Rows.map Grid.ofRows
private theorem box27686_19_gram857_run0_eq : (box27686_19_gram853_right.bind (run row27686Orientation.signs 20 0x97a19731a980981071949174978391838173807387a198a087a0a94098409173a0738073a3717031)) = box27686_19_gram857_run0 := by decide +kernel

private theorem box27686_19_gram857_run : box27686_19_gram853_right.bind (run row27686Orientation.signs 20 0x97a19731a980981071949174978391838173807387a198a087a0a94098409173a0738073a3717031) = box27686_19_gram857_run0 :=
  box27686_19_gram857_run0_eq

def box27686_19_gram857 : Tree 12 := .close 20 0x97a19731a980981071949174978391838173807387a198a087a0a94098409173a0738073a3717031
private theorem box27686_19_gram857_checked : box27686_19_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram853_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram857_run (by decide +kernel)

def box27686_19_gram853 : Tree 12 := .split 10 0x40314351a0517051a94184a7507375a154a1a471 3 7 (100432137046965) box27686_19_gram854 box27686_19_gram857
private theorem box27686_19_gram853_checked : box27686_19_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram851_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram853_run box27686_19_gram853_left_eq box27686_19_gram853_right_eq box27686_19_gram854_checked box27686_19_gram857_checked

def box27686_19_gram851 : Tree 12 := .split 4 0x8471437187317031 1 10 (92719166090920) box27686_19_gram852 box27686_19_gram853
private theorem box27686_19_gram851_checked : box27686_19_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram849_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram851_run box27686_19_gram851_left_eq box27686_19_gram851_right_eq box27686_19_gram852_checked box27686_19_gram853_checked

def box27686_19_gram849 : Tree 12 := .split 14 0x82733210213032102130321021303210a27382302130321021733271 1 7 (-92719166090921) box27686_19_gram850 box27686_19_gram851
private theorem box27686_19_gram849_checked : box27686_19_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram825_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram849_run box27686_19_gram849_left_eq box27686_19_gram849_right_eq box27686_19_gram850_checked box27686_19_gram851_checked

def box27686_19_gram825 : Tree 12 := .split 0 0x0 3 7 (88537680917979) box27686_19_gram826 box27686_19_gram849
private theorem box27686_19_gram825_checked : box27686_19_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram807_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram825_run box27686_19_gram825_left_eq box27686_19_gram825_right_eq box27686_19_gram826_checked box27686_19_gram849_checked

def box27686_19_gram807 : Tree 12 := .split 0 0x0 1 10 (69766550867536) box27686_19_gram808 box27686_19_gram825
theorem box27686_19_gram807_checked : box27686_19_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram806_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram807_run box27686_19_gram807_left_eq box27686_19_gram807_right_eq box27686_19_gram808_checked box27686_19_gram825_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
