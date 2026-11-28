module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram766_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_2_gram820_run0 : Option (Grid 12) := box27686_2_gram820_run0Rows.map Grid.ofRows
private theorem box27686_2_gram820_run0_eq : (box27686_2_gram766_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_2_gram820_run0 := by decide +kernel

private theorem box27686_2_gram820_run : box27686_2_gram766_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_2_gram820_run0 :=
  box27686_2_gram820_run0_eq

private def box27686_2_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram820_run0 0 0 1 7 (-90398740051079) false).map Grid.toRows)
private def box27686_2_gram820_left : Option (Grid 12) := box27686_2_gram820_leftRows.map Grid.ofRows
private theorem box27686_2_gram820_left_eq : splitChild? row27686Orientation.signs box27686_2_gram820_run0 0 0 1 7 (-90398740051079) false = box27686_2_gram820_left := by decide +kernel

private def box27686_2_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram820_run0 0 0 1 7 (-90398740051079) true).map Grid.toRows)
private def box27686_2_gram820_right : Option (Grid 12) := box27686_2_gram820_rightRows.map Grid.ofRows
private theorem box27686_2_gram820_right_eq : splitChild? row27686Orientation.signs box27686_2_gram820_run0 0 0 1 7 (-90398740051079) true = box27686_2_gram820_right := by decide +kernel

private def box27686_2_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram820_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531))).map Grid.toRows)
private def box27686_2_gram821_run0 : Option (Grid 12) := box27686_2_gram821_run0Rows.map Grid.ofRows
private theorem box27686_2_gram821_run0_eq : (box27686_2_gram820_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531)) = box27686_2_gram821_run0 := by decide +kernel

private theorem box27686_2_gram821_run : box27686_2_gram820_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531) = box27686_2_gram821_run0 :=
  box27686_2_gram821_run0_eq

def box27686_2_gram821 : Tree 12 := .close 5 0x71a5a175719491737531
private theorem box27686_2_gram821_checked : box27686_2_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram820_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram821_run (by decide +kernel)

private theorem box27686_2_gram822_run : box27686_2_gram820_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram820_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram820_right

private def box27686_2_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram820_right 0 0 3 7 (155821048947326) false).map Grid.toRows)
private def box27686_2_gram822_left : Option (Grid 12) := box27686_2_gram822_leftRows.map Grid.ofRows
private theorem box27686_2_gram822_left_eq : splitChild? row27686Orientation.signs box27686_2_gram820_right 0 0 3 7 (155821048947326) false = box27686_2_gram822_left := by decide +kernel

private def box27686_2_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram820_right 0 0 3 7 (155821048947326) true).map Grid.toRows)
private def box27686_2_gram822_right : Option (Grid 12) := box27686_2_gram822_rightRows.map Grid.ofRows
private theorem box27686_2_gram822_right_eq : splitChild? row27686Orientation.signs box27686_2_gram820_right 0 0 3 7 (155821048947326) true = box27686_2_gram822_right := by decide +kernel

private theorem box27686_2_gram823_run : box27686_2_gram822_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram822_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram822_left

private def box27686_2_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram822_left 0 0 1 10 (156926711306594) false).map Grid.toRows)
private def box27686_2_gram823_left : Option (Grid 12) := box27686_2_gram823_leftRows.map Grid.ofRows
private theorem box27686_2_gram823_left_eq : splitChild? row27686Orientation.signs box27686_2_gram822_left 0 0 1 10 (156926711306594) false = box27686_2_gram823_left := by decide +kernel

private def box27686_2_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram822_left 0 0 1 10 (156926711306594) true).map Grid.toRows)
private def box27686_2_gram823_right : Option (Grid 12) := box27686_2_gram823_rightRows.map Grid.ofRows
private theorem box27686_2_gram823_right_eq : splitChild? row27686Orientation.signs box27686_2_gram822_left 0 0 1 10 (156926711306594) true = box27686_2_gram823_right := by decide +kernel

private theorem box27686_2_gram824_run : box27686_2_gram823_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram823_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram823_left

private def box27686_2_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram823_left 0 0 1 7 (-52539737140360) false).map Grid.toRows)
private def box27686_2_gram824_left : Option (Grid 12) := box27686_2_gram824_leftRows.map Grid.ofRows
private theorem box27686_2_gram824_left_eq : splitChild? row27686Orientation.signs box27686_2_gram823_left 0 0 1 7 (-52539737140360) false = box27686_2_gram824_left := by decide +kernel

private def box27686_2_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram823_left 0 0 1 7 (-52539737140360) true).map Grid.toRows)
private def box27686_2_gram824_right : Option (Grid 12) := box27686_2_gram824_rightRows.map Grid.ofRows
private theorem box27686_2_gram824_right_eq : splitChild? row27686Orientation.signs box27686_2_gram823_left 0 0 1 7 (-52539737140360) true = box27686_2_gram824_right := by decide +kernel

private def box27686_2_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram824_left.bind (run row27686Orientation.signs 5 0x3210213075a132717531))).map Grid.toRows)
private def box27686_2_gram825_run0 : Option (Grid 12) := box27686_2_gram825_run0Rows.map Grid.ofRows
private theorem box27686_2_gram825_run0_eq : (box27686_2_gram824_left.bind (run row27686Orientation.signs 5 0x3210213075a132717531)) = box27686_2_gram825_run0 := by decide +kernel

private theorem box27686_2_gram825_run : box27686_2_gram824_left.bind (run row27686Orientation.signs 5 0x3210213075a132717531) = box27686_2_gram825_run0 :=
  box27686_2_gram825_run0_eq

private def box27686_2_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram825_run0 0 0 3 7 (131560554921533) false).map Grid.toRows)
private def box27686_2_gram825_left : Option (Grid 12) := box27686_2_gram825_leftRows.map Grid.ofRows
private theorem box27686_2_gram825_left_eq : splitChild? row27686Orientation.signs box27686_2_gram825_run0 0 0 3 7 (131560554921533) false = box27686_2_gram825_left := by decide +kernel

private def box27686_2_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram825_run0 0 0 3 7 (131560554921533) true).map Grid.toRows)
private def box27686_2_gram825_right : Option (Grid 12) := box27686_2_gram825_rightRows.map Grid.ofRows
private theorem box27686_2_gram825_right_eq : splitChild? row27686Orientation.signs box27686_2_gram825_run0 0 0 3 7 (131560554921533) true = box27686_2_gram825_right := by decide +kernel

private def box27686_2_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram825_left.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27686_2_gram826_run0 : Option (Grid 12) := box27686_2_gram826_run0Rows.map Grid.ofRows
private theorem box27686_2_gram826_run0_eq : (box27686_2_gram825_left.bind (run row27686Orientation.signs 1 0xa273)) = box27686_2_gram826_run0 := by decide +kernel

private theorem box27686_2_gram826_run : box27686_2_gram825_left.bind (run row27686Orientation.signs 1 0xa273) = box27686_2_gram826_run0 :=
  box27686_2_gram826_run0_eq

private def box27686_2_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram826_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram826_left : Option (Grid 12) := box27686_2_gram826_leftRows.map Grid.ofRows
private theorem box27686_2_gram826_left_eq : splitChild? row27686Orientation.signs box27686_2_gram826_run0 0 0 1 10 (133219048460435) false = box27686_2_gram826_left := by decide +kernel

private def box27686_2_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram826_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram826_right : Option (Grid 12) := box27686_2_gram826_rightRows.map Grid.ofRows
private theorem box27686_2_gram826_right_eq : splitChild? row27686Orientation.signs box27686_2_gram826_run0 0 0 1 10 (133219048460435) true = box27686_2_gram826_right := by decide +kernel

private def box27686_2_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram826_left.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941))).map Grid.toRows)
private def box27686_2_gram827_run0 : Option (Grid 12) := box27686_2_gram827_run0Rows.map Grid.ofRows
private theorem box27686_2_gram827_run0_eq : (box27686_2_gram826_left.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941)) = box27686_2_gram827_run0 := by decide +kernel

private theorem box27686_2_gram827_run : box27686_2_gram826_left.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941) = box27686_2_gram827_run0 :=
  box27686_2_gram827_run0_eq

private def box27686_2_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram827_run0 0 0 1 7 (-71469238595720) false).map Grid.toRows)
private def box27686_2_gram827_left : Option (Grid 12) := box27686_2_gram827_leftRows.map Grid.ofRows
private theorem box27686_2_gram827_left_eq : splitChild? row27686Orientation.signs box27686_2_gram827_run0 0 0 1 7 (-71469238595720) false = box27686_2_gram827_left := by decide +kernel

private def box27686_2_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram827_run0 0 0 1 7 (-71469238595720) true).map Grid.toRows)
private def box27686_2_gram827_right : Option (Grid 12) := box27686_2_gram827_rightRows.map Grid.ofRows
private theorem box27686_2_gram827_right_eq : splitChild? row27686Orientation.signs box27686_2_gram827_run0 0 0 1 7 (-71469238595720) true = box27686_2_gram827_right := by decide +kernel

private def box27686_2_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram827_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_2_gram828_run0 : Option (Grid 12) := box27686_2_gram828_run0Rows.map Grid.ofRows
private theorem box27686_2_gram828_run0_eq : (box27686_2_gram827_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_2_gram828_run0 := by decide +kernel

private theorem box27686_2_gram828_run : box27686_2_gram827_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_2_gram828_run0 :=
  box27686_2_gram828_run0_eq

def box27686_2_gram828 : Tree 12 := .close 2 0xa7517531
private theorem box27686_2_gram828_checked : box27686_2_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram827_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram828_run (by decide +kernel)

private def box27686_2_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram827_right.bind (run row27686Orientation.signs 32 0x73a5a384a47184a0a4908490a980a31043a780a4a084a1748490a48098408043403184a0849043a78043403184a0a490a980984043a7807387a1403184a0a49087a38493a983a3514351a0515031403198a0a940a37554715371a4514351a05154315031403180735073a37275a154a1a47153714371a2717031))).map Grid.toRows)
private def box27686_2_gram829_run0 : Option (Grid 12) := box27686_2_gram829_run0Rows.map Grid.ofRows
private theorem box27686_2_gram829_run0_eq : (box27686_2_gram827_right.bind (run row27686Orientation.signs 32 0x73a5a384a47184a0a4908490a980a31043a780a4a084a1748490a48098408043403184a0849043a78043403184a0a490a980984043a7807387a1403184a0a49087a38493a983a3514351a0515031403198a0a940a37554715371a4514351a05154315031403180735073a37275a154a1a47153714371a2717031)) = box27686_2_gram829_run0 := by decide +kernel

private def box27686_2_gram829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram829_run0.bind (run row27686Orientation.signs 29 0x73a5a384a47184a0a4908490a980a31043a780a4a084a1748490a48098408043403184a0849043a78043403184a0a490a980984043a7807387a1))).map Grid.toRows)
private def box27686_2_gram829_run32 : Option (Grid 12) := box27686_2_gram829_run32Rows.map Grid.ofRows
private theorem box27686_2_gram829_run32_eq : (box27686_2_gram829_run0.bind (run row27686Orientation.signs 29 0x73a5a384a47184a0a4908490a980a31043a780a4a084a1748490a48098408043403184a0849043a78043403184a0a490a980984043a7807387a1)) = box27686_2_gram829_run32 := by decide +kernel

private theorem box27686_2_gram829_run : box27686_2_gram827_right.bind (run row27686Orientation.signs 61 0x73a5a384a47184a0a4908490a980a31043a780a4a084a1748490a48098408043403184a0849043a78043403184a0a490a980984043a7807387a1403184a0a49087a38493a983a3514351a0515031403198a0a940a37554715371a4514351a05154315031403180735073a37275a154a1a47153714371a2717031) = box27686_2_gram829_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x73a5a384a47184a0a4908490a980a31043a780a4a084a1748490a48098408043403184a0849043a78043403184a0a490a980984043a7807387a1403184a0a49087a38493a983a3514351a0515031403198a0a940a37554715371a4514351a05154315031403180735073a37275a154a1a47153714371a2717031 box27686_2_gram829_run0_eq (box27686_2_gram829_run32_eq)

def box27686_2_gram829 : Tree 12 := .close 61 0x73a5a384a47184a0a4908490a980a31043a780a4a084a1748490a48098408043403184a0849043a78043403184a0a490a980984043a7807387a1403184a0a49087a38493a983a3514351a0515031403198a0a940a37554715371a4514351a05154315031403180735073a37275a154a1a47153714371a2717031
private theorem box27686_2_gram829_checked : box27686_2_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram827_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram829_run (by decide +kernel)

def box27686_2_gram827 : Tree 12 := .split 5 0x435175a154a1a471a941 1 7 (-71469238595720) box27686_2_gram828 box27686_2_gram829
private theorem box27686_2_gram827_checked : box27686_2_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram826_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram827_run box27686_2_gram827_left_eq box27686_2_gram827_right_eq box27686_2_gram828_checked box27686_2_gram829_checked

private def box27686_2_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram826_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_2_gram830_run0 : Option (Grid 12) := box27686_2_gram830_run0Rows.map Grid.ofRows
private theorem box27686_2_gram830_run0_eq : (box27686_2_gram826_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_2_gram830_run0 := by decide +kernel

private theorem box27686_2_gram830_run : box27686_2_gram826_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_2_gram830_run0 :=
  box27686_2_gram830_run0_eq

def box27686_2_gram830 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_2_gram830_checked : box27686_2_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram826_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram830_run (by decide +kernel)

def box27686_2_gram826 : Tree 12 := .split 1 0xa273 1 10 (133219048460435) box27686_2_gram827 box27686_2_gram830
private theorem box27686_2_gram826_checked : box27686_2_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram825_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram826_run box27686_2_gram826_left_eq box27686_2_gram826_right_eq box27686_2_gram827_checked box27686_2_gram830_checked

private def box27686_2_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram825_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_2_gram831_run0 : Option (Grid 12) := box27686_2_gram831_run0Rows.map Grid.ofRows
private theorem box27686_2_gram831_run0_eq : (box27686_2_gram825_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_2_gram831_run0 := by decide +kernel

private theorem box27686_2_gram831_run : box27686_2_gram825_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_2_gram831_run0 :=
  box27686_2_gram831_run0_eq

def box27686_2_gram831 : Tree 12 := .close 2 0xa1757531
private theorem box27686_2_gram831_checked : box27686_2_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram825_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram831_run (by decide +kernel)

def box27686_2_gram825 : Tree 12 := .split 5 0x3210213075a132717531 3 7 (131560554921533) box27686_2_gram826 box27686_2_gram831
private theorem box27686_2_gram825_checked : box27686_2_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram824_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram825_run box27686_2_gram825_left_eq box27686_2_gram825_right_eq box27686_2_gram826_checked box27686_2_gram831_checked

private theorem box27686_2_gram832_run : box27686_2_gram824_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram824_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram824_right

private def box27686_2_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram824_right 0 0 3 7 (131560554921533) false).map Grid.toRows)
private def box27686_2_gram832_left : Option (Grid 12) := box27686_2_gram832_leftRows.map Grid.ofRows
private theorem box27686_2_gram832_left_eq : splitChild? row27686Orientation.signs box27686_2_gram824_right 0 0 3 7 (131560554921533) false = box27686_2_gram832_left := by decide +kernel

private def box27686_2_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram824_right 0 0 3 7 (131560554921533) true).map Grid.toRows)
private def box27686_2_gram832_right : Option (Grid 12) := box27686_2_gram832_rightRows.map Grid.ofRows
private theorem box27686_2_gram832_right_eq : splitChild? row27686Orientation.signs box27686_2_gram824_right 0 0 3 7 (131560554921533) true = box27686_2_gram832_right := by decide +kernel

private theorem box27686_2_gram833_run : box27686_2_gram832_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram832_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram832_left

private def box27686_2_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram832_left 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram833_left : Option (Grid 12) := box27686_2_gram833_leftRows.map Grid.ofRows
private theorem box27686_2_gram833_left_eq : splitChild? row27686Orientation.signs box27686_2_gram832_left 0 0 1 10 (133219048460435) false = box27686_2_gram833_left := by decide +kernel

private def box27686_2_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram832_left 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram833_right : Option (Grid 12) := box27686_2_gram833_rightRows.map Grid.ofRows
private theorem box27686_2_gram833_right_eq : splitChild? row27686Orientation.signs box27686_2_gram832_left 0 0 1 10 (133219048460435) true = box27686_2_gram833_right := by decide +kernel

private theorem box27686_2_gram834_run : box27686_2_gram833_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram833_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram833_left

private def box27686_2_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram833_left 0 0 1 7 (-33610235685000) false).map Grid.toRows)
private def box27686_2_gram834_left : Option (Grid 12) := box27686_2_gram834_leftRows.map Grid.ofRows
private theorem box27686_2_gram834_left_eq : splitChild? row27686Orientation.signs box27686_2_gram833_left 0 0 1 7 (-33610235685000) false = box27686_2_gram834_left := by decide +kernel

private def box27686_2_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram833_left 0 0 1 7 (-33610235685000) true).map Grid.toRows)
private def box27686_2_gram834_right : Option (Grid 12) := box27686_2_gram834_rightRows.map Grid.ofRows
private theorem box27686_2_gram834_right_eq : splitChild? row27686Orientation.signs box27686_2_gram833_left 0 0 1 7 (-33610235685000) true = box27686_2_gram834_right := by decide +kernel

private def box27686_2_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram834_left.bind (run row27686Orientation.signs 19 0xa2714351a0513270923021303210607254717051213032a7a273507375a1a471a37187317031))).map Grid.toRows)
private def box27686_2_gram835_run0 : Option (Grid 12) := box27686_2_gram835_run0Rows.map Grid.ofRows
private theorem box27686_2_gram835_run0_eq : (box27686_2_gram834_left.bind (run row27686Orientation.signs 19 0xa2714351a0513270923021303210607254717051213032a7a273507375a1a471a37187317031)) = box27686_2_gram835_run0 := by decide +kernel

private theorem box27686_2_gram835_run : box27686_2_gram834_left.bind (run row27686Orientation.signs 19 0xa2714351a0513270923021303210607254717051213032a7a273507375a1a471a37187317031) = box27686_2_gram835_run0 :=
  box27686_2_gram835_run0_eq

private def box27686_2_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram835_run0 0 0 3 7 (119430307908637) false).map Grid.toRows)
private def box27686_2_gram835_left : Option (Grid 12) := box27686_2_gram835_leftRows.map Grid.ofRows
private theorem box27686_2_gram835_left_eq : splitChild? row27686Orientation.signs box27686_2_gram835_run0 0 0 3 7 (119430307908637) false = box27686_2_gram835_left := by decide +kernel

private def box27686_2_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram835_run0 0 0 3 7 (119430307908637) true).map Grid.toRows)
private def box27686_2_gram835_right : Option (Grid 12) := box27686_2_gram835_rightRows.map Grid.ofRows
private theorem box27686_2_gram835_right_eq : splitChild? row27686Orientation.signs box27686_2_gram835_run0 0 0 3 7 (119430307908637) true = box27686_2_gram835_right := by decide +kernel

private def box27686_2_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram835_left.bind (run row27686Orientation.signs 15 0x9840849384a040319830213084a743a732a7a0738073a371437170313270))).map Grid.toRows)
private def box27686_2_gram836_run0 : Option (Grid 12) := box27686_2_gram836_run0Rows.map Grid.ofRows
private theorem box27686_2_gram836_run0_eq : (box27686_2_gram835_left.bind (run row27686Orientation.signs 15 0x9840849384a040319830213084a743a732a7a0738073a371437170313270)) = box27686_2_gram836_run0 := by decide +kernel

private theorem box27686_2_gram836_run : box27686_2_gram835_left.bind (run row27686Orientation.signs 15 0x9840849384a040319830213084a743a732a7a0738073a371437170313270) = box27686_2_gram836_run0 :=
  box27686_2_gram836_run0_eq

private def box27686_2_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram836_run0 0 0 1 10 (121365217037355) false).map Grid.toRows)
private def box27686_2_gram836_left : Option (Grid 12) := box27686_2_gram836_leftRows.map Grid.ofRows
private theorem box27686_2_gram836_left_eq : splitChild? row27686Orientation.signs box27686_2_gram836_run0 0 0 1 10 (121365217037355) false = box27686_2_gram836_left := by decide +kernel

private def box27686_2_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram836_run0 0 0 1 10 (121365217037355) true).map Grid.toRows)
private def box27686_2_gram836_right : Option (Grid 12) := box27686_2_gram836_rightRows.map Grid.ofRows
private theorem box27686_2_gram836_right_eq : splitChild? row27686Orientation.signs box27686_2_gram836_run0 0 0 1 10 (121365217037355) true = box27686_2_gram836_right := by decide +kernel

private def box27686_2_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram836_left.bind (run row27686Orientation.signs 32 0x2165618252a1827186b982a7967287a1873192a0a98098408193769296724081a271973184a092a08490a980a940213091749783807387a1a05187315031327098408193527391435371705191749783807387a175a1a471))).map Grid.toRows)
private def box27686_2_gram837_run0 : Option (Grid 12) := box27686_2_gram837_run0Rows.map Grid.ofRows
private theorem box27686_2_gram837_run0_eq : (box27686_2_gram836_left.bind (run row27686Orientation.signs 32 0x2165618252a1827186b982a7967287a1873192a0a98098408193769296724081a271973184a092a08490a980a940213091749783807387a1a05187315031327098408193527391435371705191749783807387a175a1a471)) = box27686_2_gram837_run0 := by decide +kernel

private def box27686_2_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram837_run0.bind (run row27686Orientation.signs 12 0x2165618252a1827186b982a7967287a1873192a0a9809840))).map Grid.toRows)
private def box27686_2_gram837_run32 : Option (Grid 12) := box27686_2_gram837_run32Rows.map Grid.ofRows
private theorem box27686_2_gram837_run32_eq : (box27686_2_gram837_run0.bind (run row27686Orientation.signs 12 0x2165618252a1827186b982a7967287a1873192a0a9809840)) = box27686_2_gram837_run32 := by decide +kernel

private theorem box27686_2_gram837_run : box27686_2_gram836_left.bind (run row27686Orientation.signs 44 0x2165618252a1827186b982a7967287a1873192a0a98098408193769296724081a271973184a092a08490a980a940213091749783807387a1a05187315031327098408193527391435371705191749783807387a175a1a471) = box27686_2_gram837_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x2165618252a1827186b982a7967287a1873192a0a98098408193769296724081a271973184a092a08490a980a940213091749783807387a1a05187315031327098408193527391435371705191749783807387a175a1a471 box27686_2_gram837_run0_eq (box27686_2_gram837_run32_eq)

def box27686_2_gram837 : Tree 12 := .close 44 0x2165618252a1827186b982a7967287a1873192a0a98098408193769296724081a271973184a092a08490a980a940213091749783807387a1a05187315031327098408193527391435371705191749783807387a175a1a471
private theorem box27686_2_gram837_checked : box27686_2_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram836_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram837_run (by decide +kernel)

private def box27686_2_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram836_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_2_gram838_run0 : Option (Grid 12) := box27686_2_gram838_run0Rows.map Grid.ofRows
private theorem box27686_2_gram838_run0_eq : (box27686_2_gram836_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271)) = box27686_2_gram838_run0 := by decide +kernel

private theorem box27686_2_gram838_run : box27686_2_gram836_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271) = box27686_2_gram838_run0 :=
  box27686_2_gram838_run0_eq

def box27686_2_gram838 : Tree 12 := .close 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_2_gram838_checked : box27686_2_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram836_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram838_run (by decide +kernel)

def box27686_2_gram836 : Tree 12 := .split 15 0x9840849384a040319830213084a743a732a7a0738073a371437170313270 1 10 (121365217037355) box27686_2_gram837 box27686_2_gram838
private theorem box27686_2_gram836_checked : box27686_2_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram835_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram836_run box27686_2_gram836_left_eq box27686_2_gram836_right_eq box27686_2_gram837_checked box27686_2_gram838_checked

private def box27686_2_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram835_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a721a761a5a073807397537653a37287a1a27195415431a62184a084902130632032108073914387a2615282a1a2715271a051523150314031602182a098308230213084a743a732a7a0738073a371537175317031))).map Grid.toRows)
private def box27686_2_gram839_run0 : Option (Grid 12) := box27686_2_gram839_run0Rows.map Grid.ofRows
private theorem box27686_2_gram839_run0_eq : (box27686_2_gram835_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a721a761a5a073807397537653a37287a1a27195415431a62184a084902130632032108073914387a2615282a1a2715271a051523150314031602182a098308230213084a743a732a7a0738073a371537175317031)) = box27686_2_gram839_run0 := by decide +kernel

private def box27686_2_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram839_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a721a761a5a073807397537653a37287a1a2719541))).map Grid.toRows)
private def box27686_2_gram839_run32 : Option (Grid 12) := box27686_2_gram839_run32Rows.map Grid.ofRows
private theorem box27686_2_gram839_run32_eq : (box27686_2_gram839_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a721a761a5a073807397537653a37287a1a2719541)) = box27686_2_gram839_run32 := by decide +kernel

private theorem box27686_2_gram839_run : box27686_2_gram835_right.bind (run row27686Orientation.signs 59 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a721a761a5a073807397537653a37287a1a27195415431a62184a084902130632032108073914387a2615282a1a2715271a051523150314031602182a098308230213084a743a732a7a0738073a371537175317031) = box27686_2_gram839_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a721a761a5a073807397537653a37287a1a27195415431a62184a084902130632032108073914387a2615282a1a2715271a051523150314031602182a098308230213084a743a732a7a0738073a371537175317031 box27686_2_gram839_run0_eq (box27686_2_gram839_run32_eq)

def box27686_2_gram839 : Tree 12 := .close 59 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a721a761a5a073807397537653a37287a1a27195415431a62184a084902130632032108073914387a2615282a1a2715271a051523150314031602182a098308230213084a743a732a7a0738073a371537175317031
private theorem box27686_2_gram839_checked : box27686_2_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram835_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram839_run (by decide +kernel)

def box27686_2_gram835 : Tree 12 := .split 19 0xa2714351a0513270923021303210607254717051213032a7a273507375a1a471a37187317031 3 7 (119430307908637) box27686_2_gram836 box27686_2_gram839
private theorem box27686_2_gram835_checked : box27686_2_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram834_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram835_run box27686_2_gram835_left_eq box27686_2_gram835_right_eq box27686_2_gram836_checked box27686_2_gram839_checked

private def box27686_2_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram834_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_2_gram840_run0 : Option (Grid 12) := box27686_2_gram840_run0Rows.map Grid.ofRows
private theorem box27686_2_gram840_run0_eq : (box27686_2_gram834_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_2_gram840_run0 := by decide +kernel

private theorem box27686_2_gram840_run : box27686_2_gram834_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_2_gram840_run0 :=
  box27686_2_gram840_run0_eq

def box27686_2_gram840 : Tree 12 := .close 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_2_gram840_checked : box27686_2_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram834_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram840_run (by decide +kernel)

def box27686_2_gram834 : Tree 12 := .split 0 0x0 1 7 (-33610235685000) box27686_2_gram835 box27686_2_gram840
private theorem box27686_2_gram834_checked : box27686_2_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram833_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram834_run box27686_2_gram834_left_eq box27686_2_gram834_right_eq box27686_2_gram835_checked box27686_2_gram840_checked

private def box27686_2_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram833_right.bind (run row27686Orientation.signs 8 0x2130321021303210213032a7a273a351))).map Grid.toRows)
private def box27686_2_gram841_run0 : Option (Grid 12) := box27686_2_gram841_run0Rows.map Grid.ofRows
private theorem box27686_2_gram841_run0_eq : (box27686_2_gram833_right.bind (run row27686Orientation.signs 8 0x2130321021303210213032a7a273a351)) = box27686_2_gram841_run0 := by decide +kernel

private theorem box27686_2_gram841_run : box27686_2_gram833_right.bind (run row27686Orientation.signs 8 0x2130321021303210213032a7a273a351) = box27686_2_gram841_run0 :=
  box27686_2_gram841_run0_eq

private def box27686_2_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram841_run0 0 0 1 7 (-33610235685000) false).map Grid.toRows)
private def box27686_2_gram841_left : Option (Grid 12) := box27686_2_gram841_leftRows.map Grid.ofRows
private theorem box27686_2_gram841_left_eq : splitChild? row27686Orientation.signs box27686_2_gram841_run0 0 0 1 7 (-33610235685000) false = box27686_2_gram841_left := by decide +kernel

private def box27686_2_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram841_run0 0 0 1 7 (-33610235685000) true).map Grid.toRows)
private def box27686_2_gram841_right : Option (Grid 12) := box27686_2_gram841_rightRows.map Grid.ofRows
private theorem box27686_2_gram841_right_eq : splitChild? row27686Orientation.signs box27686_2_gram841_run0 0 0 1 7 (-33610235685000) true = box27686_2_gram841_right := by decide +kernel

private def box27686_2_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram841_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_2_gram842_run0 : Option (Grid 12) := box27686_2_gram842_run0Rows.map Grid.ofRows
private theorem box27686_2_gram842_run0_eq : (box27686_2_gram841_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210)) = box27686_2_gram842_run0 := by decide +kernel

private theorem box27686_2_gram842_run : box27686_2_gram841_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210) = box27686_2_gram842_run0 :=
  box27686_2_gram842_run0_eq

def box27686_2_gram842 : Tree 12 := .close 11 0x10a3a372a2712130321032a721a7a371a27121303210
private theorem box27686_2_gram842_checked : box27686_2_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram841_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram842_run (by decide +kernel)

private def box27686_2_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram841_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_2_gram843_run0 : Option (Grid 12) := box27686_2_gram843_run0Rows.map Grid.ofRows
private theorem box27686_2_gram843_run0_eq : (box27686_2_gram841_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_2_gram843_run0 := by decide +kernel

private theorem box27686_2_gram843_run : box27686_2_gram841_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_2_gram843_run0 :=
  box27686_2_gram843_run0_eq

def box27686_2_gram843 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_2_gram843_checked : box27686_2_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram841_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram843_run (by decide +kernel)

def box27686_2_gram841 : Tree 12 := .split 8 0x2130321021303210213032a7a273a351 1 7 (-33610235685000) box27686_2_gram842 box27686_2_gram843
private theorem box27686_2_gram841_checked : box27686_2_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram833_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram841_run box27686_2_gram841_left_eq box27686_2_gram841_right_eq box27686_2_gram842_checked box27686_2_gram843_checked

def box27686_2_gram833 : Tree 12 := .split 0 0x0 1 10 (133219048460435) box27686_2_gram834 box27686_2_gram841
private theorem box27686_2_gram833_checked : box27686_2_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram832_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram833_run box27686_2_gram833_left_eq box27686_2_gram833_right_eq box27686_2_gram834_checked box27686_2_gram841_checked

private def box27686_2_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram832_right.bind (run row27686Orientation.signs 16 0x5431321043a7a372a271a45154312130321043a72130a27332108273213032a7))).map Grid.toRows)
private def box27686_2_gram844_run0 : Option (Grid 12) := box27686_2_gram844_run0Rows.map Grid.ofRows
private theorem box27686_2_gram844_run0_eq : (box27686_2_gram832_right.bind (run row27686Orientation.signs 16 0x5431321043a7a372a271a45154312130321043a72130a27332108273213032a7)) = box27686_2_gram844_run0 := by decide +kernel

private theorem box27686_2_gram844_run : box27686_2_gram832_right.bind (run row27686Orientation.signs 16 0x5431321043a7a372a271a45154312130321043a72130a27332108273213032a7) = box27686_2_gram844_run0 :=
  box27686_2_gram844_run0_eq

private def box27686_2_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram844_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram844_left : Option (Grid 12) := box27686_2_gram844_leftRows.map Grid.ofRows
private theorem box27686_2_gram844_left_eq : splitChild? row27686Orientation.signs box27686_2_gram844_run0 0 0 1 10 (133219048460435) false = box27686_2_gram844_left := by decide +kernel

private def box27686_2_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram844_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram844_right : Option (Grid 12) := box27686_2_gram844_rightRows.map Grid.ofRows
private theorem box27686_2_gram844_right_eq : splitChild? row27686Orientation.signs box27686_2_gram844_run0 0 0 1 10 (133219048460435) true = box27686_2_gram844_right := by decide +kernel

private def box27686_2_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram844_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539541543186217621532198a0a980a940983082302130321043a732a761a58073914387a270a2a372a032703282a152a1a271827140515031a621a32153212130321043a732a787a3a372615252a1a271a94154315231a32182302130321043a732a7a271a451a3212130321032a7a271a051a321213032a75043a37275a154a1a271a321))).map Grid.toRows)
private def box27686_2_gram845_run0 : Option (Grid 12) := box27686_2_gram845_run0Rows.map Grid.ofRows
private theorem box27686_2_gram845_run0_eq : (box27686_2_gram844_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539541543186217621532198a0a980a940983082302130321043a732a761a58073914387a270a2a372a032703282a152a1a271827140515031a621a32153212130321043a732a787a3a372615252a1a271a94154315231a32182302130321043a732a7a271a451a3212130321032a7a271a051a321213032a75043a37275a154a1a271a321)) = box27686_2_gram845_run0 := by decide +kernel

private def box27686_2_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram845_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539541543186217621532198a0a980a940983082302130321043a732a761a58073914387a270a2a372a032703282a152a1a271827140515031a621a32153212130321043a7))).map Grid.toRows)
private def box27686_2_gram845_run32 : Option (Grid 12) := box27686_2_gram845_run32Rows.map Grid.ofRows
private theorem box27686_2_gram845_run32_eq : (box27686_2_gram845_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539541543186217621532198a0a980a940983082302130321043a732a761a58073914387a270a2a372a032703282a152a1a271827140515031a621a32153212130321043a7)) = box27686_2_gram845_run32 := by decide +kernel

private def box27686_2_gram845_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram845_run32.bind (run row27686Orientation.signs 7 0x86b996b898b69675975395415431))).map Grid.toRows)
private def box27686_2_gram845_run64 : Option (Grid 12) := box27686_2_gram845_run64Rows.map Grid.ofRows
private theorem box27686_2_gram845_run64_eq : (box27686_2_gram845_run32.bind (run row27686Orientation.signs 7 0x86b996b898b69675975395415431)) = box27686_2_gram845_run64 := by decide +kernel

private theorem box27686_2_gram845_run : box27686_2_gram844_left.bind (run row27686Orientation.signs 71 0x86b996b898b6967597539541543186217621532198a0a980a940983082302130321043a732a761a58073914387a270a2a372a032703282a152a1a271827140515031a621a32153212130321043a732a787a3a372615252a1a271a94154315231a32182302130321043a732a7a271a451a3212130321032a7a271a051a321213032a75043a37275a154a1a271a321) = box27686_2_gram845_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x86b996b898b6967597539541543186217621532198a0a980a940983082302130321043a732a761a58073914387a270a2a372a032703282a152a1a271827140515031a621a32153212130321043a732a787a3a372615252a1a271a94154315231a32182302130321043a732a7a271a451a3212130321032a7a271a051a321213032a75043a37275a154a1a271a321 box27686_2_gram845_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x86b996b898b6967597539541543186217621532198a0a980a940983082302130321043a732a761a58073914387a270a2a372a032703282a152a1a271827140515031a621a32153212130321043a7 box27686_2_gram845_run32_eq (box27686_2_gram845_run64_eq))

def box27686_2_gram845 : Tree 12 := .close 71 0x86b996b898b6967597539541543186217621532198a0a980a940983082302130321043a732a761a58073914387a270a2a372a032703282a152a1a271827140515031a621a32153212130321043a732a787a3a372615252a1a271a94154315231a32182302130321043a732a7a271a451a3212130321032a7a271a051a321213032a75043a37275a154a1a271a321
private theorem box27686_2_gram845_checked : box27686_2_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram844_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram845_run (by decide +kernel)

private def box27686_2_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram844_right.bind (run row27686Orientation.signs 8 0xa251a2415231213042a732a7a451a351))).map Grid.toRows)
private def box27686_2_gram846_run0 : Option (Grid 12) := box27686_2_gram846_run0Rows.map Grid.ofRows
private theorem box27686_2_gram846_run0_eq : (box27686_2_gram844_right.bind (run row27686Orientation.signs 8 0xa251a2415231213042a732a7a451a351)) = box27686_2_gram846_run0 := by decide +kernel

private theorem box27686_2_gram846_run : box27686_2_gram844_right.bind (run row27686Orientation.signs 8 0xa251a2415231213042a732a7a451a351) = box27686_2_gram846_run0 :=
  box27686_2_gram846_run0_eq

def box27686_2_gram846 : Tree 12 := .close 8 0xa251a2415231213042a732a7a451a351
private theorem box27686_2_gram846_checked : box27686_2_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram844_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram846_run (by decide +kernel)

def box27686_2_gram844 : Tree 12 := .split 16 0x5431321043a7a372a271a45154312130321043a72130a27332108273213032a7 1 10 (133219048460435) box27686_2_gram845 box27686_2_gram846
private theorem box27686_2_gram844_checked : box27686_2_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram832_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram844_run box27686_2_gram844_left_eq box27686_2_gram844_right_eq box27686_2_gram845_checked box27686_2_gram846_checked

def box27686_2_gram832 : Tree 12 := .split 0 0x0 3 7 (131560554921533) box27686_2_gram833 box27686_2_gram844
private theorem box27686_2_gram832_checked : box27686_2_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram824_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram832_run box27686_2_gram832_left_eq box27686_2_gram832_right_eq box27686_2_gram833_checked box27686_2_gram844_checked

def box27686_2_gram824 : Tree 12 := .split 0 0x0 1 7 (-52539737140360) box27686_2_gram825 box27686_2_gram832
private theorem box27686_2_gram824_checked : box27686_2_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram823_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram824_run box27686_2_gram824_left_eq box27686_2_gram824_right_eq box27686_2_gram825_checked box27686_2_gram832_checked

private def box27686_2_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram823_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_2_gram847_run0 : Option (Grid 12) := box27686_2_gram847_run0Rows.map Grid.ofRows
private theorem box27686_2_gram847_run0_eq : (box27686_2_gram823_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_2_gram847_run0 := by decide +kernel

private theorem box27686_2_gram847_run : box27686_2_gram823_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_2_gram847_run0 :=
  box27686_2_gram847_run0_eq

def box27686_2_gram847 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_2_gram847_checked : box27686_2_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram823_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram847_run (by decide +kernel)

def box27686_2_gram823 : Tree 12 := .split 0 0x0 1 10 (156926711306594) box27686_2_gram824 box27686_2_gram847
private theorem box27686_2_gram823_checked : box27686_2_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram822_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram823_run box27686_2_gram823_left_eq box27686_2_gram823_right_eq box27686_2_gram824_checked box27686_2_gram847_checked

private def box27686_2_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram822_right.bind (run row27686Orientation.signs 3 0x703171a57531))).map Grid.toRows)
private def box27686_2_gram848_run0 : Option (Grid 12) := box27686_2_gram848_run0Rows.map Grid.ofRows
private theorem box27686_2_gram848_run0_eq : (box27686_2_gram822_right.bind (run row27686Orientation.signs 3 0x703171a57531)) = box27686_2_gram848_run0 := by decide +kernel

private theorem box27686_2_gram848_run : box27686_2_gram822_right.bind (run row27686Orientation.signs 3 0x703171a57531) = box27686_2_gram848_run0 :=
  box27686_2_gram848_run0_eq

def box27686_2_gram848 : Tree 12 := .close 3 0x703171a57531
private theorem box27686_2_gram848_checked : box27686_2_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram822_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram848_run (by decide +kernel)

def box27686_2_gram822 : Tree 12 := .split 0 0x0 3 7 (155821048947326) box27686_2_gram823 box27686_2_gram848
private theorem box27686_2_gram822_checked : box27686_2_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram820_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram822_run box27686_2_gram822_left_eq box27686_2_gram822_right_eq box27686_2_gram823_checked box27686_2_gram848_checked

def box27686_2_gram820 : Tree 12 := .split 1 0xa351 1 7 (-90398740051079) box27686_2_gram821 box27686_2_gram822
theorem box27686_2_gram820_checked : box27686_2_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram766_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram820_run box27686_2_gram820_left_eq box27686_2_gram820_right_eq box27686_2_gram821_checked box27686_2_gram822_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
