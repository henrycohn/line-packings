module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram822_run : box27686_7_gram821_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram821_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram821_left

private def box27686_7_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram821_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram822_left : Option (Grid 12) := box27686_7_gram822_leftRows.map Grid.ofRows
private theorem box27686_7_gram822_left_eq : splitChild? row27686Orientation.signs box27686_7_gram821_left 0 0 1 7 (-87828585099818) false = box27686_7_gram822_left := by decide +kernel

private def box27686_7_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram821_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram822_right : Option (Grid 12) := box27686_7_gram822_rightRows.map Grid.ofRows
private theorem box27686_7_gram822_right_eq : splitChild? row27686Orientation.signs box27686_7_gram821_left 0 0 1 7 (-87828585099818) true = box27686_7_gram822_right := by decide +kernel

private def box27686_7_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram822_left.bind (run row27686Orientation.signs 8 0x4351a9745073a4715471437175317031))).map Grid.toRows)
private def box27686_7_gram823_run0 : Option (Grid 12) := box27686_7_gram823_run0Rows.map Grid.ofRows
private theorem box27686_7_gram823_run0_eq : (box27686_7_gram822_left.bind (run row27686Orientation.signs 8 0x4351a9745073a4715471437175317031)) = box27686_7_gram823_run0 := by decide +kernel

private theorem box27686_7_gram823_run : box27686_7_gram822_left.bind (run row27686Orientation.signs 8 0x4351a9745073a4715471437175317031) = box27686_7_gram823_run0 :=
  box27686_7_gram823_run0_eq

private def box27686_7_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram823_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram823_left : Option (Grid 12) := box27686_7_gram823_leftRows.map Grid.ofRows
private theorem box27686_7_gram823_left_eq : splitChild? row27686Orientation.signs box27686_7_gram823_run0 0 0 1 10 (134803401766387) false = box27686_7_gram823_left := by decide +kernel

private def box27686_7_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram823_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram823_right : Option (Grid 12) := box27686_7_gram823_rightRows.map Grid.ofRows
private theorem box27686_7_gram823_right_eq : splitChild? row27686Orientation.signs box27686_7_gram823_run0 0 0 1 10 (134803401766387) true = box27686_7_gram823_right := by decide +kernel

private def box27686_7_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram823_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051))).map Grid.toRows)
private def box27686_7_gram824_run0 : Option (Grid 12) := box27686_7_gram824_run0Rows.map Grid.ofRows
private theorem box27686_7_gram824_run0_eq : (box27686_7_gram823_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051)) = box27686_7_gram824_run0 := by decide +kernel

private theorem box27686_7_gram824_run : box27686_7_gram823_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051) = box27686_7_gram824_run0 :=
  box27686_7_gram824_run0_eq

private def box27686_7_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram824_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram824_left : Option (Grid 12) := box27686_7_gram824_leftRows.map Grid.ofRows
private theorem box27686_7_gram824_left_eq : splitChild? row27686Orientation.signs box27686_7_gram824_run0 0 0 3 7 (72573870776630) false = box27686_7_gram824_left := by decide +kernel

private def box27686_7_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram824_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram824_right : Option (Grid 12) := box27686_7_gram824_rightRows.map Grid.ofRows
private theorem box27686_7_gram824_right_eq : splitChild? row27686Orientation.signs box27686_7_gram824_run0 0 0 3 7 (72573870776630) true = box27686_7_gram824_right := by decide +kernel

private def box27686_7_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram824_left.bind (run row27686Orientation.signs 32 0xa094a983a341a49090a8a398a9838073a34198a087a0a490a980a94080a4a0848493807398a087a084a0984084a58493a9838573807387a0983080735431403187a0a940a073807343717031))).map Grid.toRows)
private def box27686_7_gram825_run0 : Option (Grid 12) := box27686_7_gram825_run0Rows.map Grid.ofRows
private theorem box27686_7_gram825_run0_eq : (box27686_7_gram824_left.bind (run row27686Orientation.signs 32 0xa094a983a341a49090a8a398a9838073a34198a087a0a490a980a94080a4a0848493807398a087a084a0984084a58493a9838573807387a0983080735431403187a0a940a073807343717031)) = box27686_7_gram825_run0 := by decide +kernel

private def box27686_7_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram825_run0.bind (run row27686Orientation.signs 6 0xa094a983a341a49090a8a398))).map Grid.toRows)
private def box27686_7_gram825_run32 : Option (Grid 12) := box27686_7_gram825_run32Rows.map Grid.ofRows
private theorem box27686_7_gram825_run32_eq : (box27686_7_gram825_run0.bind (run row27686Orientation.signs 6 0xa094a983a341a49090a8a398)) = box27686_7_gram825_run32 := by decide +kernel

private theorem box27686_7_gram825_run : box27686_7_gram824_left.bind (run row27686Orientation.signs 38 0xa094a983a341a49090a8a398a9838073a34198a087a0a490a980a94080a4a0848493807398a087a084a0984084a58493a9838573807387a0983080735431403187a0a940a073807343717031) = box27686_7_gram825_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa094a983a341a49090a8a398a9838073a34198a087a0a490a980a94080a4a0848493807398a087a084a0984084a58493a9838573807387a0983080735431403187a0a940a073807343717031 box27686_7_gram825_run0_eq (box27686_7_gram825_run32_eq)

def box27686_7_gram825 : Tree 12 := .close 38 0xa094a983a341a49090a8a398a9838073a34198a087a0a490a980a94080a4a0848493807398a087a084a0984084a58493a9838573807387a0983080735431403187a0a940a073807343717031
private theorem box27686_7_gram825_checked : box27686_7_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram824_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram825_run (by decide +kernel)

private def box27686_7_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram824_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031))).map Grid.toRows)
private def box27686_7_gram826_run0 : Option (Grid 12) := box27686_7_gram826_run0Rows.map Grid.ofRows
private theorem box27686_7_gram826_run0_eq : (box27686_7_gram824_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031)) = box27686_7_gram826_run0 := by decide +kernel

private theorem box27686_7_gram826_run : box27686_7_gram824_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031) = box27686_7_gram826_run0 :=
  box27686_7_gram826_run0_eq

def box27686_7_gram826 : Tree 12 := .close 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031
private theorem box27686_7_gram826_checked : box27686_7_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram824_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram826_run (by decide +kernel)

def box27686_7_gram824 : Tree 12 := .split 7 0xa3414031435175a154a1a471a051 3 7 (72573870776630) box27686_7_gram825 box27686_7_gram826
private theorem box27686_7_gram824_checked : box27686_7_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram823_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram824_run box27686_7_gram824_left_eq box27686_7_gram824_right_eq box27686_7_gram825_checked box27686_7_gram826_checked

private def box27686_7_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram823_right.bind (run row27686Orientation.signs 28 0x98a0a940a983a0738073a341403198a087a3a98380734351a3419830a37587a380a3547153714351a940a375a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_7_gram827_run0 : Option (Grid 12) := box27686_7_gram827_run0Rows.map Grid.ofRows
private theorem box27686_7_gram827_run0_eq : (box27686_7_gram823_right.bind (run row27686Orientation.signs 28 0x98a0a940a983a0738073a341403198a087a3a98380734351a3419830a37587a380a3547153714351a940a375a07375a154a1a471a051a341)) = box27686_7_gram827_run0 := by decide +kernel

private theorem box27686_7_gram827_run : box27686_7_gram823_right.bind (run row27686Orientation.signs 28 0x98a0a940a983a0738073a341403198a087a3a98380734351a3419830a37587a380a3547153714351a940a375a07375a154a1a471a051a341) = box27686_7_gram827_run0 :=
  box27686_7_gram827_run0_eq

private def box27686_7_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram827_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram827_left : Option (Grid 12) := box27686_7_gram827_leftRows.map Grid.ofRows
private theorem box27686_7_gram827_left_eq : splitChild? row27686Orientation.signs box27686_7_gram827_run0 0 0 3 7 (72573870776630) false = box27686_7_gram827_left := by decide +kernel

private def box27686_7_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram827_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram827_right : Option (Grid 12) := box27686_7_gram827_rightRows.map Grid.ofRows
private theorem box27686_7_gram827_right_eq : splitChild? row27686Orientation.signs box27686_7_gram827_run0 0 0 3 7 (72573870776630) true = box27686_7_gram827_right := by decide +kernel

private def box27686_7_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram827_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7815371874132a08490b398b198a375b184917498a387a375a390a3b7938493b1938193a9839783a2739173a0738073a341403184a032a08490a940b39843a7a375917498a397a387a375a3a273a0735371a490))).map Grid.toRows)
private def box27686_7_gram828_run0 : Option (Grid 12) := box27686_7_gram828_run0Rows.map Grid.ofRows
private theorem box27686_7_gram828_run0_eq : (box27686_7_gram827_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7815371874132a08490b398b198a375b184917498a387a375a390a3b7938493b1938193a9839783a2739173a0738073a341403184a032a08490a940b39843a7a375917498a397a387a375a3a273a0735371a490)) = box27686_7_gram828_run0 := by decide +kernel

private def box27686_7_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram828_run0.bind (run row27686Orientation.signs 17 0x52b6b265b2a3b573a2735273ba81b7815371874132a08490b398b198a375b1849174))).map Grid.toRows)
private def box27686_7_gram828_run32 : Option (Grid 12) := box27686_7_gram828_run32Rows.map Grid.ofRows
private theorem box27686_7_gram828_run32_eq : (box27686_7_gram828_run0.bind (run row27686Orientation.signs 17 0x52b6b265b2a3b573a2735273ba81b7815371874132a08490b398b198a375b1849174)) = box27686_7_gram828_run32 := by decide +kernel

private theorem box27686_7_gram828_run : box27686_7_gram827_left.bind (run row27686Orientation.signs 49 0x52b6b265b2a3b573a2735273ba81b7815371874132a08490b398b198a375b184917498a387a375a390a3b7938493b1938193a9839783a2739173a0738073a341403184a032a08490a940b39843a7a375917498a397a387a375a3a273a0735371a490) = box27686_7_gram828_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b265b2a3b573a2735273ba81b7815371874132a08490b398b198a375b184917498a387a375a390a3b7938493b1938193a9839783a2739173a0738073a341403184a032a08490a940b39843a7a375917498a397a387a375a3a273a0735371a490 box27686_7_gram828_run0_eq (box27686_7_gram828_run32_eq)

def box27686_7_gram828 : Tree 12 := .close 49 0x52b6b265b2a3b573a2735273ba81b7815371874132a08490b398b198a375b184917498a387a375a390a3b7938493b1938193a9839783a2739173a0738073a341403184a032a08490a940b39843a7a375917498a397a387a375a3a273a0735371a490
private theorem box27686_7_gram828_checked : box27686_7_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram827_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram828_run (by decide +kernel)

private def box27686_7_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram827_right.bind (run row27686Orientation.signs 4 0xa17575a353717531))).map Grid.toRows)
private def box27686_7_gram829_run0 : Option (Grid 12) := box27686_7_gram829_run0Rows.map Grid.ofRows
private theorem box27686_7_gram829_run0_eq : (box27686_7_gram827_right.bind (run row27686Orientation.signs 4 0xa17575a353717531)) = box27686_7_gram829_run0 := by decide +kernel

private theorem box27686_7_gram829_run : box27686_7_gram827_right.bind (run row27686Orientation.signs 4 0xa17575a353717531) = box27686_7_gram829_run0 :=
  box27686_7_gram829_run0_eq

def box27686_7_gram829 : Tree 12 := .close 4 0xa17575a353717531
private theorem box27686_7_gram829_checked : box27686_7_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram827_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram829_run (by decide +kernel)

def box27686_7_gram827 : Tree 12 := .split 28 0x98a0a940a983a0738073a341403198a087a3a98380734351a3419830a37587a380a3547153714351a940a375a07375a154a1a471a051a341 3 7 (72573870776630) box27686_7_gram828 box27686_7_gram829
private theorem box27686_7_gram827_checked : box27686_7_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram823_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram827_run box27686_7_gram827_left_eq box27686_7_gram827_right_eq box27686_7_gram828_checked box27686_7_gram829_checked

def box27686_7_gram823 : Tree 12 := .split 8 0x4351a9745073a4715471437175317031 1 10 (134803401766387) box27686_7_gram824 box27686_7_gram827
private theorem box27686_7_gram823_checked : box27686_7_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram822_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram823_run box27686_7_gram823_left_eq box27686_7_gram823_right_eq box27686_7_gram824_checked box27686_7_gram827_checked

private def box27686_7_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram822_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031))).map Grid.toRows)
private def box27686_7_gram830_run0 : Option (Grid 12) := box27686_7_gram830_run0Rows.map Grid.ofRows
private theorem box27686_7_gram830_run0_eq : (box27686_7_gram822_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031)) = box27686_7_gram830_run0 := by decide +kernel

private theorem box27686_7_gram830_run : box27686_7_gram822_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031) = box27686_7_gram830_run0 :=
  box27686_7_gram830_run0_eq

private def box27686_7_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram830_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram830_left : Option (Grid 12) := box27686_7_gram830_leftRows.map Grid.ofRows
private theorem box27686_7_gram830_left_eq : splitChild? row27686Orientation.signs box27686_7_gram830_run0 0 0 1 10 (134803401766387) false = box27686_7_gram830_left := by decide +kernel

private def box27686_7_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram830_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram830_right : Option (Grid 12) := box27686_7_gram830_rightRows.map Grid.ofRows
private theorem box27686_7_gram830_right_eq : splitChild? row27686Orientation.signs box27686_7_gram830_run0 0 0 1 10 (134803401766387) true = box27686_7_gram830_right := by decide +kernel

private def box27686_7_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram830_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_7_gram831_run0 : Option (Grid 12) := box27686_7_gram831_run0Rows.map Grid.ofRows
private theorem box27686_7_gram831_run0_eq : (box27686_7_gram830_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_7_gram831_run0 := by decide +kernel

private theorem box27686_7_gram831_run : box27686_7_gram830_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_7_gram831_run0 :=
  box27686_7_gram831_run0_eq

private def box27686_7_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram831_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram831_left : Option (Grid 12) := box27686_7_gram831_leftRows.map Grid.ofRows
private theorem box27686_7_gram831_left_eq : splitChild? row27686Orientation.signs box27686_7_gram831_run0 0 0 3 7 (72573870776630) false = box27686_7_gram831_left := by decide +kernel

private def box27686_7_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram831_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram831_right : Option (Grid 12) := box27686_7_gram831_rightRows.map Grid.ofRows
private theorem box27686_7_gram831_right_eq : splitChild? row27686Orientation.signs box27686_7_gram831_run0 0 0 3 7 (72573870776630) true = box27686_7_gram831_right := by decide +kernel

private def box27686_7_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram831_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_7_gram832_run0 : Option (Grid 12) := box27686_7_gram832_run0Rows.map Grid.ofRows
private theorem box27686_7_gram832_run0_eq : (box27686_7_gram831_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_7_gram832_run0 := by decide +kernel

private theorem box27686_7_gram832_run : box27686_7_gram831_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_7_gram832_run0 :=
  box27686_7_gram832_run0_eq

private def box27686_7_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram832_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram832_left : Option (Grid 12) := box27686_7_gram832_leftRows.map Grid.ofRows
private theorem box27686_7_gram832_left_eq : splitChild? row27686Orientation.signs box27686_7_gram832_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram832_left := by decide +kernel

private def box27686_7_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram832_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram832_right : Option (Grid 12) := box27686_7_gram832_rightRows.map Grid.ofRows
private theorem box27686_7_gram832_right_eq : splitChild? row27686Orientation.signs box27686_7_gram832_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram832_right := by decide +kernel

private def box27686_7_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram832_left.bind (run row27686Orientation.signs 27 0x913090a4a084917497a38493a983a341403198a084a0a9409840843080a38493a983a073985395439143a4715471a371537143717031))).map Grid.toRows)
private def box27686_7_gram833_run0 : Option (Grid 12) := box27686_7_gram833_run0Rows.map Grid.ofRows
private theorem box27686_7_gram833_run0_eq : (box27686_7_gram832_left.bind (run row27686Orientation.signs 27 0x913090a4a084917497a38493a983a341403198a084a0a9409840843080a38493a983a073985395439143a4715471a371537143717031)) = box27686_7_gram833_run0 := by decide +kernel

private theorem box27686_7_gram833_run : box27686_7_gram832_left.bind (run row27686Orientation.signs 27 0x913090a4a084917497a38493a983a341403198a084a0a9409840843080a38493a983a073985395439143a4715471a371537143717031) = box27686_7_gram833_run0 :=
  box27686_7_gram833_run0_eq

def box27686_7_gram833 : Tree 12 := .close 27 0x913090a4a084917497a38493a983a341403198a084a0a9409840843080a38493a983a073985395439143a4715471a371537143717031
private theorem box27686_7_gram833_checked : box27686_7_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram832_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram833_run (by decide +kernel)

private def box27686_7_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram832_right.bind (run row27686Orientation.signs 32 0x91839873917381a79174978387a1874184a781939873874184a0a490a9409740914087a38493a983a07380739871a3414031974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_7_gram834_run0 : Option (Grid 12) := box27686_7_gram834_run0Rows.map Grid.ofRows
private theorem box27686_7_gram834_run0_eq : (box27686_7_gram832_right.bind (run row27686Orientation.signs 32 0x91839873917381a79174978387a1874184a781939873874184a0a490a9409740914087a38493a983a07380739871a3414031974087a39143a471a371437197317031)) = box27686_7_gram834_run0 := by decide +kernel

private def box27686_7_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram834_run0.bind (run row27686Orientation.signs 1 0x9183))).map Grid.toRows)
private def box27686_7_gram834_run32 : Option (Grid 12) := box27686_7_gram834_run32Rows.map Grid.ofRows
private theorem box27686_7_gram834_run32_eq : (box27686_7_gram834_run0.bind (run row27686Orientation.signs 1 0x9183)) = box27686_7_gram834_run32 := by decide +kernel

private theorem box27686_7_gram834_run : box27686_7_gram832_right.bind (run row27686Orientation.signs 33 0x91839873917381a79174978387a1874184a781939873874184a0a490a9409740914087a38493a983a07380739871a3414031974087a39143a471a371437197317031) = box27686_7_gram834_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x91839873917381a79174978387a1874184a781939873874184a0a490a9409740914087a38493a983a07380739871a3414031974087a39143a471a371437197317031 box27686_7_gram834_run0_eq (box27686_7_gram834_run32_eq)

def box27686_7_gram834 : Tree 12 := .close 33 0x91839873917381a79174978387a1874184a781939873874184a0a490a9409740914087a38493a983a07380739871a3414031974087a39143a471a371437197317031
private theorem box27686_7_gram834_checked : box27686_7_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram832_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram834_run (by decide +kernel)

def box27686_7_gram832 : Tree 12 := .split 3 0x403191434371 1 7 (-76084880933175) box27686_7_gram833 box27686_7_gram834
private theorem box27686_7_gram832_checked : box27686_7_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram831_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram832_run box27686_7_gram832_left_eq box27686_7_gram832_right_eq box27686_7_gram833_checked box27686_7_gram834_checked

private def box27686_7_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram831_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_7_gram835_run0 : Option (Grid 12) := box27686_7_gram835_run0Rows.map Grid.ofRows
private theorem box27686_7_gram835_run0_eq : (box27686_7_gram831_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_7_gram835_run0 := by decide +kernel

private theorem box27686_7_gram835_run : box27686_7_gram831_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_7_gram835_run0 :=
  box27686_7_gram835_run0_eq

private def box27686_7_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram835_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram835_left : Option (Grid 12) := box27686_7_gram835_leftRows.map Grid.ofRows
private theorem box27686_7_gram835_left_eq : splitChild? row27686Orientation.signs box27686_7_gram835_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram835_left := by decide +kernel

private def box27686_7_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram835_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram835_right : Option (Grid 12) := box27686_7_gram835_rightRows.map Grid.ofRows
private theorem box27686_7_gram835_right_eq : splitChild? row27686Orientation.signs box27686_7_gram835_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram835_right := by decide +kernel

private def box27686_7_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram835_left.bind (run row27686Orientation.signs 22 0xa083a341a490a98080a4a08484938073403198a084a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_7_gram836_run0 : Option (Grid 12) := box27686_7_gram836_run0Rows.map Grid.ofRows
private theorem box27686_7_gram836_run0_eq : (box27686_7_gram835_left.bind (run row27686Orientation.signs 22 0xa083a341a490a98080a4a08484938073403198a084a0a940984084a787a380a38493a073a471a37143717031)) = box27686_7_gram836_run0 := by decide +kernel

private theorem box27686_7_gram836_run : box27686_7_gram835_left.bind (run row27686Orientation.signs 22 0xa083a341a490a98080a4a08484938073403198a084a0a940984084a787a380a38493a073a471a37143717031) = box27686_7_gram836_run0 :=
  box27686_7_gram836_run0_eq

def box27686_7_gram836 : Tree 12 := .close 22 0xa083a341a490a98080a4a08484938073403198a084a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_7_gram836_checked : box27686_7_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram835_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram836_run (by decide +kernel)

private def box27686_7_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram835_right.bind (run row27686Orientation.signs 32 0x87a1874184a0a4908490a1908190a980984090a884a781a780a4a08491749783807387a1874184a0a490a980a940a0848193807387a198a084938193a9838073403198a084a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_7_gram837_run0 : Option (Grid 12) := box27686_7_gram837_run0Rows.map Grid.ofRows
private theorem box27686_7_gram837_run0_eq : (box27686_7_gram835_right.bind (run row27686Orientation.signs 32 0x87a1874184a0a4908490a1908190a980984090a884a781a780a4a08491749783807387a1874184a0a490a980a940a0848193807387a198a084938193a9838073403198a084a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_7_gram837_run0 := by decide +kernel

private def box27686_7_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram837_run0.bind (run row27686Orientation.signs 15 0x87a1874184a0a4908490a1908190a980984090a884a781a780a4a0849174))).map Grid.toRows)
private def box27686_7_gram837_run32 : Option (Grid 12) := box27686_7_gram837_run32Rows.map Grid.ofRows
private theorem box27686_7_gram837_run32_eq : (box27686_7_gram837_run0.bind (run row27686Orientation.signs 15 0x87a1874184a0a4908490a1908190a980984090a884a781a780a4a0849174)) = box27686_7_gram837_run32 := by decide +kernel

private theorem box27686_7_gram837_run : box27686_7_gram835_right.bind (run row27686Orientation.signs 47 0x87a1874184a0a4908490a1908190a980984090a884a781a780a4a08491749783807387a1874184a0a490a980a940a0848193807387a198a084938193a9838073403198a084a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_7_gram837_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x87a1874184a0a4908490a1908190a980984090a884a781a780a4a08491749783807387a1874184a0a490a980a940a0848193807387a198a084938193a9838073403198a084a0a940984084a787a380a38493a0739143a471a37143717031 box27686_7_gram837_run0_eq (box27686_7_gram837_run32_eq)

def box27686_7_gram837 : Tree 12 := .close 47 0x87a1874184a0a4908490a1908190a980984090a884a781a780a4a08491749783807387a1874184a0a490a980a940a0848193807387a198a084938193a9838073403198a084a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_7_gram837_checked : box27686_7_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram835_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram837_run (by decide +kernel)

def box27686_7_gram835 : Tree 12 := .split 2 0x40314371 1 7 (-76084880933175) box27686_7_gram836 box27686_7_gram837
private theorem box27686_7_gram835_checked : box27686_7_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram831_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram835_run box27686_7_gram835_left_eq box27686_7_gram835_right_eq box27686_7_gram836_checked box27686_7_gram837_checked

def box27686_7_gram831 : Tree 12 := .split 3 0xa051507375a1 3 7 (72573870776630) box27686_7_gram832 box27686_7_gram835
private theorem box27686_7_gram831_checked : box27686_7_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram830_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram831_run box27686_7_gram831_left_eq box27686_7_gram831_right_eq box27686_7_gram832_checked box27686_7_gram835_checked

private def box27686_7_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram830_right.bind (run row27686Orientation.signs 3 0x923061a575a1))).map Grid.toRows)
private def box27686_7_gram838_run0 : Option (Grid 12) := box27686_7_gram838_run0Rows.map Grid.ofRows
private theorem box27686_7_gram838_run0_eq : (box27686_7_gram830_right.bind (run row27686Orientation.signs 3 0x923061a575a1)) = box27686_7_gram838_run0 := by decide +kernel

private theorem box27686_7_gram838_run : box27686_7_gram830_right.bind (run row27686Orientation.signs 3 0x923061a575a1) = box27686_7_gram838_run0 :=
  box27686_7_gram838_run0_eq

private def box27686_7_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram838_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram838_left : Option (Grid 12) := box27686_7_gram838_leftRows.map Grid.ofRows
private theorem box27686_7_gram838_left_eq : splitChild? row27686Orientation.signs box27686_7_gram838_run0 0 0 3 7 (72573870776630) false = box27686_7_gram838_left := by decide +kernel

private def box27686_7_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram838_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram838_right : Option (Grid 12) := box27686_7_gram838_rightRows.map Grid.ofRows
private theorem box27686_7_gram838_right_eq : splitChild? row27686Orientation.signs box27686_7_gram838_run0 0 0 3 7 (72573870776630) true = box27686_7_gram838_right := by decide +kernel

private theorem box27686_7_gram839_run : box27686_7_gram838_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram838_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram838_left

private def box27686_7_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram838_left 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram839_left : Option (Grid 12) := box27686_7_gram839_leftRows.map Grid.ofRows
private theorem box27686_7_gram839_left_eq : splitChild? row27686Orientation.signs box27686_7_gram838_left 0 0 1 7 (-76084880933175) false = box27686_7_gram839_left := by decide +kernel

private def box27686_7_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram838_left 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram839_right : Option (Grid 12) := box27686_7_gram839_rightRows.map Grid.ofRows
private theorem box27686_7_gram839_right_eq : splitChild? row27686Orientation.signs box27686_7_gram838_left 0 0 1 7 (-76084880933175) true = box27686_7_gram839_right := by decide +kernel

private def box27686_7_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram839_left.bind (run row27686Orientation.signs 22 0x87938493a9409840974084a787a38493a3414031a0738073507398539543a4715471a3715371437197317031))).map Grid.toRows)
private def box27686_7_gram840_run0 : Option (Grid 12) := box27686_7_gram840_run0Rows.map Grid.ofRows
private theorem box27686_7_gram840_run0_eq : (box27686_7_gram839_left.bind (run row27686Orientation.signs 22 0x87938493a9409840974084a787a38493a3414031a0738073507398539543a4715471a3715371437197317031)) = box27686_7_gram840_run0 := by decide +kernel

private theorem box27686_7_gram840_run : box27686_7_gram839_left.bind (run row27686Orientation.signs 22 0x87938493a9409840974084a787a38493a3414031a0738073507398539543a4715471a3715371437197317031) = box27686_7_gram840_run0 :=
  box27686_7_gram840_run0_eq

private def box27686_7_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram840_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram840_left : Option (Grid 12) := box27686_7_gram840_leftRows.map Grid.ofRows
private theorem box27686_7_gram840_left_eq : splitChild? row27686Orientation.signs box27686_7_gram840_run0 0 0 1 10 (146547105933030) false = box27686_7_gram840_left := by decide +kernel

private def box27686_7_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram840_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram840_right : Option (Grid 12) := box27686_7_gram840_rightRows.map Grid.ofRows
private theorem box27686_7_gram840_right_eq : splitChild? row27686Orientation.signs box27686_7_gram840_run0 0 0 1 10 (146547105933030) true = box27686_7_gram840_right := by decide +kernel

private def box27686_7_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram840_left.bind (run row27686Orientation.signs 12 0x93a8a39898a3a983a940984084a787a3a073a471a051a341))).map Grid.toRows)
private def box27686_7_gram841_run0 : Option (Grid 12) := box27686_7_gram841_run0Rows.map Grid.ofRows
private theorem box27686_7_gram841_run0_eq : (box27686_7_gram840_left.bind (run row27686Orientation.signs 12 0x93a8a39898a3a983a940984084a787a3a073a471a051a341)) = box27686_7_gram841_run0 := by decide +kernel

private theorem box27686_7_gram841_run : box27686_7_gram840_left.bind (run row27686Orientation.signs 12 0x93a8a39898a3a983a940984084a787a3a073a471a051a341) = box27686_7_gram841_run0 :=
  box27686_7_gram841_run0_eq

def box27686_7_gram841 : Tree 12 := .close 12 0x93a8a39898a3a983a940984084a787a3a073a471a051a341
private theorem box27686_7_gram841_checked : box27686_7_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram840_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram841_run (by decide +kernel)

private def box27686_7_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram840_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b79292a032a0b3a9b398b79490a3a9839783a273a34132a0a940984084a743a787a390a380a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_7_gram842_run0 : Option (Grid 12) := box27686_7_gram842_run0Rows.map Grid.ofRows
private theorem box27686_7_gram842_run0_eq : (box27686_7_gram840_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b79292a032a0b3a9b398b79490a3a9839783a273a34132a0a940984084a743a787a390a380a3a983a273a07375a1a471a051a341)) = box27686_7_gram842_run0 := by decide +kernel

private theorem box27686_7_gram842_run : box27686_7_gram840_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b79292a032a0b3a9b398b79490a3a9839783a273a34132a0a940984084a743a787a390a380a3a983a273a07375a1a471a051a341) = box27686_7_gram842_run0 :=
  box27686_7_gram842_run0_eq

def box27686_7_gram842 : Tree 12 := .close 31 0x52b6b2a3b573a2735273b79292a032a0b3a9b398b79490a3a9839783a273a34132a0a940984084a743a787a390a380a3a983a273a07375a1a471a051a341
private theorem box27686_7_gram842_checked : box27686_7_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram840_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram842_run (by decide +kernel)

def box27686_7_gram840 : Tree 12 := .split 22 0x87938493a9409840974084a787a38493a3414031a0738073507398539543a4715471a3715371437197317031 1 10 (146547105933030) box27686_7_gram841 box27686_7_gram842
private theorem box27686_7_gram840_checked : box27686_7_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram839_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram840_run box27686_7_gram840_left_eq box27686_7_gram840_right_eq box27686_7_gram841_checked box27686_7_gram842_checked

private def box27686_7_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram839_right.bind (run row27686Orientation.signs 15 0x637276a250319740a2735371a34140313270507375a1a471437197317031))).map Grid.toRows)
private def box27686_7_gram843_run0 : Option (Grid 12) := box27686_7_gram843_run0Rows.map Grid.ofRows
private theorem box27686_7_gram843_run0_eq : (box27686_7_gram839_right.bind (run row27686Orientation.signs 15 0x637276a250319740a2735371a34140313270507375a1a471437197317031)) = box27686_7_gram843_run0 := by decide +kernel

private theorem box27686_7_gram843_run : box27686_7_gram839_right.bind (run row27686Orientation.signs 15 0x637276a250319740a2735371a34140313270507375a1a471437197317031) = box27686_7_gram843_run0 :=
  box27686_7_gram843_run0_eq

private def box27686_7_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram843_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram843_left : Option (Grid 12) := box27686_7_gram843_leftRows.map Grid.ofRows
private theorem box27686_7_gram843_left_eq : splitChild? row27686Orientation.signs box27686_7_gram843_run0 0 0 1 10 (146547105933030) false = box27686_7_gram843_left := by decide +kernel

private def box27686_7_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram843_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram843_right : Option (Grid 12) := box27686_7_gram843_rightRows.map Grid.ofRows
private theorem box27686_7_gram843_right_eq : splitChild? row27686Orientation.signs box27686_7_gram843_run0 0 0 1 10 (146547105933030) true = box27686_7_gram843_right := by decide +kernel

private def box27686_7_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram843_left.bind (run row27686Orientation.signs 29 0x71527532215052b6b2a3b573b7929740b398b79498a397a392a390a3a9839873a2735273a34198a092a0a94043a787a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_7_gram844_run0 : Option (Grid 12) := box27686_7_gram844_run0Rows.map Grid.ofRows
private theorem box27686_7_gram844_run0_eq : (box27686_7_gram843_left.bind (run row27686Orientation.signs 29 0x71527532215052b6b2a3b573b7929740b398b79498a397a392a390a3a9839873a2735273a34198a092a0a94043a787a380a375a1a471a371a051)) = box27686_7_gram844_run0 := by decide +kernel

private theorem box27686_7_gram844_run : box27686_7_gram843_left.bind (run row27686Orientation.signs 29 0x71527532215052b6b2a3b573b7929740b398b79498a397a392a390a3a9839873a2735273a34198a092a0a94043a787a380a375a1a471a371a051) = box27686_7_gram844_run0 :=
  box27686_7_gram844_run0_eq

def box27686_7_gram844 : Tree 12 := .close 29 0x71527532215052b6b2a3b573b7929740b398b79498a397a392a390a3a9839873a2735273a34198a092a0a94043a787a380a375a1a471a371a051
private theorem box27686_7_gram844_checked : box27686_7_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram843_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram844_run (by decide +kernel)

private def box27686_7_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram843_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b996a561a58193a9839873a273827396719571a621a94098409740914084a732a721a761a587a3a27321738073a65376539143904363525371a341403132a043a7a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_7_gram845_run0 : Option (Grid 12) := box27686_7_gram845_run0Rows.map Grid.ofRows
private theorem box27686_7_gram845_run0_eq : (box27686_7_gram843_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b996a561a58193a9839873a273827396719571a621a94098409740914084a732a721a761a587a3a27321738073a65376539143904363525371a341403132a043a7a273527375a1a471a051a341)) = box27686_7_gram845_run0 := by decide +kernel

private def box27686_7_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram845_run0.bind (run row27686Orientation.signs 13 0xa283a2738273a382826132a086b996a561a58193a9839873a273))).map Grid.toRows)
private def box27686_7_gram845_run32 : Option (Grid 12) := box27686_7_gram845_run32Rows.map Grid.ofRows
private theorem box27686_7_gram845_run32_eq : (box27686_7_gram845_run0.bind (run row27686Orientation.signs 13 0xa283a2738273a382826132a086b996a561a58193a9839873a273)) = box27686_7_gram845_run32 := by decide +kernel

private theorem box27686_7_gram845_run : box27686_7_gram843_right.bind (run row27686Orientation.signs 45 0xa283a2738273a382826132a086b996a561a58193a9839873a273827396719571a621a94098409740914084a732a721a761a587a3a27321738073a65376539143904363525371a341403132a043a7a273527375a1a471a051a341) = box27686_7_gram845_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa283a2738273a382826132a086b996a561a58193a9839873a273827396719571a621a94098409740914084a732a721a761a587a3a27321738073a65376539143904363525371a341403132a043a7a273527375a1a471a051a341 box27686_7_gram845_run0_eq (box27686_7_gram845_run32_eq)

def box27686_7_gram845 : Tree 12 := .close 45 0xa283a2738273a382826132a086b996a561a58193a9839873a273827396719571a621a94098409740914084a732a721a761a587a3a27321738073a65376539143904363525371a341403132a043a7a273527375a1a471a051a341
private theorem box27686_7_gram845_checked : box27686_7_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram843_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram845_run (by decide +kernel)

def box27686_7_gram843 : Tree 12 := .split 15 0x637276a250319740a2735371a34140313270507375a1a471437197317031 1 10 (146547105933030) box27686_7_gram844 box27686_7_gram845
private theorem box27686_7_gram843_checked : box27686_7_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram839_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram843_run box27686_7_gram843_left_eq box27686_7_gram843_right_eq box27686_7_gram844_checked box27686_7_gram845_checked

def box27686_7_gram839 : Tree 12 := .split 0 0x0 1 7 (-76084880933175) box27686_7_gram840 box27686_7_gram843
private theorem box27686_7_gram839_checked : box27686_7_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram838_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram839_run box27686_7_gram839_left_eq box27686_7_gram839_right_eq box27686_7_gram840_checked box27686_7_gram843_checked

private def box27686_7_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram838_right.bind (run row27686Orientation.signs 3 0x507397535371))).map Grid.toRows)
private def box27686_7_gram846_run0 : Option (Grid 12) := box27686_7_gram846_run0Rows.map Grid.ofRows
private theorem box27686_7_gram846_run0_eq : (box27686_7_gram838_right.bind (run row27686Orientation.signs 3 0x507397535371)) = box27686_7_gram846_run0 := by decide +kernel

private theorem box27686_7_gram846_run : box27686_7_gram838_right.bind (run row27686Orientation.signs 3 0x507397535371) = box27686_7_gram846_run0 :=
  box27686_7_gram846_run0_eq

private def box27686_7_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram846_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram846_left : Option (Grid 12) := box27686_7_gram846_leftRows.map Grid.ofRows
private theorem box27686_7_gram846_left_eq : splitChild? row27686Orientation.signs box27686_7_gram846_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram846_left := by decide +kernel

private def box27686_7_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram846_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram846_right : Option (Grid 12) := box27686_7_gram846_rightRows.map Grid.ofRows
private theorem box27686_7_gram846_right_eq : splitChild? row27686Orientation.signs box27686_7_gram846_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram846_right := by decide +kernel

private def box27686_7_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram846_left.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a596a3819391738073967263529571a621862192a082a761a5917498a387a387938193a98397839873a2738273527321736372a351a6213270a94098409740954084a7a375a17587a380a3a2732173a0737653637275a1a4715371a0517051a3415431503140313270a375a175914375a1a4716371537143713271705175317031))).map Grid.toRows)
private def box27686_7_gram847_run0 : Option (Grid 12) := box27686_7_gram847_run0Rows.map Grid.ofRows
private theorem box27686_7_gram847_run0_eq : (box27686_7_gram846_left.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a596a3819391738073967263529571a621862192a082a761a5917498a387a387938193a98397839873a2738273527321736372a351a6213270a94098409740954084a7a375a17587a380a3a2732173a0737653637275a1a4715371a0517051a3415431503140313270a375a175914375a1a4716371537143713271705175317031)) = box27686_7_gram847_run0 := by decide +kernel

private def box27686_7_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram847_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a596a3819391738073967263529571a621862192a082a761a5917498a387a387938193a98397839873a2738273527321736372a351a6213270a940984097409540))).map Grid.toRows)
private def box27686_7_gram847_run32 : Option (Grid 12) := box27686_7_gram847_run32Rows.map Grid.ofRows
private theorem box27686_7_gram847_run32_eq : (box27686_7_gram847_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a596a3819391738073967263529571a621862192a082a761a5917498a387a387938193a98397839873a2738273527321736372a351a6213270a940984097409540)) = box27686_7_gram847_run32 := by decide +kernel

private def box27686_7_gram847_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram847_run32.bind (run row27686Orientation.signs 6 0x862182a086b996b896a561a5))).map Grid.toRows)
private def box27686_7_gram847_run64 : Option (Grid 12) := box27686_7_gram847_run64Rows.map Grid.ofRows
private theorem box27686_7_gram847_run64_eq : (box27686_7_gram847_run32.bind (run row27686Orientation.signs 6 0x862182a086b996b896a561a5)) = box27686_7_gram847_run64 := by decide +kernel

private theorem box27686_7_gram847_run : box27686_7_gram846_left.bind (run row27686Orientation.signs 70 0x862182a086b996b896a561a596a3819391738073967263529571a621862192a082a761a5917498a387a387938193a98397839873a2738273527321736372a351a6213270a94098409740954084a7a375a17587a380a3a2732173a0737653637275a1a4715371a0517051a3415431503140313270a375a175914375a1a4716371537143713271705175317031) = box27686_7_gram847_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x862182a086b996b896a561a596a3819391738073967263529571a621862192a082a761a5917498a387a387938193a98397839873a2738273527321736372a351a6213270a94098409740954084a7a375a17587a380a3a2732173a0737653637275a1a4715371a0517051a3415431503140313270a375a175914375a1a4716371537143713271705175317031 box27686_7_gram847_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x862182a086b996b896a561a596a3819391738073967263529571a621862192a082a761a5917498a387a387938193a98397839873a2738273527321736372a351a6213270a940984097409540 box27686_7_gram847_run32_eq (box27686_7_gram847_run64_eq))

def box27686_7_gram847 : Tree 12 := .close 70 0x862182a086b996b896a561a596a3819391738073967263529571a621862192a082a761a5917498a387a387938193a98397839873a2738273527321736372a351a6213270a94098409740954084a7a375a17587a380a3a2732173a0737653637275a1a4715371a0517051a3415431503140313270a375a175914375a1a4716371537143713271705175317031
private theorem box27686_7_gram847_checked : box27686_7_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram846_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram847_run (by decide +kernel)

private def box27686_7_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram846_right.bind (run row27686Orientation.signs 9 0x5031537140313270807375a1a47143717031))).map Grid.toRows)
private def box27686_7_gram848_run0 : Option (Grid 12) := box27686_7_gram848_run0Rows.map Grid.ofRows
private theorem box27686_7_gram848_run0_eq : (box27686_7_gram846_right.bind (run row27686Orientation.signs 9 0x5031537140313270807375a1a47143717031)) = box27686_7_gram848_run0 := by decide +kernel

private theorem box27686_7_gram848_run : box27686_7_gram846_right.bind (run row27686Orientation.signs 9 0x5031537140313270807375a1a47143717031) = box27686_7_gram848_run0 :=
  box27686_7_gram848_run0_eq

private def box27686_7_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram848_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram848_left : Option (Grid 12) := box27686_7_gram848_leftRows.map Grid.ofRows
private theorem box27686_7_gram848_left_eq : splitChild? row27686Orientation.signs box27686_7_gram848_run0 0 0 1 10 (146547105933030) false = box27686_7_gram848_left := by decide +kernel

private def box27686_7_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram848_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram848_right : Option (Grid 12) := box27686_7_gram848_rightRows.map Grid.ofRows
private theorem box27686_7_gram848_right_eq : splitChild? row27686Orientation.signs box27686_7_gram848_run0 0 0 1 10 (146547105933030) true = box27686_7_gram848_right := by decide +kernel

private def box27686_7_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram848_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a59672a621862192a0a980a94098409740954082a761a5a273827380739543769287a187414031a62184a092a032a021a090a3849381939783a2738073914387a1a051a3415431503198a0327043a732a787a38193a9839143547153717051a34198a0a94043a780a375a1a471a371a051))).map Grid.toRows)
private def box27686_7_gram849_run0 : Option (Grid 12) := box27686_7_gram849_run0Rows.map Grid.ofRows
private theorem box27686_7_gram849_run0_eq : (box27686_7_gram848_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a59672a621862192a0a980a94098409740954082a761a5a273827380739543769287a187414031a62184a092a032a021a090a3849381939783a2738073914387a1a051a3415431503198a0327043a732a787a38193a9839143547153717051a34198a0a94043a780a375a1a471a371a051)) = box27686_7_gram849_run0 := by decide +kernel

private def box27686_7_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram849_run0.bind (run row27686Orientation.signs 29 0x862186b996b896a561a59672a621862192a0a980a94098409740954082a761a5a273827380739543769287a187414031a62184a092a032a021a0))).map Grid.toRows)
private def box27686_7_gram849_run32 : Option (Grid 12) := box27686_7_gram849_run32Rows.map Grid.ofRows
private theorem box27686_7_gram849_run32_eq : (box27686_7_gram849_run0.bind (run row27686Orientation.signs 29 0x862186b996b896a561a59672a621862192a0a980a94098409740954082a761a5a273827380739543769287a187414031a62184a092a032a021a0)) = box27686_7_gram849_run32 := by decide +kernel

private theorem box27686_7_gram849_run : box27686_7_gram848_left.bind (run row27686Orientation.signs 61 0x862186b996b896a561a59672a621862192a0a980a94098409740954082a761a5a273827380739543769287a187414031a62184a092a032a021a090a3849381939783a2738073914387a1a051a3415431503198a0327043a732a787a38193a9839143547153717051a34198a0a94043a780a375a1a471a371a051) = box27686_7_gram849_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x862186b996b896a561a59672a621862192a0a980a94098409740954082a761a5a273827380739543769287a187414031a62184a092a032a021a090a3849381939783a2738073914387a1a051a3415431503198a0327043a732a787a38193a9839143547153717051a34198a0a94043a780a375a1a471a371a051 box27686_7_gram849_run0_eq (box27686_7_gram849_run32_eq)

def box27686_7_gram849 : Tree 12 := .close 61 0x862186b996b896a561a59672a621862192a0a980a94098409740954082a761a5a273827380739543769287a187414031a62184a092a032a021a090a3849381939783a2738073914387a1a051a3415431503198a0327043a732a787a38193a9839143547153717051a34198a0a94043a780a375a1a471a371a051
private theorem box27686_7_gram849_checked : box27686_7_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram848_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram849_run (by decide +kernel)

private def box27686_7_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram848_right.bind (run row27686Orientation.signs 32 0x819798b6917686a561a587a3819398738573a3828732a67196718261a341762182a032a09740213086b943a732a796a561a587a380a38193a27395439143904370a29571a451a351a0517051a341543150314031a62132a0a94098409740213043a732a761a58493a2738073914354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a051a341))).map Grid.toRows)
private def box27686_7_gram850_run0 : Option (Grid 12) := box27686_7_gram850_run0Rows.map Grid.ofRows
private theorem box27686_7_gram850_run0_eq : (box27686_7_gram848_right.bind (run row27686Orientation.signs 32 0x819798b6917686a561a587a3819398738573a3828732a67196718261a341762182a032a09740213086b943a732a796a561a587a380a38193a27395439143904370a29571a451a351a0517051a341543150314031a62132a0a94098409740213043a732a761a58493a2738073914354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a051a341)) = box27686_7_gram850_run0 := by decide +kernel

private def box27686_7_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram850_run0.bind (run row27686Orientation.signs 32 0x819798b6917686a561a587a3819398738573a3828732a67196718261a341762182a032a09740213086b943a732a796a561a587a380a38193a27395439143904370a29571a451a351a0517051a341543150314031a62132a0a940))).map Grid.toRows)
private def box27686_7_gram850_run32 : Option (Grid 12) := box27686_7_gram850_run32Rows.map Grid.ofRows
private theorem box27686_7_gram850_run32_eq : (box27686_7_gram850_run0.bind (run row27686Orientation.signs 32 0x819798b6917686a561a587a3819398738573a3828732a67196718261a341762182a032a09740213086b943a732a796a561a587a380a38193a27395439143904370a29571a451a351a0517051a341543150314031a62132a0a940)) = box27686_7_gram850_run32 := by decide +kernel

private def box27686_7_gram850_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram850_run32.bind (run row27686Orientation.signs 13 0x819798b6917686a561a587a3819398738573a3828732a6719671))).map Grid.toRows)
private def box27686_7_gram850_run64 : Option (Grid 12) := box27686_7_gram850_run64Rows.map Grid.ofRows
private theorem box27686_7_gram850_run64_eq : (box27686_7_gram850_run32.bind (run row27686Orientation.signs 13 0x819798b6917686a561a587a3819398738573a3828732a6719671)) = box27686_7_gram850_run64 := by decide +kernel

private theorem box27686_7_gram850_run : box27686_7_gram848_right.bind (run row27686Orientation.signs 77 0x819798b6917686a561a587a3819398738573a3828732a67196718261a341762182a032a09740213086b943a732a796a561a587a380a38193a27395439143904370a29571a451a351a0517051a341543150314031a62132a0a94098409740213043a732a761a58493a2738073914354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a051a341) = box27686_7_gram850_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x819798b6917686a561a587a3819398738573a3828732a67196718261a341762182a032a09740213086b943a732a796a561a587a380a38193a27395439143904370a29571a451a351a0517051a341543150314031a62132a0a94098409740213043a732a761a58493a2738073914354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a051a341 box27686_7_gram850_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x819798b6917686a561a587a3819398738573a3828732a67196718261a341762182a032a09740213086b943a732a796a561a587a380a38193a27395439143904370a29571a451a351a0517051a341543150314031a62132a0a940 box27686_7_gram850_run32_eq (box27686_7_gram850_run64_eq))

def box27686_7_gram850 : Tree 12 := .close 77 0x819798b6917686a561a587a3819398738573a3828732a67196718261a341762182a032a09740213086b943a732a796a561a587a380a38193a27395439143904370a29571a451a351a0517051a341543150314031a62132a0a94098409740213043a732a761a58493a2738073914354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a051a341
private theorem box27686_7_gram850_checked : box27686_7_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram848_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram850_run (by decide +kernel)

def box27686_7_gram848 : Tree 12 := .split 9 0x5031537140313270807375a1a47143717031 1 10 (146547105933030) box27686_7_gram849 box27686_7_gram850
private theorem box27686_7_gram848_checked : box27686_7_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram846_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram848_run box27686_7_gram848_left_eq box27686_7_gram848_right_eq box27686_7_gram849_checked box27686_7_gram850_checked

def box27686_7_gram846 : Tree 12 := .split 3 0x507397535371 1 7 (-76084880933175) box27686_7_gram847 box27686_7_gram848
private theorem box27686_7_gram846_checked : box27686_7_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram838_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram846_run box27686_7_gram846_left_eq box27686_7_gram846_right_eq box27686_7_gram847_checked box27686_7_gram848_checked

def box27686_7_gram838 : Tree 12 := .split 3 0x923061a575a1 3 7 (72573870776630) box27686_7_gram839 box27686_7_gram846
private theorem box27686_7_gram838_checked : box27686_7_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram830_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram838_run box27686_7_gram838_left_eq box27686_7_gram838_right_eq box27686_7_gram839_checked box27686_7_gram846_checked

def box27686_7_gram830 : Tree 12 := .split 6 0x4351a9419541a47154717031 1 10 (134803401766387) box27686_7_gram831 box27686_7_gram838
private theorem box27686_7_gram830_checked : box27686_7_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram822_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram830_run box27686_7_gram830_left_eq box27686_7_gram830_right_eq box27686_7_gram831_checked box27686_7_gram838_checked

def box27686_7_gram822 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram823 box27686_7_gram830
theorem box27686_7_gram822_checked : box27686_7_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram821_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram822_run box27686_7_gram822_left_eq box27686_7_gram822_right_eq box27686_7_gram823_checked box27686_7_gram830_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
