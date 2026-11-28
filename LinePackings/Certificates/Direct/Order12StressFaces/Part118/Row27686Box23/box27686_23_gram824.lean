module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram824_run : box27686_23_gram788_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram788_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram788_right

private def box27686_23_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram788_right 0 0 3 7 (66186997918968) false).map Grid.toRows)
private def box27686_23_gram824_left : Option (Grid 12) := box27686_23_gram824_leftRows.map Grid.ofRows
private theorem box27686_23_gram824_left_eq : splitChild? row27686Orientation.signs box27686_23_gram788_right 0 0 3 7 (66186997918968) false = box27686_23_gram824_left := by decide +kernel

private def box27686_23_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram788_right 0 0 3 7 (66186997918968) true).map Grid.toRows)
private def box27686_23_gram824_right : Option (Grid 12) := box27686_23_gram824_rightRows.map Grid.ofRows
private theorem box27686_23_gram824_right_eq : splitChild? row27686Orientation.signs box27686_23_gram788_right 0 0 3 7 (66186997918968) true = box27686_23_gram824_right := by decide +kernel

private theorem box27686_23_gram825_run : box27686_23_gram824_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram824_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram824_left

private def box27686_23_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram824_left 0 0 1 10 (162676291391895) false).map Grid.toRows)
private def box27686_23_gram825_left : Option (Grid 12) := box27686_23_gram825_leftRows.map Grid.ofRows
private theorem box27686_23_gram825_left_eq : splitChild? row27686Orientation.signs box27686_23_gram824_left 0 0 1 10 (162676291391895) false = box27686_23_gram825_left := by decide +kernel

private def box27686_23_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram824_left 0 0 1 10 (162676291391895) true).map Grid.toRows)
private def box27686_23_gram825_right : Option (Grid 12) := box27686_23_gram825_rightRows.map Grid.ofRows
private theorem box27686_23_gram825_right_eq : splitChild? row27686Orientation.signs box27686_23_gram824_left 0 0 1 10 (162676291391895) true = box27686_23_gram825_right := by decide +kernel

private theorem box27686_23_gram826_run : box27686_23_gram825_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram825_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram825_left

private def box27686_23_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram825_left 0 0 1 7 (-150164085663804) false).map Grid.toRows)
private def box27686_23_gram826_left : Option (Grid 12) := box27686_23_gram826_leftRows.map Grid.ofRows
private theorem box27686_23_gram826_left_eq : splitChild? row27686Orientation.signs box27686_23_gram825_left 0 0 1 7 (-150164085663804) false = box27686_23_gram826_left := by decide +kernel

private def box27686_23_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram825_left 0 0 1 7 (-150164085663804) true).map Grid.toRows)
private def box27686_23_gram826_right : Option (Grid 12) := box27686_23_gram826_rightRows.map Grid.ofRows
private theorem box27686_23_gram826_right_eq : splitChild? row27686Orientation.signs box27686_23_gram825_left 0 0 1 7 (-150164085663804) true = box27686_23_gram826_right := by decide +kernel

private def box27686_23_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram826_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_23_gram827_run0 : Option (Grid 12) := box27686_23_gram827_run0Rows.map Grid.ofRows
private theorem box27686_23_gram827_run0_eq : (box27686_23_gram826_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_23_gram827_run0 := by decide +kernel

private theorem box27686_23_gram827_run : box27686_23_gram826_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_23_gram827_run0 :=
  box27686_23_gram827_run0_eq

def box27686_23_gram827 : Tree 12 := .close 3 0x321021733271
private theorem box27686_23_gram827_checked : box27686_23_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram826_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram827_run (by decide +kernel)

private def box27686_23_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram826_right.bind (run row27686Orientation.signs 6 0xa941954175a154a1a4719741))).map Grid.toRows)
private def box27686_23_gram828_run0 : Option (Grid 12) := box27686_23_gram828_run0Rows.map Grid.ofRows
private theorem box27686_23_gram828_run0_eq : (box27686_23_gram826_right.bind (run row27686Orientation.signs 6 0xa941954175a154a1a4719741)) = box27686_23_gram828_run0 := by decide +kernel

private theorem box27686_23_gram828_run : box27686_23_gram826_right.bind (run row27686Orientation.signs 6 0xa941954175a154a1a4719741) = box27686_23_gram828_run0 :=
  box27686_23_gram828_run0_eq

private def box27686_23_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram828_run0 0 0 3 7 (42514645235178) false).map Grid.toRows)
private def box27686_23_gram828_left : Option (Grid 12) := box27686_23_gram828_leftRows.map Grid.ofRows
private theorem box27686_23_gram828_left_eq : splitChild? row27686Orientation.signs box27686_23_gram828_run0 0 0 3 7 (42514645235178) false = box27686_23_gram828_left := by decide +kernel

private def box27686_23_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram828_run0 0 0 3 7 (42514645235178) true).map Grid.toRows)
private def box27686_23_gram828_right : Option (Grid 12) := box27686_23_gram828_rightRows.map Grid.ofRows
private theorem box27686_23_gram828_right_eq : splitChild? row27686Orientation.signs box27686_23_gram828_run0 0 0 3 7 (42514645235178) true = box27686_23_gram828_right := by decide +kernel

private def box27686_23_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram828_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_23_gram829_run0 : Option (Grid 12) := box27686_23_gram829_run0Rows.map Grid.ofRows
private theorem box27686_23_gram829_run0_eq : (box27686_23_gram828_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_23_gram829_run0 := by decide +kernel

private theorem box27686_23_gram829_run : box27686_23_gram828_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_23_gram829_run0 :=
  box27686_23_gram829_run0_eq

private def box27686_23_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram829_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
private def box27686_23_gram829_left : Option (Grid 12) := box27686_23_gram829_leftRows.map Grid.ofRows
private theorem box27686_23_gram829_left_eq : splitChild? row27686Orientation.signs box27686_23_gram829_run0 0 0 1 10 (139903880076989) false = box27686_23_gram829_left := by decide +kernel

private def box27686_23_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram829_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
private def box27686_23_gram829_right : Option (Grid 12) := box27686_23_gram829_rightRows.map Grid.ofRows
private theorem box27686_23_gram829_right_eq : splitChild? row27686Orientation.signs box27686_23_gram829_run0 0 0 1 10 (139903880076989) true = box27686_23_gram829_right := by decide +kernel

private def box27686_23_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram829_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051))).map Grid.toRows)
private def box27686_23_gram830_run0 : Option (Grid 12) := box27686_23_gram830_run0Rows.map Grid.ofRows
private theorem box27686_23_gram830_run0_eq : (box27686_23_gram829_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051)) = box27686_23_gram830_run0 := by decide +kernel

private theorem box27686_23_gram830_run : box27686_23_gram829_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051) = box27686_23_gram830_run0 :=
  box27686_23_gram830_run0_eq

private def box27686_23_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram830_run0 0 0 1 7 (-133647777212945) false).map Grid.toRows)
private def box27686_23_gram830_left : Option (Grid 12) := box27686_23_gram830_leftRows.map Grid.ofRows
private theorem box27686_23_gram830_left_eq : splitChild? row27686Orientation.signs box27686_23_gram830_run0 0 0 1 7 (-133647777212945) false = box27686_23_gram830_left := by decide +kernel

private def box27686_23_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram830_run0 0 0 1 7 (-133647777212945) true).map Grid.toRows)
private def box27686_23_gram830_right : Option (Grid 12) := box27686_23_gram830_rightRows.map Grid.ofRows
private theorem box27686_23_gram830_right_eq : splitChild? row27686Orientation.signs box27686_23_gram830_run0 0 0 1 7 (-133647777212945) true = box27686_23_gram830_right := by decide +kernel

private def box27686_23_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram830_left.bind (run row27686Orientation.signs 30 0xa983a34198a0a490a940a98390734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a47154715371437175317031))).map Grid.toRows)
private def box27686_23_gram831_run0 : Option (Grid 12) := box27686_23_gram831_run0Rows.map Grid.ofRows
private theorem box27686_23_gram831_run0_eq : (box27686_23_gram830_left.bind (run row27686Orientation.signs 30 0xa983a34198a0a490a940a98390734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a47154715371437175317031)) = box27686_23_gram831_run0 := by decide +kernel

private theorem box27686_23_gram831_run : box27686_23_gram830_left.bind (run row27686Orientation.signs 30 0xa983a34198a0a490a940a98390734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a47154715371437175317031) = box27686_23_gram831_run0 :=
  box27686_23_gram831_run0_eq

def box27686_23_gram831 : Tree 12 := .close 30 0xa983a34198a0a490a940a98390734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a47154715371437175317031
private theorem box27686_23_gram831_checked : box27686_23_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram830_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram831_run (by decide +kernel)

private def box27686_23_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram830_right.bind (run row27686Orientation.signs 15 0xa98398a3a940974087a3a0737051a3415041403175a154a1a47143717031))).map Grid.toRows)
private def box27686_23_gram832_run0 : Option (Grid 12) := box27686_23_gram832_run0Rows.map Grid.ofRows
private theorem box27686_23_gram832_run0_eq : (box27686_23_gram830_right.bind (run row27686Orientation.signs 15 0xa98398a3a940974087a3a0737051a3415041403175a154a1a47143717031)) = box27686_23_gram832_run0 := by decide +kernel

private theorem box27686_23_gram832_run : box27686_23_gram830_right.bind (run row27686Orientation.signs 15 0xa98398a3a940974087a3a0737051a3415041403175a154a1a47143717031) = box27686_23_gram832_run0 :=
  box27686_23_gram832_run0_eq

private def box27686_23_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram832_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram832_left : Option (Grid 12) := box27686_23_gram832_leftRows.map Grid.ofRows
private theorem box27686_23_gram832_left_eq : splitChild? row27686Orientation.signs box27686_23_gram832_run0 0 0 3 7 (30678468893283) false = box27686_23_gram832_left := by decide +kernel

private def box27686_23_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram832_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram832_right : Option (Grid 12) := box27686_23_gram832_rightRows.map Grid.ofRows
private theorem box27686_23_gram832_right_eq : splitChild? row27686Orientation.signs box27686_23_gram832_run0 0 0 3 7 (30678468893283) true = box27686_23_gram832_right := by decide +kernel

private def box27686_23_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram832_left.bind (run row27686Orientation.signs 20 0xa094a983a34198a0a4909810a9839173a07390738073a34140319870974087a39073807343717031))).map Grid.toRows)
private def box27686_23_gram833_run0 : Option (Grid 12) := box27686_23_gram833_run0Rows.map Grid.ofRows
private theorem box27686_23_gram833_run0_eq : (box27686_23_gram832_left.bind (run row27686Orientation.signs 20 0xa094a983a34198a0a4909810a9839173a07390738073a34140319870974087a39073807343717031)) = box27686_23_gram833_run0 := by decide +kernel

private theorem box27686_23_gram833_run : box27686_23_gram832_left.bind (run row27686Orientation.signs 20 0xa094a983a34198a0a4909810a9839173a07390738073a34140319870974087a39073807343717031) = box27686_23_gram833_run0 :=
  box27686_23_gram833_run0_eq

def box27686_23_gram833 : Tree 12 := .close 20 0xa094a983a34198a0a4909810a9839173a07390738073a34140319870974087a39073807343717031
private theorem box27686_23_gram833_checked : box27686_23_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram832_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram833_run (by decide +kernel)

private def box27686_23_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram832_right.bind (run row27686Orientation.signs 22 0x913091a790a4917497a3a983a341a490a983a0739073a34198a09870974087a3907380734371705175317031))).map Grid.toRows)
private def box27686_23_gram834_run0 : Option (Grid 12) := box27686_23_gram834_run0Rows.map Grid.ofRows
private theorem box27686_23_gram834_run0_eq : (box27686_23_gram832_right.bind (run row27686Orientation.signs 22 0x913091a790a4917497a3a983a341a490a983a0739073a34198a09870974087a3907380734371705175317031)) = box27686_23_gram834_run0 := by decide +kernel

private theorem box27686_23_gram834_run : box27686_23_gram832_right.bind (run row27686Orientation.signs 22 0x913091a790a4917497a3a983a341a490a983a0739073a34198a09870974087a3907380734371705175317031) = box27686_23_gram834_run0 :=
  box27686_23_gram834_run0_eq

def box27686_23_gram834 : Tree 12 := .close 22 0x913091a790a4917497a3a983a341a490a983a0739073a34198a09870974087a3907380734371705175317031
private theorem box27686_23_gram834_checked : box27686_23_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram832_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram834_run (by decide +kernel)

def box27686_23_gram832 : Tree 12 := .split 15 0xa98398a3a940974087a3a0737051a3415041403175a154a1a47143717031 3 7 (30678468893283) box27686_23_gram833 box27686_23_gram834
private theorem box27686_23_gram832_checked : box27686_23_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram830_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram832_run box27686_23_gram832_left_eq box27686_23_gram832_right_eq box27686_23_gram833_checked box27686_23_gram834_checked

def box27686_23_gram830 : Tree 12 := .split 4 0x435175a154a1a051 1 7 (-133647777212945) box27686_23_gram831 box27686_23_gram832
private theorem box27686_23_gram830_checked : box27686_23_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram829_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram830_run box27686_23_gram830_left_eq box27686_23_gram830_right_eq box27686_23_gram831_checked box27686_23_gram832_checked

private def box27686_23_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram829_right.bind (run row27686Orientation.signs 1 0x4351))).map Grid.toRows)
private def box27686_23_gram835_run0 : Option (Grid 12) := box27686_23_gram835_run0Rows.map Grid.ofRows
private theorem box27686_23_gram835_run0_eq : (box27686_23_gram829_right.bind (run row27686Orientation.signs 1 0x4351)) = box27686_23_gram835_run0 := by decide +kernel

private theorem box27686_23_gram835_run : box27686_23_gram829_right.bind (run row27686Orientation.signs 1 0x4351) = box27686_23_gram835_run0 :=
  box27686_23_gram835_run0_eq

private def box27686_23_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram835_run0 0 0 1 7 (-133647777212945) false).map Grid.toRows)
private def box27686_23_gram835_left : Option (Grid 12) := box27686_23_gram835_leftRows.map Grid.ofRows
private theorem box27686_23_gram835_left_eq : splitChild? row27686Orientation.signs box27686_23_gram835_run0 0 0 1 7 (-133647777212945) false = box27686_23_gram835_left := by decide +kernel

private def box27686_23_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram835_run0 0 0 1 7 (-133647777212945) true).map Grid.toRows)
private def box27686_23_gram835_right : Option (Grid 12) := box27686_23_gram835_rightRows.map Grid.ofRows
private theorem box27686_23_gram835_right_eq : splitChild? row27686Orientation.signs box27686_23_gram835_run0 0 0 1 7 (-133647777212945) true = box27686_23_gram835_right := by decide +kernel

private def box27686_23_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram835_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_23_gram836_run0 : Option (Grid 12) := box27686_23_gram836_run0Rows.map Grid.ofRows
private theorem box27686_23_gram836_run0_eq : (box27686_23_gram835_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_23_gram836_run0 := by decide +kernel

private theorem box27686_23_gram836_run : box27686_23_gram835_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_23_gram836_run0 :=
  box27686_23_gram836_run0_eq

def box27686_23_gram836 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_23_gram836_checked : box27686_23_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram835_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram836_run (by decide +kernel)

private def box27686_23_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram835_right.bind (run row27686Orientation.signs 25 0x84a787938493984084a787938493984084a7849390734351974098a35471a94087a375a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_23_gram837_run0 : Option (Grid 12) := box27686_23_gram837_run0Rows.map Grid.ofRows
private theorem box27686_23_gram837_run0_eq : (box27686_23_gram835_right.bind (run row27686Orientation.signs 25 0x84a787938493984084a787938493984084a7849390734351974098a35471a94087a375a380a3a073a3414031a47143717031)) = box27686_23_gram837_run0 := by decide +kernel

private theorem box27686_23_gram837_run : box27686_23_gram835_right.bind (run row27686Orientation.signs 25 0x84a787938493984084a787938493984084a7849390734351974098a35471a94087a375a380a3a073a3414031a47143717031) = box27686_23_gram837_run0 :=
  box27686_23_gram837_run0_eq

private def box27686_23_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram837_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram837_left : Option (Grid 12) := box27686_23_gram837_leftRows.map Grid.ofRows
private theorem box27686_23_gram837_left_eq : splitChild? row27686Orientation.signs box27686_23_gram837_run0 0 0 3 7 (30678468893283) false = box27686_23_gram837_left := by decide +kernel

private def box27686_23_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram837_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram837_right : Option (Grid 12) := box27686_23_gram837_rightRows.map Grid.ofRows
private theorem box27686_23_gram837_right_eq : splitChild? row27686Orientation.signs box27686_23_gram837_run0 0 0 3 7 (30678468893283) true = box27686_23_gram837_right := by decide +kernel

private def box27686_23_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram837_left.bind (run row27686Orientation.signs 13 0x9740879391739073705150314031974090735371437170319840))).map Grid.toRows)
private def box27686_23_gram838_run0 : Option (Grid 12) := box27686_23_gram838_run0Rows.map Grid.ofRows
private theorem box27686_23_gram838_run0_eq : (box27686_23_gram837_left.bind (run row27686Orientation.signs 13 0x9740879391739073705150314031974090735371437170319840)) = box27686_23_gram838_run0 := by decide +kernel

private theorem box27686_23_gram838_run : box27686_23_gram837_left.bind (run row27686Orientation.signs 13 0x9740879391739073705150314031974090735371437170319840) = box27686_23_gram838_run0 :=
  box27686_23_gram838_run0_eq

private def box27686_23_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram838_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram838_left : Option (Grid 12) := box27686_23_gram838_leftRows.map Grid.ofRows
private theorem box27686_23_gram838_left_eq : splitChild? row27686Orientation.signs box27686_23_gram838_run0 0 0 1 10 (151290085734442) false = box27686_23_gram838_left := by decide +kernel

private def box27686_23_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram838_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram838_right : Option (Grid 12) := box27686_23_gram838_rightRows.map Grid.ofRows
private theorem box27686_23_gram838_right_eq : splitChild? row27686Orientation.signs box27686_23_gram838_run0 0 0 1 10 (151290085734442) true = box27686_23_gram838_right := by decide +kernel

private def box27686_23_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram838_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a341a490a940a9839873a341a49087a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_23_gram839_run0 : Option (Grid 12) := box27686_23_gram839_run0Rows.map Grid.ofRows
private theorem box27686_23_gram839_run0_eq : (box27686_23_gram838_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a341a490a940a9839873a341a49087a3a983a073a471a051a341)) = box27686_23_gram839_run0 := by decide +kernel

private theorem box27686_23_gram839_run : box27686_23_gram838_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a341a490a940a9839873a341a49087a3a983a073a471a051a341) = box27686_23_gram839_run0 :=
  box27686_23_gram839_run0_eq

def box27686_23_gram839 : Tree 12 := .close 16 0xa09490a3a983a341a490a940a9839873a341a49087a3a983a073a471a051a341
private theorem box27686_23_gram839_checked : box27686_23_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram838_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram839_run (by decide +kernel)

private def box27686_23_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram838_right.bind (run row27686Orientation.signs 32 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a38793a9839873a273a073907354715371a341403132a092709740437587a375a370a3a273a07354a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram840_run0 : Option (Grid 12) := box27686_23_gram840_run0Rows.map Grid.ofRows
private theorem box27686_23_gram840_run0_eq : (box27686_23_gram838_right.bind (run row27686Orientation.signs 32 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a38793a9839873a273a073907354715371a341403132a092709740437587a375a370a3a273a07354a1a471a051a341)) = box27686_23_gram840_run0 := by decide +kernel

private def box27686_23_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram840_run0.bind (run row27686Orientation.signs 32 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a2735273217390735471))).map Grid.toRows)
private def box27686_23_gram840_run32 : Option (Grid 12) := box27686_23_gram840_run32Rows.map Grid.ofRows
private theorem box27686_23_gram840_run32_eq : (box27686_23_gram840_run0.bind (run row27686Orientation.signs 32 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a2735273217390735471)) = box27686_23_gram840_run32 := by decide +kernel

private def box27686_23_gram840_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram840_run32.bind (run row27686Orientation.signs 32 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b265))).map Grid.toRows)
private def box27686_23_gram840_run64 : Option (Grid 12) := box27686_23_gram840_run64Rows.map Grid.ofRows
private theorem box27686_23_gram840_run64_eq : (box27686_23_gram840_run32.bind (run row27686Orientation.signs 32 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b265)) = box27686_23_gram840_run64 := by decide +kernel

private def box27686_23_gram840_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram840_run64.bind (run row27686Orientation.signs 32 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a621))).map Grid.toRows)
private def box27686_23_gram840_run96 : Option (Grid 12) := box27686_23_gram840_run96Rows.map Grid.ofRows
private theorem box27686_23_gram840_run96_eq : (box27686_23_gram840_run64.bind (run row27686Orientation.signs 32 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a621)) = box27686_23_gram840_run96 := by decide +kernel

private def box27686_23_gram840_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram840_run96.bind (run row27686Orientation.signs 16 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93))).map Grid.toRows)
private def box27686_23_gram840_run128 : Option (Grid 12) := box27686_23_gram840_run128Rows.map Grid.ofRows
private theorem box27686_23_gram840_run128_eq : (box27686_23_gram840_run96.bind (run row27686Orientation.signs 16 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93)) = box27686_23_gram840_run128 := by decide +kernel

private theorem box27686_23_gram840_run : box27686_23_gram838_right.bind (run row27686Orientation.signs 144 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a38793a9839873a273a073907354715371a341403132a092709740437587a375a370a3a273a07354a1a471a051a341) = box27686_23_gram840_run128 :=
  run_from_eq row27686Orientation.signs 32 112 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a38793a9839873a273a073907354715371a341403132a092709740437587a375a370a3a273a07354a1a471a051a341 box27686_23_gram840_run0_eq (run_from_eq row27686Orientation.signs 32 80 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a2735273217390735471 box27686_23_gram840_run32_eq (run_from_eq row27686Orientation.signs 32 48 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b265 box27686_23_gram840_run64_eq (run_from_eq row27686Orientation.signs 32 16 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a621 box27686_23_gram840_run96_eq (box27686_23_gram840_run128_eq))))

def box27686_23_gram840 : Tree 12 := .close 144 0x632132a063baa3b963b9b3a9a9b8a6b8a3b8ba98a6b596a561a5b375b7a3ba93b793b573a2732173b3a2ba32b732b261a621862132a0a940a9b8b7a8b398b198b1a591a561a5b3758193ba739873b5739573a273827321739073b7924031a62192a032a0a9409740b7a8b39891a561a54375b265ba739873b5739573a2739273527321739073b79254314031a62192a032a0a9409740b7a8b398a6754375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a38793a9839873a273a073907354715371a341403132a092709740437587a375a370a3a273a07354a1a471a051a341
private theorem box27686_23_gram840_checked : box27686_23_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram838_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram840_run (by decide +kernel)

def box27686_23_gram838 : Tree 12 := .split 13 0x9740879391739073705150314031974090735371437170319840 1 10 (151290085734442) box27686_23_gram839 box27686_23_gram840
private theorem box27686_23_gram838_checked : box27686_23_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram837_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram838_run box27686_23_gram838_left_eq box27686_23_gram838_right_eq box27686_23_gram839_checked box27686_23_gram840_checked

private def box27686_23_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram837_right.bind (run row27686Orientation.signs 18 0x907497a3a983a34170314031a94071a5a475a3754375a17575a354715371437175319840))).map Grid.toRows)
private def box27686_23_gram841_run0 : Option (Grid 12) := box27686_23_gram841_run0Rows.map Grid.ofRows
private theorem box27686_23_gram841_run0_eq : (box27686_23_gram837_right.bind (run row27686Orientation.signs 18 0x907497a3a983a34170314031a94071a5a475a3754375a17575a354715371437175319840)) = box27686_23_gram841_run0 := by decide +kernel

private theorem box27686_23_gram841_run : box27686_23_gram837_right.bind (run row27686Orientation.signs 18 0x907497a3a983a34170314031a94071a5a475a3754375a17575a354715371437175319840) = box27686_23_gram841_run0 :=
  box27686_23_gram841_run0_eq

def box27686_23_gram841 : Tree 12 := .close 18 0x907497a3a983a34170314031a94071a5a475a3754375a17575a354715371437175319840
private theorem box27686_23_gram841_checked : box27686_23_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram837_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram841_run (by decide +kernel)

def box27686_23_gram837 : Tree 12 := .split 25 0x84a787938493984084a787938493984084a7849390734351974098a35471a94087a375a380a3a073a3414031a47143717031 3 7 (30678468893283) box27686_23_gram838 box27686_23_gram841
private theorem box27686_23_gram837_checked : box27686_23_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram835_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram837_run box27686_23_gram837_left_eq box27686_23_gram837_right_eq box27686_23_gram838_checked box27686_23_gram841_checked

def box27686_23_gram835 : Tree 12 := .split 1 0x4351 1 7 (-133647777212945) box27686_23_gram836 box27686_23_gram837
private theorem box27686_23_gram835_checked : box27686_23_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram829_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram835_run box27686_23_gram835_left_eq box27686_23_gram835_right_eq box27686_23_gram836_checked box27686_23_gram837_checked

def box27686_23_gram829 : Tree 12 := .split 2 0x50737031 1 10 (139903880076989) box27686_23_gram830 box27686_23_gram835
private theorem box27686_23_gram829_checked : box27686_23_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram828_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram829_run box27686_23_gram829_left_eq box27686_23_gram829_right_eq box27686_23_gram830_checked box27686_23_gram835_checked

private def box27686_23_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram828_right.bind (run row27686Orientation.signs 32 0xa2737632713252a1a4714351a3417031632160213210a273547143714351a3412130321061737132703275a1a4715471435121306320321071322130321060212130321021303210213032109173217350737653327175317031))).map Grid.toRows)
private def box27686_23_gram842_run0 : Option (Grid 12) := box27686_23_gram842_run0Rows.map Grid.ofRows
private theorem box27686_23_gram842_run0_eq : (box27686_23_gram828_right.bind (run row27686Orientation.signs 32 0xa2737632713252a1a4714351a3417031632160213210a273547143714351a3412130321061737132703275a1a4715471435121306320321071322130321060212130321021303210213032109173217350737653327175317031)) = box27686_23_gram842_run0 := by decide +kernel

private def box27686_23_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram842_run0.bind (run row27686Orientation.signs 13 0xa2737632713252a1a4714351a3417031632160213210a2735471))).map Grid.toRows)
private def box27686_23_gram842_run32 : Option (Grid 12) := box27686_23_gram842_run32Rows.map Grid.ofRows
private theorem box27686_23_gram842_run32_eq : (box27686_23_gram842_run0.bind (run row27686Orientation.signs 13 0xa2737632713252a1a4714351a3417031632160213210a2735471)) = box27686_23_gram842_run32 := by decide +kernel

private theorem box27686_23_gram842_run : box27686_23_gram828_right.bind (run row27686Orientation.signs 45 0xa2737632713252a1a4714351a3417031632160213210a273547143714351a3412130321061737132703275a1a4715471435121306320321071322130321060212130321021303210213032109173217350737653327175317031) = box27686_23_gram842_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa2737632713252a1a4714351a3417031632160213210a273547143714351a3412130321061737132703275a1a4715471435121306320321071322130321060212130321021303210213032109173217350737653327175317031 box27686_23_gram842_run0_eq (box27686_23_gram842_run32_eq)

private def box27686_23_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram842_run32 0 0 1 10 (139903880076989) false).map Grid.toRows)
private def box27686_23_gram842_left : Option (Grid 12) := box27686_23_gram842_leftRows.map Grid.ofRows
private theorem box27686_23_gram842_left_eq : splitChild? row27686Orientation.signs box27686_23_gram842_run32 0 0 1 10 (139903880076989) false = box27686_23_gram842_left := by decide +kernel

private def box27686_23_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram842_run32 0 0 1 10 (139903880076989) true).map Grid.toRows)
private def box27686_23_gram842_right : Option (Grid 12) := box27686_23_gram842_rightRows.map Grid.ofRows
private theorem box27686_23_gram842_right_eq : splitChild? row27686Orientation.signs box27686_23_gram842_run32 0 0 1 10 (139903880076989) true = box27686_23_gram842_right := by decide +kernel

private def box27686_23_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram842_left.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a6216321532198a087a0a49061a5a37575a3a983a273807354a152a14351a6215321a490987061a5a37587a375a380a3a983a27352a15471a621532198709670a940974061a5a37587a375a3a273a073807352a1a3414031a6215321a37587a3a27352a14351a3415321a375a273617375a154a152a1a471a051a341a32153216320))).map Grid.toRows)
private def box27686_23_gram843_run0 : Option (Grid 12) := box27686_23_gram843_run0Rows.map Grid.ofRows
private theorem box27686_23_gram843_run0_eq : (box27686_23_gram842_left.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a6216321532198a087a0a49061a5a37575a3a983a273807354a152a14351a6215321a490987061a5a37587a375a380a3a983a27352a15471a621532198709670a940974061a5a37587a375a3a273a073807352a1a3414031a6215321a37587a3a27352a14351a3415321a375a273617375a154a152a1a471a051a341a32153216320)) = box27686_23_gram843_run0 := by decide +kernel

private def box27686_23_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram843_run0.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a6216321532198a087a0a49061a5a37575a3a983a273807354a152a14351a6215321a490987061a5a37587a375a380a3a983a27352a15471a621532198709670a940))).map Grid.toRows)
private def box27686_23_gram843_run32 : Option (Grid 12) := box27686_23_gram843_run32Rows.map Grid.ofRows
private theorem box27686_23_gram843_run32_eq : (box27686_23_gram843_run0.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a6216321532198a087a0a49061a5a37575a3a983a273807354a152a14351a6215321a490987061a5a37587a375a380a3a983a27352a15471a621532198709670a940)) = box27686_23_gram843_run32 := by decide +kernel

private def box27686_23_gram843_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram843_run32.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a621))).map Grid.toRows)
private def box27686_23_gram843_run64 : Option (Grid 12) := box27686_23_gram843_run64Rows.map Grid.ofRows
private theorem box27686_23_gram843_run64_eq : (box27686_23_gram843_run32.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a621)) = box27686_23_gram843_run64 := by decide +kernel

private def box27686_23_gram843_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram843_run64.bind (run row27686Orientation.signs 30 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a9839873))).map Grid.toRows)
private def box27686_23_gram843_run96 : Option (Grid 12) := box27686_23_gram843_run96Rows.map Grid.ofRows
private theorem box27686_23_gram843_run96_eq : (box27686_23_gram843_run64.bind (run row27686Orientation.signs 30 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a9839873)) = box27686_23_gram843_run96 := by decide +kernel

private theorem box27686_23_gram843_run : box27686_23_gram842_left.bind (run row27686Orientation.signs 126 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a6216321532198a087a0a49061a5a37575a3a983a273807354a152a14351a6215321a490987061a5a37587a375a380a3a983a27352a15471a621532198709670a940974061a5a37587a375a3a273a073807352a1a3414031a6215321a37587a3a27352a14351a3415321a375a273617375a154a152a1a471a051a341a32153216320) = box27686_23_gram843_run96 :=
  run_from_eq row27686Orientation.signs 32 94 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a6216321532198a087a0a49061a5a37575a3a983a273807354a152a14351a6215321a490987061a5a37587a375a380a3a983a27352a15471a621532198709670a940974061a5a37587a375a3a273a073807352a1a3414031a6215321a37587a3a27352a14351a3415321a375a273617375a154a152a1a471a051a341a32153216320 box27686_23_gram843_run0_eq (run_from_eq row27686Orientation.signs 32 62 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a6216321532198a087a0a49061a5a37575a3a983a273807354a152a14351a6215321a490987061a5a37587a375a380a3a983a27352a15471a621532198709670a940 box27686_23_gram843_run32_eq (run_from_eq row27686Orientation.signs 32 30 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a621 box27686_23_gram843_run64_eq (box27686_23_gram843_run96_eq)))

def box27686_23_gram843 : Tree 12 := .close 126 0xa741a490a98080a990a8a09898b671a571a4a174a9839873967380737632a34140318621632187a0a490a940974086b996b861a5a37575a3a983987396738273a0738073763282614351a3414031a6218621632187a0a490974086b961a5a37575a38193a98398739673a27382738073763254a14351a3414031a6216321532198a087a0a49061a5a37575a3a983a273807354a152a14351a6215321a490987061a5a37587a375a380a3a983a27352a15471a621532198709670a940974061a5a37587a375a3a273a073807352a1a3414031a6215321a37587a3a27352a14351a3415321a375a273617375a154a152a1a471a051a341a32153216320
private theorem box27686_23_gram843_checked : box27686_23_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram842_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram843_run (by decide +kernel)

private def box27686_23_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram842_right.bind (run row27686Orientation.signs 6 0x31a773a571a5a37575a1a341))).map Grid.toRows)
private def box27686_23_gram844_run0 : Option (Grid 12) := box27686_23_gram844_run0Rows.map Grid.ofRows
private theorem box27686_23_gram844_run0_eq : (box27686_23_gram842_right.bind (run row27686Orientation.signs 6 0x31a773a571a5a37575a1a341)) = box27686_23_gram844_run0 := by decide +kernel

private theorem box27686_23_gram844_run : box27686_23_gram842_right.bind (run row27686Orientation.signs 6 0x31a773a571a5a37575a1a341) = box27686_23_gram844_run0 :=
  box27686_23_gram844_run0_eq

def box27686_23_gram844 : Tree 12 := .close 6 0x31a773a571a5a37575a1a341
private theorem box27686_23_gram844_checked : box27686_23_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram842_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram844_run (by decide +kernel)

def box27686_23_gram842 : Tree 12 := .split 45 0xa2737632713252a1a4714351a3417031632160213210a273547143714351a3412130321061737132703275a1a4715471435121306320321071322130321060212130321021303210213032109173217350737653327175317031 1 10 (139903880076989) box27686_23_gram843 box27686_23_gram844
private theorem box27686_23_gram842_checked : box27686_23_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram828_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram842_run box27686_23_gram842_left_eq box27686_23_gram842_right_eq box27686_23_gram843_checked box27686_23_gram844_checked

def box27686_23_gram828 : Tree 12 := .split 6 0xa941954175a154a1a4719741 3 7 (42514645235178) box27686_23_gram829 box27686_23_gram842
private theorem box27686_23_gram828_checked : box27686_23_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram826_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram828_run box27686_23_gram828_left_eq box27686_23_gram828_right_eq box27686_23_gram829_checked box27686_23_gram842_checked

def box27686_23_gram826 : Tree 12 := .split 0 0x0 1 7 (-150164085663804) box27686_23_gram827 box27686_23_gram828
private theorem box27686_23_gram826_checked : box27686_23_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram825_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram826_run box27686_23_gram826_left_eq box27686_23_gram826_right_eq box27686_23_gram827_checked box27686_23_gram828_checked

private def box27686_23_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram825_right.bind (run row27686Orientation.signs 32 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a375a38493715380a184715371a3517351a0517031403184a7a4754375a17598a387a375a381a380a3715354715371a3517351a940a47575a3a073507371535371a35175a3715354715371a3517351703175a371535371a35175a371535371a351735175a371535371a351715353717351974175a391737153735175a3a351a931))).map Grid.toRows)
private def box27686_23_gram845_run0 : Option (Grid 12) := box27686_23_gram845_run0Rows.map Grid.ofRows
private theorem box27686_23_gram845_run0_eq : (box27686_23_gram825_right.bind (run row27686Orientation.signs 32 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a375a38493715380a184715371a3517351a0517031403184a7a4754375a17598a387a375a381a380a3715354715371a3517351a940a47575a3a073507371535371a35175a3715354715371a3517351703175a371535371a35175a371535371a351735175a371535371a351715353717351974175a391737153735175a3a351a931)) = box27686_23_gram845_run0 := by decide +kernel

private def box27686_23_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram845_run0.bind (run row27686Orientation.signs 32 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a375a38493715380a184715371a3517351a0517031403184a7a4754375a17598a387a375a381a380a3715354715371a3517351a940a47575a3a073507371535371))).map Grid.toRows)
private def box27686_23_gram845_run32 : Option (Grid 12) := box27686_23_gram845_run32Rows.map Grid.ofRows
private theorem box27686_23_gram845_run32_eq : (box27686_23_gram845_run0.bind (run row27686Orientation.signs 32 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a375a38493715380a184715371a3517351a0517031403184a7a4754375a17598a387a375a381a380a3715354715371a3517351a940a47575a3a073507371535371)) = box27686_23_gram845_run32 := by decide +kernel

private def box27686_23_gram845_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram845_run32.bind (run row27686Orientation.signs 26 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a3))).map Grid.toRows)
private def box27686_23_gram845_run64 : Option (Grid 12) := box27686_23_gram845_run64Rows.map Grid.ofRows
private theorem box27686_23_gram845_run64_eq : (box27686_23_gram845_run32.bind (run row27686Orientation.signs 26 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a3)) = box27686_23_gram845_run64 := by decide +kernel

private theorem box27686_23_gram845_run : box27686_23_gram825_right.bind (run row27686Orientation.signs 90 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a375a38493715380a184715371a3517351a0517031403184a7a4754375a17598a387a375a381a380a3715354715371a3517351a940a47575a3a073507371535371a35175a3715354715371a3517351703175a371535371a35175a371535371a351735175a371535371a351715353717351974175a391737153735175a3a351a931) = box27686_23_gram845_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a375a38493715380a184715371a3517351a0517031403184a7a4754375a17598a387a375a381a380a3715354715371a3517351a940a47575a3a073507371535371a35175a3715354715371a3517351703175a371535371a35175a371535371a351735175a371535371a351715353717351974175a391737153735175a3a351a931 box27686_23_gram845_run0_eq (run_from_eq row27686Orientation.signs 32 26 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a375a38493715380a184715371a3517351a0517031403184a7a4754375a17598a387a375a381a380a3715354715371a3517351a940a47575a3a073507371535371 box27686_23_gram845_run32_eq (box27686_23_gram845_run64_eq))

private def box27686_23_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram845_run64 0 0 1 7 (-126059544645236) false).map Grid.toRows)
private def box27686_23_gram845_left : Option (Grid 12) := box27686_23_gram845_leftRows.map Grid.ofRows
private theorem box27686_23_gram845_left_eq : splitChild? row27686Orientation.signs box27686_23_gram845_run64 0 0 1 7 (-126059544645236) false = box27686_23_gram845_left := by decide +kernel

private def box27686_23_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram845_run64 0 0 1 7 (-126059544645236) true).map Grid.toRows)
private def box27686_23_gram845_right : Option (Grid 12) := box27686_23_gram845_rightRows.map Grid.ofRows
private theorem box27686_23_gram845_right_eq : splitChild? row27686Orientation.signs box27686_23_gram845_run64 0 0 1 7 (-126059544645236) true = box27686_23_gram845_right := by decide +kernel

private def box27686_23_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram845_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_23_gram846_run0 : Option (Grid 12) := box27686_23_gram846_run0Rows.map Grid.ofRows
private theorem box27686_23_gram846_run0_eq : (box27686_23_gram845_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_23_gram846_run0 := by decide +kernel

private theorem box27686_23_gram846_run : box27686_23_gram845_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_23_gram846_run0 :=
  box27686_23_gram846_run0_eq

def box27686_23_gram846 : Tree 12 := .close 1 0x7531
private theorem box27686_23_gram846_checked : box27686_23_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram845_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram846_run (by decide +kernel)

private def box27686_23_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram845_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273ba81b781a35173513270b3a9b7a8b398a37575a38793b193ba83a983a973987391735371a35173517051703150319740))).map Grid.toRows)
private def box27686_23_gram847_run0 : Option (Grid 12) := box27686_23_gram847_run0Rows.map Grid.ofRows
private theorem box27686_23_gram847_run0_eq : (box27686_23_gram845_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273ba81b781a35173513270b3a9b7a8b398a37575a38793b193ba83a983a973987391735371a35173517051703150319740)) = box27686_23_gram847_run0 := by decide +kernel

private theorem box27686_23_gram847_run : box27686_23_gram845_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273ba81b781a35173513270b3a9b7a8b398a37575a38793b193ba83a983a973987391735371a35173517051703150319740) = box27686_23_gram847_run0 :=
  box27686_23_gram847_run0_eq

def box27686_23_gram847 : Tree 12 := .close 29 0x52b6b2a3b573a2735273ba81b781a35173513270b3a9b7a8b398a37575a38793b193ba83a983a973987391735371a35173517051703150319740
private theorem box27686_23_gram847_checked : box27686_23_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram845_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram847_run (by decide +kernel)

def box27686_23_gram845 : Tree 12 := .split 90 0xb3a8b398a37587a375a370a35371a3517351a051703140314375a17575a3987390737153705354715371a35173519840974087a375a38493715380a184715371a3517351a0517031403184a7a4754375a17598a387a375a381a380a3715354715371a3517351a940a47575a3a073507371535371a35175a3715354715371a3517351703175a371535371a35175a371535371a351735175a371535371a351715353717351974175a391737153735175a3a351a931 1 7 (-126059544645236) box27686_23_gram846 box27686_23_gram847
private theorem box27686_23_gram845_checked : box27686_23_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram825_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram845_run box27686_23_gram845_left_eq box27686_23_gram845_right_eq box27686_23_gram846_checked box27686_23_gram847_checked

def box27686_23_gram825 : Tree 12 := .split 0 0x0 1 10 (162676291391895) box27686_23_gram826 box27686_23_gram845
private theorem box27686_23_gram825_checked : box27686_23_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram824_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram825_run box27686_23_gram825_left_eq box27686_23_gram825_right_eq box27686_23_gram826_checked box27686_23_gram845_checked

private def box27686_23_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram824_right.bind (run row27686Orientation.signs 4 0x71a5a17571327531))).map Grid.toRows)
private def box27686_23_gram848_run0 : Option (Grid 12) := box27686_23_gram848_run0Rows.map Grid.ofRows
private theorem box27686_23_gram848_run0_eq : (box27686_23_gram824_right.bind (run row27686Orientation.signs 4 0x71a5a17571327531)) = box27686_23_gram848_run0 := by decide +kernel

private theorem box27686_23_gram848_run : box27686_23_gram824_right.bind (run row27686Orientation.signs 4 0x71a5a17571327531) = box27686_23_gram848_run0 :=
  box27686_23_gram848_run0_eq

def box27686_23_gram848 : Tree 12 := .close 4 0x71a5a17571327531
private theorem box27686_23_gram848_checked : box27686_23_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram824_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram848_run (by decide +kernel)

def box27686_23_gram824 : Tree 12 := .split 0 0x0 3 7 (66186997918968) box27686_23_gram825 box27686_23_gram848
theorem box27686_23_gram824_checked : box27686_23_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram788_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram824_run box27686_23_gram824_left_eq box27686_23_gram824_right_eq box27686_23_gram825_checked box27686_23_gram848_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
