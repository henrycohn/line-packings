module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram794_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_12_gram822_run0 : Option (Grid 11) := box36647_12_gram822_run0Rows.map Grid.ofRows
private theorem box36647_12_gram822_run0_eq : (box36647_12_gram794_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_12_gram822_run0 := by decide +kernel

private theorem box36647_12_gram822_run : box36647_12_gram794_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_12_gram822_run0 :=
  box36647_12_gram822_run0_eq

private def box36647_12_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram822_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
private def box36647_12_gram822_left : Option (Grid 11) := box36647_12_gram822_leftRows.map Grid.ofRows
private theorem box36647_12_gram822_left_eq : splitChild? row36647Orientation.signs box36647_12_gram822_run0 0 0 5 6 (50680265935300) false = box36647_12_gram822_left := by decide +kernel

private def box36647_12_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram822_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
private def box36647_12_gram822_right : Option (Grid 11) := box36647_12_gram822_rightRows.map Grid.ofRows
private theorem box36647_12_gram822_right_eq : splitChild? row36647Orientation.signs box36647_12_gram822_run0 0 0 5 6 (50680265935300) true = box36647_12_gram822_right := by decide +kernel

private def box36647_12_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram822_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box36647_12_gram823_run0 : Option (Grid 11) := box36647_12_gram823_run0Rows.map Grid.ofRows
private theorem box36647_12_gram823_run0_eq : (box36647_12_gram822_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_12_gram823_run0 := by decide +kernel

private theorem box36647_12_gram823_run : box36647_12_gram822_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_12_gram823_run0 :=
  box36647_12_gram823_run0_eq

private def box36647_12_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram823_run0 0 0 4 5 (174951694146125) false).map Grid.toRows)
private def box36647_12_gram823_left : Option (Grid 11) := box36647_12_gram823_leftRows.map Grid.ofRows
private theorem box36647_12_gram823_left_eq : splitChild? row36647Orientation.signs box36647_12_gram823_run0 0 0 4 5 (174951694146125) false = box36647_12_gram823_left := by decide +kernel

private def box36647_12_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram823_run0 0 0 4 5 (174951694146125) true).map Grid.toRows)
private def box36647_12_gram823_right : Option (Grid 11) := box36647_12_gram823_rightRows.map Grid.ofRows
private theorem box36647_12_gram823_right_eq : splitChild? row36647Orientation.signs box36647_12_gram823_run0 0 0 4 5 (174951694146125) true = box36647_12_gram823_right := by decide +kernel

private def box36647_12_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram823_left.bind (run row36647Orientation.signs 8 0x516461546451619465a2a26591a49154))).map Grid.toRows)
private def box36647_12_gram824_run0 : Option (Grid 11) := box36647_12_gram824_run0Rows.map Grid.ofRows
private theorem box36647_12_gram824_run0_eq : (box36647_12_gram823_left.bind (run row36647Orientation.signs 8 0x516461546451619465a2a26591a49154)) = box36647_12_gram824_run0 := by decide +kernel

private theorem box36647_12_gram824_run : box36647_12_gram823_left.bind (run row36647Orientation.signs 8 0x516461546451619465a2a26591a49154) = box36647_12_gram824_run0 :=
  box36647_12_gram824_run0_eq

def box36647_12_gram824 : Tree 11 := .close 8 0x516461546451619465a2a26591a49154
private theorem box36647_12_gram824_checked : box36647_12_gram824.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram823_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram824_run (by decide +kernel)

private def box36647_12_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram823_right.bind (run row36647Orientation.signs 8 0x61a561a4a164a461a16561a4619465a2a26591a4a964a451))).map Grid.toRows)
private def box36647_12_gram825_run0 : Option (Grid 11) := box36647_12_gram825_run0Rows.map Grid.ofRows
private theorem box36647_12_gram825_run0_eq : (box36647_12_gram823_right.bind (run row36647Orientation.signs 8 0x61a561a4a164a461a16561a4619465a2a26591a4a964a451)) = box36647_12_gram825_run0 := by decide +kernel

private def box36647_12_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram825_run0.bind (run row36647Orientation.signs 4 0x61a561a4a164a461))).map Grid.toRows)
private def box36647_12_gram825_run8 : Option (Grid 11) := box36647_12_gram825_run8Rows.map Grid.ofRows
private theorem box36647_12_gram825_run8_eq : (box36647_12_gram825_run0.bind (run row36647Orientation.signs 4 0x61a561a4a164a461)) = box36647_12_gram825_run8 := by decide +kernel

private theorem box36647_12_gram825_run : box36647_12_gram823_right.bind (run row36647Orientation.signs 12 0x61a561a4a164a461a16561a4619465a2a26591a4a964a451) = box36647_12_gram825_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x61a561a4a164a461a16561a4619465a2a26591a4a964a451 box36647_12_gram825_run0_eq (box36647_12_gram825_run8_eq)

def box36647_12_gram825 : Tree 11 := .close 12 0x61a561a4a164a461a16561a4619465a2a26591a4a964a451
private theorem box36647_12_gram825_checked : box36647_12_gram825.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram823_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram825_run (by decide +kernel)

def box36647_12_gram823 : Tree 11 := .split 1 0x61a5 4 5 (174951694146125) box36647_12_gram824 box36647_12_gram825
private theorem box36647_12_gram823_checked : box36647_12_gram823.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram822_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram823_run box36647_12_gram823_left_eq box36647_12_gram823_right_eq box36647_12_gram824_checked box36647_12_gram825_checked

private def box36647_12_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram822_right.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_12_gram826_run0 : Option (Grid 11) := box36647_12_gram826_run0Rows.map Grid.ofRows
private theorem box36647_12_gram826_run0_eq : (box36647_12_gram822_right.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_12_gram826_run0 := by decide +kernel

private theorem box36647_12_gram826_run : box36647_12_gram822_right.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_12_gram826_run0 :=
  box36647_12_gram826_run0_eq

private def box36647_12_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram826_run0 0 0 4 5 (174951694146125) false).map Grid.toRows)
private def box36647_12_gram826_left : Option (Grid 11) := box36647_12_gram826_leftRows.map Grid.ofRows
private theorem box36647_12_gram826_left_eq : splitChild? row36647Orientation.signs box36647_12_gram826_run0 0 0 4 5 (174951694146125) false = box36647_12_gram826_left := by decide +kernel

private def box36647_12_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram826_run0 0 0 4 5 (174951694146125) true).map Grid.toRows)
private def box36647_12_gram826_right : Option (Grid 11) := box36647_12_gram826_rightRows.map Grid.ofRows
private theorem box36647_12_gram826_right_eq : splitChild? row36647Orientation.signs box36647_12_gram826_run0 0 0 4 5 (174951694146125) true = box36647_12_gram826_right := by decide +kernel

private def box36647_12_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram826_left.bind (run row36647Orientation.signs 8 0xa9614251619491a46152a96121a691a461946152a96121a691a461947154a96191a46152a961745121a66194715461527451215091a491545041))).map Grid.toRows)
private def box36647_12_gram827_run0 : Option (Grid 11) := box36647_12_gram827_run0Rows.map Grid.ofRows
private theorem box36647_12_gram827_run0_eq : (box36647_12_gram826_left.bind (run row36647Orientation.signs 8 0xa9614251619491a46152a96121a691a461946152a96121a691a461947154a96191a46152a961745121a66194715461527451215091a491545041)) = box36647_12_gram827_run0 := by decide +kernel

private def box36647_12_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram827_run0.bind (run row36647Orientation.signs 8 0xa9614251619491a46152a96121a691a461946152a96121a691a461947154a96191a46152a961745121a6))).map Grid.toRows)
private def box36647_12_gram827_run8 : Option (Grid 11) := box36647_12_gram827_run8Rows.map Grid.ofRows
private theorem box36647_12_gram827_run8_eq : (box36647_12_gram827_run0.bind (run row36647Orientation.signs 8 0xa9614251619491a46152a96121a691a461946152a96121a691a461947154a96191a46152a961745121a6)) = box36647_12_gram827_run8 := by decide +kernel

private def box36647_12_gram827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram827_run8.bind (run row36647Orientation.signs 8 0xa9614251619491a46152a96121a691a461946152a96121a691a4))).map Grid.toRows)
private def box36647_12_gram827_run16 : Option (Grid 11) := box36647_12_gram827_run16Rows.map Grid.ofRows
private theorem box36647_12_gram827_run16_eq : (box36647_12_gram827_run8.bind (run row36647Orientation.signs 8 0xa9614251619491a46152a96121a691a461946152a96121a691a4)) = box36647_12_gram827_run16 := by decide +kernel

private def box36647_12_gram827_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram827_run16.bind (run row36647Orientation.signs 5 0xa9614251619491a46152))).map Grid.toRows)
private def box36647_12_gram827_run24 : Option (Grid 11) := box36647_12_gram827_run24Rows.map Grid.ofRows
private theorem box36647_12_gram827_run24_eq : (box36647_12_gram827_run16.bind (run row36647Orientation.signs 5 0xa9614251619491a46152)) = box36647_12_gram827_run24 := by decide +kernel

private theorem box36647_12_gram827_run : box36647_12_gram826_left.bind (run row36647Orientation.signs 29 0xa9614251619491a46152a96121a691a461946152a96121a691a461947154a96191a46152a961745121a66194715461527451215091a491545041) = box36647_12_gram827_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa9614251619491a46152a96121a691a461946152a96121a691a461947154a96191a46152a961745121a66194715461527451215091a491545041 box36647_12_gram827_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa9614251619491a46152a96121a691a461946152a96121a691a461947154a96191a46152a961745121a6 box36647_12_gram827_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa9614251619491a46152a96121a691a461946152a96121a691a4 box36647_12_gram827_run16_eq (box36647_12_gram827_run24_eq)))

private def box36647_12_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram827_run24 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram827_left : Option (Grid 11) := box36647_12_gram827_leftRows.map Grid.ofRows
private theorem box36647_12_gram827_left_eq : splitChild? row36647Orientation.signs box36647_12_gram827_run24 0 0 4 6 (-125243122861796) false = box36647_12_gram827_left := by decide +kernel

private def box36647_12_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram827_run24 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram827_right : Option (Grid 11) := box36647_12_gram827_rightRows.map Grid.ofRows
private theorem box36647_12_gram827_right_eq : splitChild? row36647Orientation.signs box36647_12_gram827_run24 0 0 4 6 (-125243122861796) true = box36647_12_gram827_right := by decide +kernel

private def box36647_12_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram827_left.bind (run row36647Orientation.signs 8 0xa7917691a96191645042425121a6618481a9769498649164))).map Grid.toRows)
private def box36647_12_gram828_run0 : Option (Grid 11) := box36647_12_gram828_run0Rows.map Grid.ofRows
private theorem box36647_12_gram828_run0_eq : (box36647_12_gram827_left.bind (run row36647Orientation.signs 8 0xa7917691a96191645042425121a6618481a9769498649164)) = box36647_12_gram828_run0 := by decide +kernel

private def box36647_12_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram828_run0.bind (run row36647Orientation.signs 4 0xa7917691a9619164))).map Grid.toRows)
private def box36647_12_gram828_run8 : Option (Grid 11) := box36647_12_gram828_run8Rows.map Grid.ofRows
private theorem box36647_12_gram828_run8_eq : (box36647_12_gram828_run0.bind (run row36647Orientation.signs 4 0xa7917691a9619164)) = box36647_12_gram828_run8 := by decide +kernel

private theorem box36647_12_gram828_run : box36647_12_gram827_left.bind (run row36647Orientation.signs 12 0xa7917691a96191645042425121a6618481a9769498649164) = box36647_12_gram828_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa7917691a96191645042425121a6618481a9769498649164 box36647_12_gram828_run0_eq (box36647_12_gram828_run8_eq)

private def box36647_12_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram828_run8 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram828_left : Option (Grid 11) := box36647_12_gram828_leftRows.map Grid.ofRows
private theorem box36647_12_gram828_left_eq : splitChild? row36647Orientation.signs box36647_12_gram828_run8 0 0 5 6 (75534551577465) false = box36647_12_gram828_left := by decide +kernel

private def box36647_12_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram828_run8 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram828_right : Option (Grid 11) := box36647_12_gram828_rightRows.map Grid.ofRows
private theorem box36647_12_gram828_right_eq : splitChild? row36647Orientation.signs box36647_12_gram828_run8 0 0 5 6 (75534551577465) true = box36647_12_gram828_right := by decide +kernel

private def box36647_12_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram828_left.bind (run row36647Orientation.signs 5 0x51646154546161546152))).map Grid.toRows)
private def box36647_12_gram829_run0 : Option (Grid 11) := box36647_12_gram829_run0Rows.map Grid.ofRows
private theorem box36647_12_gram829_run0_eq : (box36647_12_gram828_left.bind (run row36647Orientation.signs 5 0x51646154546161546152)) = box36647_12_gram829_run0 := by decide +kernel

private theorem box36647_12_gram829_run : box36647_12_gram828_left.bind (run row36647Orientation.signs 5 0x51646154546161546152) = box36647_12_gram829_run0 :=
  box36647_12_gram829_run0_eq

def box36647_12_gram829 : Tree 11 := .close 5 0x51646154546161546152
private theorem box36647_12_gram829_checked : box36647_12_gram829.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram828_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram829_run (by decide +kernel)

private def box36647_12_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram828_right.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264a1648254437274627691a46174514251405172a5a765a2657165216591646152))).map Grid.toRows)
private def box36647_12_gram830_run0 : Option (Grid 11) := box36647_12_gram830_run0Rows.map Grid.ofRows
private theorem box36647_12_gram830_run0_eq : (box36647_12_gram828_right.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264a1648254437274627691a46174514251405172a5a765a2657165216591646152)) = box36647_12_gram830_run0 := by decide +kernel

private def box36647_12_gram830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram830_run0.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264a1648254437274627691a46174514251))).map Grid.toRows)
private def box36647_12_gram830_run8 : Option (Grid 11) := box36647_12_gram830_run8Rows.map Grid.ofRows
private theorem box36647_12_gram830_run8_eq : (box36647_12_gram830_run0.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264a1648254437274627691a46174514251)) = box36647_12_gram830_run8 := by decide +kernel

private def box36647_12_gram830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram830_run8.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264))).map Grid.toRows)
private def box36647_12_gram830_run16 : Option (Grid 11) := box36647_12_gram830_run16Rows.map Grid.ofRows
private theorem box36647_12_gram830_run16_eq : (box36647_12_gram830_run8.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264)) = box36647_12_gram830_run16 := by decide +kernel

private def box36647_12_gram830_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram830_run16.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a6))).map Grid.toRows)
private def box36647_12_gram830_run24 : Option (Grid 11) := box36647_12_gram830_run24Rows.map Grid.ofRows
private theorem box36647_12_gram830_run24_eq : (box36647_12_gram830_run16.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a6)) = box36647_12_gram830_run24 := by decide +kernel

private def box36647_12_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram830_run24.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a264))).map Grid.toRows)
private def box36647_12_gram830_run32 : Option (Grid 11) := box36647_12_gram830_run32Rows.map Grid.ofRows
private theorem box36647_12_gram830_run32_eq : (box36647_12_gram830_run24.bind (run row36647Orientation.signs 8 0x2130219692a432a491a461a431a4a264)) = box36647_12_gram830_run32 := by decide +kernel

private theorem box36647_12_gram830_run : box36647_12_gram828_right.bind (run row36647Orientation.signs 40 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264a1648254437274627691a46174514251405172a5a765a2657165216591646152) = box36647_12_gram830_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264a1648254437274627691a46174514251405172a5a765a2657165216591646152 box36647_12_gram830_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264a1648254437274627691a46174514251 box36647_12_gram830_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264 box36647_12_gram830_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a6 box36647_12_gram830_run24_eq (box36647_12_gram830_run32_eq))))

def box36647_12_gram830 : Tree 11 := .close 40 0x2130219692a432a491a461a431a4a2644382a391a961a46142513240312082a642962196927686a492a491a461a4a264a1648254437274627691a46174514251405172a5a765a2657165216591646152
private theorem box36647_12_gram830_checked : box36647_12_gram830.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram828_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram830_run (by decide +kernel)

def box36647_12_gram828 : Tree 11 := .split 12 0xa7917691a96191645042425121a6618481a9769498649164 5 6 (75534551577465) box36647_12_gram829 box36647_12_gram830
private theorem box36647_12_gram828_checked : box36647_12_gram828.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram827_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram828_run box36647_12_gram828_left_eq box36647_12_gram828_right_eq box36647_12_gram829_checked box36647_12_gram830_checked

private def box36647_12_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram827_right.bind (run row36647Orientation.signs 4 0x61a561a4a164a462))).map Grid.toRows)
private def box36647_12_gram831_run0 : Option (Grid 11) := box36647_12_gram831_run0Rows.map Grid.ofRows
private theorem box36647_12_gram831_run0_eq : (box36647_12_gram827_right.bind (run row36647Orientation.signs 4 0x61a561a4a164a462)) = box36647_12_gram831_run0 := by decide +kernel

private theorem box36647_12_gram831_run : box36647_12_gram827_right.bind (run row36647Orientation.signs 4 0x61a561a4a164a462) = box36647_12_gram831_run0 :=
  box36647_12_gram831_run0_eq

def box36647_12_gram831 : Tree 11 := .close 4 0x61a561a4a164a462
private theorem box36647_12_gram831_checked : box36647_12_gram831.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram827_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram831_run (by decide +kernel)

def box36647_12_gram827 : Tree 11 := .split 29 0xa9614251619491a46152a96121a691a461946152a96121a691a461947154a96191a46152a961745121a66194715461527451215091a491545041 4 6 (-125243122861796) box36647_12_gram828 box36647_12_gram831
private theorem box36647_12_gram827_checked : box36647_12_gram827.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram826_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram827_run box36647_12_gram827_left_eq box36647_12_gram827_right_eq box36647_12_gram828_checked box36647_12_gram831_checked

private def box36647_12_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram826_right.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152a961745121a661a4619471546152745121a9927691a4a96481547154a4517451))).map Grid.toRows)
private def box36647_12_gram832_run0 : Option (Grid 11) := box36647_12_gram832_run0Rows.map Grid.ofRows
private theorem box36647_12_gram832_run0_eq : (box36647_12_gram826_right.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152a961745121a661a4619471546152745121a9927691a4a96481547154a4517451)) = box36647_12_gram832_run0 := by decide +kernel

private def box36647_12_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run0.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152a961745121a661a46194715461527451))).map Grid.toRows)
private def box36647_12_gram832_run8 : Option (Grid 11) := box36647_12_gram832_run8Rows.map Grid.ofRows
private theorem box36647_12_gram832_run8_eq : (box36647_12_gram832_run0.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152a961745121a661a46194715461527451)) = box36647_12_gram832_run8 := by decide +kernel

private def box36647_12_gram832_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run8.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152))).map Grid.toRows)
private def box36647_12_gram832_run16 : Option (Grid 11) := box36647_12_gram832_run16Rows.map Grid.ofRows
private theorem box36647_12_gram832_run16_eq : (box36647_12_gram832_run8.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152)) = box36647_12_gram832_run16 := by decide +kernel

private def box36647_12_gram832_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run16.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461))).map Grid.toRows)
private def box36647_12_gram832_run24 : Option (Grid 11) := box36647_12_gram832_run24Rows.map Grid.ofRows
private theorem box36647_12_gram832_run24_eq : (box36647_12_gram832_run16.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461)) = box36647_12_gram832_run24 := by decide +kernel

private def box36647_12_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run24.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a4))).map Grid.toRows)
private def box36647_12_gram832_run32 : Option (Grid 11) := box36647_12_gram832_run32Rows.map Grid.ofRows
private theorem box36647_12_gram832_run32_eq : (box36647_12_gram832_run24.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a4)) = box36647_12_gram832_run32 := by decide +kernel

private def box36647_12_gram832_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run32.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475))).map Grid.toRows)
private def box36647_12_gram832_run40 : Option (Grid 11) := box36647_12_gram832_run40Rows.map Grid.ofRows
private theorem box36647_12_gram832_run40_eq : (box36647_12_gram832_run32.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475)) = box36647_12_gram832_run40 := by decide +kernel

private def box36647_12_gram832_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run40.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a4))).map Grid.toRows)
private def box36647_12_gram832_run48 : Option (Grid 11) := box36647_12_gram832_run48Rows.map Grid.ofRows
private theorem box36647_12_gram832_run48_eq : (box36647_12_gram832_run40.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a4)) = box36647_12_gram832_run48 := by decide +kernel

private def box36647_12_gram832_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run48.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a391))).map Grid.toRows)
private def box36647_12_gram832_run56 : Option (Grid 11) := box36647_12_gram832_run56Rows.map Grid.ofRows
private theorem box36647_12_gram832_run56_eq : (box36647_12_gram832_run48.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a391)) = box36647_12_gram832_run56 := by decide +kernel

private def box36647_12_gram832_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run56.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a83176))).map Grid.toRows)
private def box36647_12_gram832_run64 : Option (Grid 11) := box36647_12_gram832_run64Rows.map Grid.ofRows
private theorem box36647_12_gram832_run64_eq : (box36647_12_gram832_run56.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a83176)) = box36647_12_gram832_run64 := by decide +kernel

private def box36647_12_gram832_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run64.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691))).map Grid.toRows)
private def box36647_12_gram832_run72 : Option (Grid 11) := box36647_12_gram832_run72Rows.map Grid.ofRows
private theorem box36647_12_gram832_run72_eq : (box36647_12_gram832_run64.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691)) = box36647_12_gram832_run72 := by decide +kernel

private def box36647_12_gram832_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run72.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176))).map Grid.toRows)
private def box36647_12_gram832_run80 : Option (Grid 11) := box36647_12_gram832_run80Rows.map Grid.ofRows
private theorem box36647_12_gram832_run80_eq : (box36647_12_gram832_run72.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176)) = box36647_12_gram832_run80 := by decide +kernel

private def box36647_12_gram832_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run80.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461))).map Grid.toRows)
private def box36647_12_gram832_run88 : Option (Grid 11) := box36647_12_gram832_run88Rows.map Grid.ofRows
private theorem box36647_12_gram832_run88_eq : (box36647_12_gram832_run80.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461)) = box36647_12_gram832_run88 := by decide +kernel

private def box36647_12_gram832_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run88.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a4757165))).map Grid.toRows)
private def box36647_12_gram832_run96 : Option (Grid 11) := box36647_12_gram832_run96Rows.map Grid.ofRows
private theorem box36647_12_gram832_run96_eq : (box36647_12_gram832_run88.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a4757165)) = box36647_12_gram832_run96 := by decide +kernel

private def box36647_12_gram832_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run96.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a3914251))).map Grid.toRows)
private def box36647_12_gram832_run104 : Option (Grid 11) := box36647_12_gram832_run104Rows.map Grid.ofRows
private theorem box36647_12_gram832_run104_eq : (box36647_12_gram832_run96.bind (run row36647Orientation.signs 8 0x63a882a681a631762176716598a491a461a48254867287327691a3914251)) = box36647_12_gram832_run104 := by decide +kernel

private def box36647_12_gram832_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_run104.bind (run row36647Orientation.signs 7 0x63a882a681a631762176716598a4))).map Grid.toRows)
private def box36647_12_gram832_run112 : Option (Grid 11) := box36647_12_gram832_run112Rows.map Grid.ofRows
private theorem box36647_12_gram832_run112_eq : (box36647_12_gram832_run104.bind (run row36647Orientation.signs 7 0x63a882a681a631762176716598a4)) = box36647_12_gram832_run112 := by decide +kernel

private theorem box36647_12_gram832_run : box36647_12_gram826_right.bind (run row36647Orientation.signs 119 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152a961745121a661a4619471546152745121a9927691a4a96481547154a4517451) = box36647_12_gram832_run112 :=
  run_from_eq row36647Orientation.signs 8 111 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152a961745121a661a4619471546152745121a9927691a4a96481547154a4517451 box36647_12_gram832_run0_eq (run_from_eq row36647Orientation.signs 8 103 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152a961745121a661a46194715461527451 box36647_12_gram832_run8_eq (run_from_eq row36647Orientation.signs 8 95 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152 box36647_12_gram832_run16_eq (run_from_eq row36647Orientation.signs 8 87 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461 box36647_12_gram832_run24_eq (run_from_eq row36647Orientation.signs 8 79 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a4 box36647_12_gram832_run32_eq (run_from_eq row36647Orientation.signs 8 71 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475 box36647_12_gram832_run40_eq (run_from_eq row36647Orientation.signs 8 63 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a4 box36647_12_gram832_run48_eq (run_from_eq row36647Orientation.signs 8 55 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a391 box36647_12_gram832_run56_eq (run_from_eq row36647Orientation.signs 8 47 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a83176 box36647_12_gram832_run64_eq (run_from_eq row36647Orientation.signs 8 39 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691 box36647_12_gram832_run72_eq (run_from_eq row36647Orientation.signs 8 31 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176 box36647_12_gram832_run80_eq (run_from_eq row36647Orientation.signs 8 23 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461 box36647_12_gram832_run88_eq (run_from_eq row36647Orientation.signs 8 15 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a4757165 box36647_12_gram832_run96_eq (run_from_eq row36647Orientation.signs 8 7 0x63a882a681a631762176716598a491a461a48254867287327691a3914251 box36647_12_gram832_run104_eq (box36647_12_gram832_run112_eq))))))))))))))

private def box36647_12_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram832_run112 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram832_left : Option (Grid 11) := box36647_12_gram832_leftRows.map Grid.ofRows
private theorem box36647_12_gram832_left_eq : splitChild? row36647Orientation.signs box36647_12_gram832_run112 0 0 4 6 (-125243122861796) false = box36647_12_gram832_left := by decide +kernel

private def box36647_12_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram832_run112 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram832_right : Option (Grid 11) := box36647_12_gram832_rightRows.map Grid.ofRows
private theorem box36647_12_gram832_right_eq : splitChild? row36647Orientation.signs box36647_12_gram832_run112 0 0 4 6 (-125243122861796) true = box36647_12_gram832_right := by decide +kernel

private def box36647_12_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_left.bind (run row36647Orientation.signs 8 0x8276768572858275726363728732653276918541321063a8537682763176728586757165859461849864816486726372873295a1769131203210))).map Grid.toRows)
private def box36647_12_gram833_run0 : Option (Grid 11) := box36647_12_gram833_run0Rows.map Grid.ofRows
private theorem box36647_12_gram833_run0_eq : (box36647_12_gram832_left.bind (run row36647Orientation.signs 8 0x8276768572858275726363728732653276918541321063a8537682763176728586757165859461849864816486726372873295a1769131203210)) = box36647_12_gram833_run0 := by decide +kernel

private def box36647_12_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram833_run0.bind (run row36647Orientation.signs 8 0x8276768572858275726363728732653276918541321063a8537682763176728586757165859461849864))).map Grid.toRows)
private def box36647_12_gram833_run8 : Option (Grid 11) := box36647_12_gram833_run8Rows.map Grid.ofRows
private theorem box36647_12_gram833_run8_eq : (box36647_12_gram833_run0.bind (run row36647Orientation.signs 8 0x8276768572858275726363728732653276918541321063a8537682763176728586757165859461849864)) = box36647_12_gram833_run8 := by decide +kernel

private def box36647_12_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram833_run8.bind (run row36647Orientation.signs 8 0x8276768572858275726363728732653276918541321063a85376))).map Grid.toRows)
private def box36647_12_gram833_run16 : Option (Grid 11) := box36647_12_gram833_run16Rows.map Grid.ofRows
private theorem box36647_12_gram833_run16_eq : (box36647_12_gram833_run8.bind (run row36647Orientation.signs 8 0x8276768572858275726363728732653276918541321063a85376)) = box36647_12_gram833_run16 := by decide +kernel

private def box36647_12_gram833_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram833_run16.bind (run row36647Orientation.signs 5 0x82767685728582757263))).map Grid.toRows)
private def box36647_12_gram833_run24 : Option (Grid 11) := box36647_12_gram833_run24Rows.map Grid.ofRows
private theorem box36647_12_gram833_run24_eq : (box36647_12_gram833_run16.bind (run row36647Orientation.signs 5 0x82767685728582757263)) = box36647_12_gram833_run24 := by decide +kernel

private theorem box36647_12_gram833_run : box36647_12_gram832_left.bind (run row36647Orientation.signs 29 0x8276768572858275726363728732653276918541321063a8537682763176728586757165859461849864816486726372873295a1769131203210) = box36647_12_gram833_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x8276768572858275726363728732653276918541321063a8537682763176728586757165859461849864816486726372873295a1769131203210 box36647_12_gram833_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x8276768572858275726363728732653276918541321063a8537682763176728586757165859461849864 box36647_12_gram833_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x8276768572858275726363728732653276918541321063a85376 box36647_12_gram833_run16_eq (box36647_12_gram833_run24_eq)))

def box36647_12_gram833 : Tree 11 := .close 29 0x8276768572858275726363728732653276918541321063a8537682763176728586757165859461849864816486726372873295a1769131203210
private theorem box36647_12_gram833_checked : box36647_12_gram833.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram832_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram833_run (by decide +kernel)

private def box36647_12_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram832_right.bind (run row36647Orientation.signs 3 0x61a561a4a164))).map Grid.toRows)
private def box36647_12_gram834_run0 : Option (Grid 11) := box36647_12_gram834_run0Rows.map Grid.ofRows
private theorem box36647_12_gram834_run0_eq : (box36647_12_gram832_right.bind (run row36647Orientation.signs 3 0x61a561a4a164)) = box36647_12_gram834_run0 := by decide +kernel

private theorem box36647_12_gram834_run : box36647_12_gram832_right.bind (run row36647Orientation.signs 3 0x61a561a4a164) = box36647_12_gram834_run0 :=
  box36647_12_gram834_run0_eq

def box36647_12_gram834 : Tree 11 := .close 3 0x61a561a4a164
private theorem box36647_12_gram834_checked : box36647_12_gram834.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram832_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram834_run (by decide +kernel)

def box36647_12_gram832 : Tree 11 := .split 119 0x63a882a681a631762176716598a491a461a48254867287327691a39142513120321063a882a631762176a475716591a461a4825486729372873276917461a36142513120321063a882a631762176a475716586a491a461a4825463727691a391a961746142513120321063a831762176a475716591a461a463727691a3917461312063a82176a475716586a491a461a47691a391a961746131202176a475716591a461a476917461a475716591a461a476917461a4757165a79176917461716591a461a47691a46191a471546152a961745121a661a4619471546152745121a9927691a4a96481547154a4517451 4 6 (-125243122861796) box36647_12_gram833 box36647_12_gram834
private theorem box36647_12_gram832_checked : box36647_12_gram832.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram826_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram832_run box36647_12_gram832_left_eq box36647_12_gram832_right_eq box36647_12_gram833_checked box36647_12_gram834_checked

def box36647_12_gram826 : Tree 11 := .split 2 0x42a6a265 4 5 (174951694146125) box36647_12_gram827 box36647_12_gram832
private theorem box36647_12_gram826_checked : box36647_12_gram826.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram822_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram826_run box36647_12_gram826_left_eq box36647_12_gram826_right_eq box36647_12_gram827_checked box36647_12_gram832_checked

def box36647_12_gram822 : Tree 11 := .split 1 0xa964 5 6 (50680265935300) box36647_12_gram823 box36647_12_gram826
theorem box36647_12_gram822_checked : box36647_12_gram822.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram794_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram822_run box36647_12_gram822_left_eq box36647_12_gram822_right_eq box36647_12_gram823_checked box36647_12_gram826_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
