module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram737_right.bind (run row12112Orientation.signs 20 0x42103210213032107283213032102130321021303210213032106130213032104253603272302130))).map Grid.toRows)
private def box12112_20_gram817_run0 : Option (Grid 12) := box12112_20_gram817_run0Rows.map Grid.ofRows
private theorem box12112_20_gram817_run0_eq : (box12112_20_gram737_right.bind (run row12112Orientation.signs 20 0x42103210213032107283213032102130321021303210213032106130213032104253603272302130)) = box12112_20_gram817_run0 := by decide +kernel

private theorem box12112_20_gram817_run : box12112_20_gram737_right.bind (run row12112Orientation.signs 20 0x42103210213032107283213032102130321021303210213032106130213032104253603272302130) = box12112_20_gram817_run0 :=
  box12112_20_gram817_run0_eq

private def box12112_20_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram817_run0 0 0 3 6 (65107119712877) false).map Grid.toRows)
private def box12112_20_gram817_left : Option (Grid 12) := box12112_20_gram817_leftRows.map Grid.ofRows
private theorem box12112_20_gram817_left_eq : splitChild? row12112Orientation.signs box12112_20_gram817_run0 0 0 3 6 (65107119712877) false = box12112_20_gram817_left := by decide +kernel

private def box12112_20_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram817_run0 0 0 3 6 (65107119712877) true).map Grid.toRows)
private def box12112_20_gram817_right : Option (Grid 12) := box12112_20_gram817_rightRows.map Grid.ofRows
private theorem box12112_20_gram817_right_eq : splitChild? row12112Orientation.signs box12112_20_gram817_run0 0 0 3 6 (65107119712877) true = box12112_20_gram817_right := by decide +kernel

private def box12112_20_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram817_left.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_20_gram818_run0 : Option (Grid 12) := box12112_20_gram818_run0Rows.map Grid.ofRows
private theorem box12112_20_gram818_run0_eq : (box12112_20_gram817_left.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_20_gram818_run0 := by decide +kernel

private theorem box12112_20_gram818_run : box12112_20_gram817_left.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_20_gram818_run0 :=
  box12112_20_gram818_run0_eq

private def box12112_20_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram818_run0 0 0 2 8 (-70221029188515) false).map Grid.toRows)
private def box12112_20_gram818_left : Option (Grid 12) := box12112_20_gram818_leftRows.map Grid.ofRows
private theorem box12112_20_gram818_left_eq : splitChild? row12112Orientation.signs box12112_20_gram818_run0 0 0 2 8 (-70221029188515) false = box12112_20_gram818_left := by decide +kernel

private def box12112_20_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram818_run0 0 0 2 8 (-70221029188515) true).map Grid.toRows)
private def box12112_20_gram818_right : Option (Grid 12) := box12112_20_gram818_rightRows.map Grid.ofRows
private theorem box12112_20_gram818_right_eq : splitChild? row12112Orientation.signs box12112_20_gram818_run0 0 0 2 8 (-70221029188515) true = box12112_20_gram818_right := by decide +kernel

private def box12112_20_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram818_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_20_gram819_run0 : Option (Grid 12) := box12112_20_gram819_run0Rows.map Grid.ofRows
private theorem box12112_20_gram819_run0_eq : (box12112_20_gram818_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_20_gram819_run0 := by decide +kernel

private theorem box12112_20_gram819_run : box12112_20_gram818_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_20_gram819_run0 :=
  box12112_20_gram819_run0_eq

private def box12112_20_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram819_run0 0 0 3 6 (41347146304805) false).map Grid.toRows)
private def box12112_20_gram819_left : Option (Grid 12) := box12112_20_gram819_leftRows.map Grid.ofRows
private theorem box12112_20_gram819_left_eq : splitChild? row12112Orientation.signs box12112_20_gram819_run0 0 0 3 6 (41347146304805) false = box12112_20_gram819_left := by decide +kernel

private def box12112_20_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram819_run0 0 0 3 6 (41347146304805) true).map Grid.toRows)
private def box12112_20_gram819_right : Option (Grid 12) := box12112_20_gram819_rightRows.map Grid.ofRows
private theorem box12112_20_gram819_right_eq : splitChild? row12112Orientation.signs box12112_20_gram819_run0 0 0 3 6 (41347146304805) true = box12112_20_gram819_right := by decide +kernel

private def box12112_20_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram819_left.bind (run row12112Orientation.signs 3 0x902192717683))).map Grid.toRows)
private def box12112_20_gram820_run0 : Option (Grid 12) := box12112_20_gram820_run0Rows.map Grid.ofRows
private theorem box12112_20_gram820_run0_eq : (box12112_20_gram819_left.bind (run row12112Orientation.signs 3 0x902192717683)) = box12112_20_gram820_run0 := by decide +kernel

private theorem box12112_20_gram820_run : box12112_20_gram819_left.bind (run row12112Orientation.signs 3 0x902192717683) = box12112_20_gram820_run0 :=
  box12112_20_gram820_run0_eq

private def box12112_20_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram820_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram820_left : Option (Grid 12) := box12112_20_gram820_leftRows.map Grid.ofRows
private theorem box12112_20_gram820_left_eq : splitChild? row12112Orientation.signs box12112_20_gram820_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram820_left := by decide +kernel

private def box12112_20_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram820_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram820_right : Option (Grid 12) := box12112_20_gram820_rightRows.map Grid.ofRows
private theorem box12112_20_gram820_right_eq : splitChild? row12112Orientation.signs box12112_20_gram820_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram820_right := by decide +kernel

private def box12112_20_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram820_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_20_gram821_run0 : Option (Grid 12) := box12112_20_gram821_run0Rows.map Grid.ofRows
private theorem box12112_20_gram821_run0_eq : (box12112_20_gram820_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_20_gram821_run0 := by decide +kernel

private theorem box12112_20_gram821_run : box12112_20_gram820_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_20_gram821_run0 :=
  box12112_20_gram821_run0_eq

private def box12112_20_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram821_run0 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram821_left : Option (Grid 12) := box12112_20_gram821_leftRows.map Grid.ofRows
private theorem box12112_20_gram821_left_eq : splitChild? row12112Orientation.signs box12112_20_gram821_run0 0 0 3 6 (29467159600769) false = box12112_20_gram821_left := by decide +kernel

private def box12112_20_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram821_run0 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram821_right : Option (Grid 12) := box12112_20_gram821_rightRows.map Grid.ofRows
private theorem box12112_20_gram821_right_eq : splitChild? row12112Orientation.signs box12112_20_gram821_run0 0 0 3 6 (29467159600769) true = box12112_20_gram821_right := by decide +kernel

private def box12112_20_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram821_left.bind (run row12112Orientation.signs 12 0x869070639071768391838673706393629062863276326032))).map Grid.toRows)
private def box12112_20_gram822_run0 : Option (Grid 12) := box12112_20_gram822_run0Rows.map Grid.ofRows
private theorem box12112_20_gram822_run0_eq : (box12112_20_gram821_left.bind (run row12112Orientation.signs 12 0x869070639071768391838673706393629062863276326032)) = box12112_20_gram822_run0 := by decide +kernel

private theorem box12112_20_gram822_run : box12112_20_gram821_left.bind (run row12112Orientation.signs 12 0x869070639071768391838673706393629062863276326032) = box12112_20_gram822_run0 :=
  box12112_20_gram822_run0_eq

private def box12112_20_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram822_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram822_left : Option (Grid 12) := box12112_20_gram822_leftRows.map Grid.ofRows
private theorem box12112_20_gram822_left_eq : splitChild? row12112Orientation.signs box12112_20_gram822_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram822_left := by decide +kernel

private def box12112_20_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram822_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram822_right : Option (Grid 12) := box12112_20_gram822_rightRows.map Grid.ofRows
private theorem box12112_20_gram822_right_eq : splitChild? row12112Orientation.signs box12112_20_gram822_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram822_right := by decide +kernel

private def box12112_20_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram822_left.bind (run row12112Orientation.signs 13 0x9183816386928192938291729362927192867283918386328132))).map Grid.toRows)
private def box12112_20_gram823_run0 : Option (Grid 12) := box12112_20_gram823_run0Rows.map Grid.ofRows
private theorem box12112_20_gram823_run0_eq : (box12112_20_gram822_left.bind (run row12112Orientation.signs 13 0x9183816386928192938291729362927192867283918386328132)) = box12112_20_gram823_run0 := by decide +kernel

private theorem box12112_20_gram823_run : box12112_20_gram822_left.bind (run row12112Orientation.signs 13 0x9183816386928192938291729362927192867283918386328132) = box12112_20_gram823_run0 :=
  box12112_20_gram823_run0_eq

def box12112_20_gram823 : Tree 12 := .close 13 0x9183816386928192938291729362927192867283918386328132
private theorem box12112_20_gram823_checked : box12112_20_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram822_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram823_run (by decide +kernel)

private def box12112_20_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram822_right.bind (run row12112Orientation.signs 2 0x86909071))).map Grid.toRows)
private def box12112_20_gram824_run0 : Option (Grid 12) := box12112_20_gram824_run0Rows.map Grid.ofRows
private theorem box12112_20_gram824_run0_eq : (box12112_20_gram822_right.bind (run row12112Orientation.signs 2 0x86909071)) = box12112_20_gram824_run0 := by decide +kernel

private theorem box12112_20_gram824_run : box12112_20_gram822_right.bind (run row12112Orientation.signs 2 0x86909071) = box12112_20_gram824_run0 :=
  box12112_20_gram824_run0_eq

private def box12112_20_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram824_run0 0 0 2 3 (95430199590647) false).map Grid.toRows)
private def box12112_20_gram824_left : Option (Grid 12) := box12112_20_gram824_leftRows.map Grid.ofRows
private theorem box12112_20_gram824_left_eq : splitChild? row12112Orientation.signs box12112_20_gram824_run0 0 0 2 3 (95430199590647) false = box12112_20_gram824_left := by decide +kernel

private def box12112_20_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram824_run0 0 0 2 3 (95430199590647) true).map Grid.toRows)
private def box12112_20_gram824_right : Option (Grid 12) := box12112_20_gram824_rightRows.map Grid.ofRows
private theorem box12112_20_gram824_right_eq : splitChild? row12112Orientation.signs box12112_20_gram824_run0 0 0 2 3 (95430199590647) true = box12112_20_gram824_right := by decide +kernel

private def box12112_20_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram824_left.bind (run row12112Orientation.signs 30 0x846242818461864184218690643042304210406384539062813280329071403143217183816380638632439186909183936281326132603292712130))).map Grid.toRows)
private def box12112_20_gram825_run0 : Option (Grid 12) := box12112_20_gram825_run0Rows.map Grid.ofRows
private theorem box12112_20_gram825_run0_eq : (box12112_20_gram824_left.bind (run row12112Orientation.signs 30 0x846242818461864184218690643042304210406384539062813280329071403143217183816380638632439186909183936281326132603292712130)) = box12112_20_gram825_run0 := by decide +kernel

private theorem box12112_20_gram825_run : box12112_20_gram824_left.bind (run row12112Orientation.signs 30 0x846242818461864184218690643042304210406384539062813280329071403143217183816380638632439186909183936281326132603292712130) = box12112_20_gram825_run0 :=
  box12112_20_gram825_run0_eq

def box12112_20_gram825 : Tree 12 := .close 30 0x846242818461864184218690643042304210406384539062813280329071403143217183816380638632439186909183936281326132603292712130
private theorem box12112_20_gram825_checked : box12112_20_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram824_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram825_run (by decide +kernel)

private def box12112_20_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram824_right.bind (run row12112Orientation.signs 20 0x81968193918381638692938293628132613292712130321092867283918393628632813292712130))).map Grid.toRows)
private def box12112_20_gram826_run0 : Option (Grid 12) := box12112_20_gram826_run0Rows.map Grid.ofRows
private theorem box12112_20_gram826_run0_eq : (box12112_20_gram824_right.bind (run row12112Orientation.signs 20 0x81968193918381638692938293628132613292712130321092867283918393628632813292712130)) = box12112_20_gram826_run0 := by decide +kernel

private theorem box12112_20_gram826_run : box12112_20_gram824_right.bind (run row12112Orientation.signs 20 0x81968193918381638692938293628132613292712130321092867283918393628632813292712130) = box12112_20_gram826_run0 :=
  box12112_20_gram826_run0_eq

def box12112_20_gram826 : Tree 12 := .close 20 0x81968193918381638692938293628132613292712130321092867283918393628632813292712130
private theorem box12112_20_gram826_checked : box12112_20_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram824_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram826_run (by decide +kernel)

def box12112_20_gram824 : Tree 12 := .split 2 0x86909071 2 3 (95430199590647) box12112_20_gram825 box12112_20_gram826
private theorem box12112_20_gram824_checked : box12112_20_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram822_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram824_run box12112_20_gram824_left_eq box12112_20_gram824_right_eq box12112_20_gram825_checked box12112_20_gram826_checked

def box12112_20_gram822 : Tree 12 := .split 12 0x869070639071768391838673706393629062863276326032 2 8 (-104582511931713) box12112_20_gram823 box12112_20_gram824
private theorem box12112_20_gram822_checked : box12112_20_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram821_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram822_run box12112_20_gram822_left_eq box12112_20_gram822_right_eq box12112_20_gram823_checked box12112_20_gram824_checked

private def box12112_20_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram821_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_20_gram827_run0 : Option (Grid 12) := box12112_20_gram827_run0Rows.map Grid.ofRows
private theorem box12112_20_gram827_run0_eq : (box12112_20_gram821_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_20_gram827_run0 := by decide +kernel

private theorem box12112_20_gram827_run : box12112_20_gram821_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_20_gram827_run0 :=
  box12112_20_gram827_run0_eq

private def box12112_20_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram827_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram827_left : Option (Grid 12) := box12112_20_gram827_leftRows.map Grid.ofRows
private theorem box12112_20_gram827_left_eq : splitChild? row12112Orientation.signs box12112_20_gram827_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram827_left := by decide +kernel

private def box12112_20_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram827_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram827_right : Option (Grid 12) := box12112_20_gram827_rightRows.map Grid.ofRows
private theorem box12112_20_gram827_right_eq : splitChild? row12112Orientation.signs box12112_20_gram827_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram827_right := by decide +kernel

private def box12112_20_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram827_left.bind (run row12112Orientation.signs 19 0x6194648386928491439192719286819397839183869293829362927192867283918386328132))).map Grid.toRows)
private def box12112_20_gram828_run0 : Option (Grid 12) := box12112_20_gram828_run0Rows.map Grid.ofRows
private theorem box12112_20_gram828_run0_eq : (box12112_20_gram827_left.bind (run row12112Orientation.signs 19 0x6194648386928491439192719286819397839183869293829362927192867283918386328132)) = box12112_20_gram828_run0 := by decide +kernel

private theorem box12112_20_gram828_run : box12112_20_gram827_left.bind (run row12112Orientation.signs 19 0x6194648386928491439192719286819397839183869293829362927192867283918386328132) = box12112_20_gram828_run0 :=
  box12112_20_gram828_run0_eq

def box12112_20_gram828 : Tree 12 := .close 19 0x6194648386928491439192719286819397839183869293829362927192867283918386328132
private theorem box12112_20_gram828_checked : box12112_20_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram827_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram828_run (by decide +kernel)

private theorem box12112_20_gram829_run : box12112_20_gram827_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram827_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram827_right

private def box12112_20_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram827_right 0 0 2 3 (95430199590647) false).map Grid.toRows)
private def box12112_20_gram829_left : Option (Grid 12) := box12112_20_gram829_leftRows.map Grid.ofRows
private theorem box12112_20_gram829_left_eq : splitChild? row12112Orientation.signs box12112_20_gram827_right 0 0 2 3 (95430199590647) false = box12112_20_gram829_left := by decide +kernel

private def box12112_20_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram827_right 0 0 2 3 (95430199590647) true).map Grid.toRows)
private def box12112_20_gram829_right : Option (Grid 12) := box12112_20_gram829_rightRows.map Grid.ofRows
private theorem box12112_20_gram829_right_eq : splitChild? row12112Orientation.signs box12112_20_gram827_right 0 0 2 3 (95430199590647) true = box12112_20_gram829_right := by decide +kernel

private def box12112_20_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram829_left.bind (run row12112Orientation.signs 27 0x846242818461864184216430423042104063845381324031432181638632439142518690918393629062813261325132603292712130))).map Grid.toRows)
private def box12112_20_gram830_run0 : Option (Grid 12) := box12112_20_gram830_run0Rows.map Grid.ofRows
private theorem box12112_20_gram830_run0_eq : (box12112_20_gram829_left.bind (run row12112Orientation.signs 27 0x846242818461864184216430423042104063845381324031432181638632439142518690918393629062813261325132603292712130)) = box12112_20_gram830_run0 := by decide +kernel

private theorem box12112_20_gram830_run : box12112_20_gram829_left.bind (run row12112Orientation.signs 27 0x846242818461864184216430423042104063845381324031432181638632439142518690918393629062813261325132603292712130) = box12112_20_gram830_run0 :=
  box12112_20_gram830_run0_eq

def box12112_20_gram830 : Tree 12 := .close 27 0x846242818461864184216430423042104063845381324031432181638632439142518690918393629062813261325132603292712130
private theorem box12112_20_gram830_checked : box12112_20_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram829_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram830_run (by decide +kernel)

private def box12112_20_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram829_right.bind (run row12112Orientation.signs 27 0x964164306194918340639362643261324031432142109286603243914251869021303210918393629062863281325132603292712130))).map Grid.toRows)
private def box12112_20_gram831_run0 : Option (Grid 12) := box12112_20_gram831_run0Rows.map Grid.ofRows
private theorem box12112_20_gram831_run0_eq : (box12112_20_gram829_right.bind (run row12112Orientation.signs 27 0x964164306194918340639362643261324031432142109286603243914251869021303210918393629062863281325132603292712130)) = box12112_20_gram831_run0 := by decide +kernel

private theorem box12112_20_gram831_run : box12112_20_gram829_right.bind (run row12112Orientation.signs 27 0x964164306194918340639362643261324031432142109286603243914251869021303210918393629062863281325132603292712130) = box12112_20_gram831_run0 :=
  box12112_20_gram831_run0_eq

def box12112_20_gram831 : Tree 12 := .close 27 0x964164306194918340639362643261324031432142109286603243914251869021303210918393629062863281325132603292712130
private theorem box12112_20_gram831_checked : box12112_20_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram829_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram831_run (by decide +kernel)

def box12112_20_gram829 : Tree 12 := .split 0 0x0 2 3 (95430199590647) box12112_20_gram830 box12112_20_gram831
private theorem box12112_20_gram829_checked : box12112_20_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram827_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram829_run box12112_20_gram829_left_eq box12112_20_gram829_right_eq box12112_20_gram830_checked box12112_20_gram831_checked

def box12112_20_gram827 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-104582511931713) box12112_20_gram828 box12112_20_gram829
private theorem box12112_20_gram827_checked : box12112_20_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram821_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram827_run box12112_20_gram827_left_eq box12112_20_gram827_right_eq box12112_20_gram828_checked box12112_20_gram829_checked

def box12112_20_gram821 : Tree 12 := .split 2 0x72838132 3 6 (29467159600769) box12112_20_gram822 box12112_20_gram827
private theorem box12112_20_gram821_checked : box12112_20_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram820_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram821_run box12112_20_gram821_left_eq box12112_20_gram821_right_eq box12112_20_gram822_checked box12112_20_gram827_checked

private def box12112_20_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram820_right.bind (run row12112Orientation.signs 2 0x86528032))).map Grid.toRows)
private def box12112_20_gram832_run0 : Option (Grid 12) := box12112_20_gram832_run0Rows.map Grid.ofRows
private theorem box12112_20_gram832_run0_eq : (box12112_20_gram820_right.bind (run row12112Orientation.signs 2 0x86528032)) = box12112_20_gram832_run0 := by decide +kernel

private theorem box12112_20_gram832_run : box12112_20_gram820_right.bind (run row12112Orientation.signs 2 0x86528032) = box12112_20_gram832_run0 :=
  box12112_20_gram832_run0_eq

private def box12112_20_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram832_run0 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram832_left : Option (Grid 12) := box12112_20_gram832_leftRows.map Grid.ofRows
private theorem box12112_20_gram832_left_eq : splitChild? row12112Orientation.signs box12112_20_gram832_run0 0 0 3 6 (29467159600769) false = box12112_20_gram832_left := by decide +kernel

private def box12112_20_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram832_run0 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram832_right : Option (Grid 12) := box12112_20_gram832_rightRows.map Grid.ofRows
private theorem box12112_20_gram832_right_eq : splitChild? row12112Orientation.signs box12112_20_gram832_run0 0 0 3 6 (29467159600769) true = box12112_20_gram832_right := by decide +kernel

private def box12112_20_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram832_left.bind (run row12112Orientation.signs 12 0x7263768386909071916370639362b1629062768361326032))).map Grid.toRows)
private def box12112_20_gram833_run0 : Option (Grid 12) := box12112_20_gram833_run0Rows.map Grid.ofRows
private theorem box12112_20_gram833_run0_eq : (box12112_20_gram832_left.bind (run row12112Orientation.signs 12 0x7263768386909071916370639362b1629062768361326032)) = box12112_20_gram833_run0 := by decide +kernel

private theorem box12112_20_gram833_run : box12112_20_gram832_left.bind (run row12112Orientation.signs 12 0x7263768386909071916370639362b1629062768361326032) = box12112_20_gram833_run0 :=
  box12112_20_gram833_run0_eq

private def box12112_20_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram833_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram833_left : Option (Grid 12) := box12112_20_gram833_leftRows.map Grid.ofRows
private theorem box12112_20_gram833_left_eq : splitChild? row12112Orientation.signs box12112_20_gram833_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram833_left := by decide +kernel

private def box12112_20_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram833_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram833_right : Option (Grid 12) := box12112_20_gram833_rightRows.map Grid.ofRows
private theorem box12112_20_gram833_right_eq : splitChild? row12112Orientation.signs box12112_20_gram833_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram833_right := by decide +kernel

private def box12112_20_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram833_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727283b263))).map Grid.toRows)
private def box12112_20_gram834_run0 : Option (Grid 12) := box12112_20_gram834_run0Rows.map Grid.ofRows
private theorem box12112_20_gram834_run0_eq : (box12112_20_gram833_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727283b263)) = box12112_20_gram834_run0 := by decide +kernel

private theorem box12112_20_gram834_run : box12112_20_gram833_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727283b263) = box12112_20_gram834_run0 :=
  box12112_20_gram834_run0_eq

private def box12112_20_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram834_run0 0 0 2 3 (95430199590647) false).map Grid.toRows)
private def box12112_20_gram834_left : Option (Grid 12) := box12112_20_gram834_leftRows.map Grid.ofRows
private theorem box12112_20_gram834_left_eq : splitChild? row12112Orientation.signs box12112_20_gram834_run0 0 0 2 3 (95430199590647) false = box12112_20_gram834_left := by decide +kernel

private def box12112_20_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram834_run0 0 0 2 3 (95430199590647) true).map Grid.toRows)
private def box12112_20_gram834_right : Option (Grid 12) := box12112_20_gram834_rightRows.map Grid.ofRows
private theorem box12112_20_gram834_right_eq : splitChild? row12112Orientation.signs box12112_20_gram834_run0 0 0 2 3 (95430199590647) true = box12112_20_gram834_right := by decide +kernel

private def box12112_20_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram834_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182863265328132))).map Grid.toRows)
private def box12112_20_gram835_run0 : Option (Grid 12) := box12112_20_gram835_run0Rows.map Grid.ofRows
private theorem box12112_20_gram835_run0_eq : (box12112_20_gram834_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182863265328132)) = box12112_20_gram835_run0 := by decide +kernel

private theorem box12112_20_gram835_run : box12112_20_gram834_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182863265328132) = box12112_20_gram835_run0 :=
  box12112_20_gram835_run0_eq

def box12112_20_gram835 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b2636582538291825182863265328132
private theorem box12112_20_gram835_checked : box12112_20_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram834_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram835_run (by decide +kernel)

private def box12112_20_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram834_right.bind (run row12112Orientation.signs 20 0x321021b7b1a5a194728391837183b563b263658253825182b3729362863265328132513292712130))).map Grid.toRows)
private def box12112_20_gram836_run0 : Option (Grid 12) := box12112_20_gram836_run0Rows.map Grid.ofRows
private theorem box12112_20_gram836_run0_eq : (box12112_20_gram834_right.bind (run row12112Orientation.signs 20 0x321021b7b1a5a194728391837183b563b263658253825182b3729362863265328132513292712130)) = box12112_20_gram836_run0 := by decide +kernel

private theorem box12112_20_gram836_run : box12112_20_gram834_right.bind (run row12112Orientation.signs 20 0x321021b7b1a5a194728391837183b563b263658253825182b3729362863265328132513292712130) = box12112_20_gram836_run0 :=
  box12112_20_gram836_run0_eq

def box12112_20_gram836 : Tree 12 := .close 20 0x321021b7b1a5a194728391837183b563b263658253825182b3729362863265328132513292712130
private theorem box12112_20_gram836_checked : box12112_20_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram834_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram836_run (by decide +kernel)

def box12112_20_gram834 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727283b263 2 3 (95430199590647) box12112_20_gram835 box12112_20_gram836
private theorem box12112_20_gram834_checked : box12112_20_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram833_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram834_run box12112_20_gram834_left_eq box12112_20_gram834_right_eq box12112_20_gram835_checked box12112_20_gram836_checked

private def box12112_20_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram833_right.bind (run row12112Orientation.signs 24 0xb142b432b1324281843143214310b387b1a5a194b863b563b263918240219286b3764285768365825382518286328132))).map Grid.toRows)
private def box12112_20_gram837_run0 : Option (Grid 12) := box12112_20_gram837_run0Rows.map Grid.ofRows
private theorem box12112_20_gram837_run0_eq : (box12112_20_gram833_right.bind (run row12112Orientation.signs 24 0xb142b432b1324281843143214310b387b1a5a194b863b563b263918240219286b3764285768365825382518286328132)) = box12112_20_gram837_run0 := by decide +kernel

private theorem box12112_20_gram837_run : box12112_20_gram833_right.bind (run row12112Orientation.signs 24 0xb142b432b1324281843143214310b387b1a5a194b863b563b263918240219286b3764285768365825382518286328132) = box12112_20_gram837_run0 :=
  box12112_20_gram837_run0_eq

def box12112_20_gram837 : Tree 12 := .close 24 0xb142b432b1324281843143214310b387b1a5a194b863b563b263918240219286b3764285768365825382518286328132
private theorem box12112_20_gram837_checked : box12112_20_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram833_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram837_run (by decide +kernel)

def box12112_20_gram833 : Tree 12 := .split 12 0x7263768386909071916370639362b1629062768361326032 2 8 (-81674856769581) box12112_20_gram834 box12112_20_gram837
private theorem box12112_20_gram833_checked : box12112_20_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram832_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram833_run box12112_20_gram833_left_eq box12112_20_gram833_right_eq box12112_20_gram834_checked box12112_20_gram837_checked

private def box12112_20_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram832_right.bind (run row12112Orientation.signs 14 0x7280726376838690706390629071b160768391637063936261326032))).map Grid.toRows)
private def box12112_20_gram838_run0 : Option (Grid 12) := box12112_20_gram838_run0Rows.map Grid.ofRows
private theorem box12112_20_gram838_run0_eq : (box12112_20_gram832_right.bind (run row12112Orientation.signs 14 0x7280726376838690706390629071b160768391637063936261326032)) = box12112_20_gram838_run0 := by decide +kernel

private theorem box12112_20_gram838_run : box12112_20_gram832_right.bind (run row12112Orientation.signs 14 0x7280726376838690706390629071b160768391637063936261326032) = box12112_20_gram838_run0 :=
  box12112_20_gram838_run0_eq

private def box12112_20_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram838_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram838_left : Option (Grid 12) := box12112_20_gram838_leftRows.map Grid.ofRows
private theorem box12112_20_gram838_left_eq : splitChild? row12112Orientation.signs box12112_20_gram838_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram838_left := by decide +kernel

private def box12112_20_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram838_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram838_right : Option (Grid 12) := box12112_20_gram838_rightRows.map Grid.ofRows
private theorem box12112_20_gram838_right_eq : splitChild? row12112Orientation.signs box12112_20_gram838_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram838_right := by decide +kernel

private def box12112_20_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram838_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b2635382))).map Grid.toRows)
private def box12112_20_gram839_run0 : Option (Grid 12) := box12112_20_gram839_run0Rows.map Grid.ofRows
private theorem box12112_20_gram839_run0_eq : (box12112_20_gram838_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b2635382)) = box12112_20_gram839_run0 := by decide +kernel

private theorem box12112_20_gram839_run : box12112_20_gram838_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b2635382) = box12112_20_gram839_run0 :=
  box12112_20_gram839_run0_eq

private def box12112_20_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram839_run0 0 0 2 3 (95430199590647) false).map Grid.toRows)
private def box12112_20_gram839_left : Option (Grid 12) := box12112_20_gram839_leftRows.map Grid.ofRows
private theorem box12112_20_gram839_left_eq : splitChild? row12112Orientation.signs box12112_20_gram839_run0 0 0 2 3 (95430199590647) false = box12112_20_gram839_left := by decide +kernel

private def box12112_20_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram839_run0 0 0 2 3 (95430199590647) true).map Grid.toRows)
private def box12112_20_gram839_right : Option (Grid 12) := box12112_20_gram839_rightRows.map Grid.ofRows
private theorem box12112_20_gram839_right_eq : splitChild? row12112Orientation.signs box12112_20_gram839_run0 0 0 2 3 (95430199590647) true = box12112_20_gram839_right := by decide +kernel

private def box12112_20_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram839_left.bind (run row12112Orientation.signs 19 0x71b6b1a5a19476837183b5636582538291825182b372b1728632653281327132613251322130))).map Grid.toRows)
private def box12112_20_gram840_run0 : Option (Grid 12) := box12112_20_gram840_run0Rows.map Grid.ofRows
private theorem box12112_20_gram840_run0_eq : (box12112_20_gram839_left.bind (run row12112Orientation.signs 19 0x71b6b1a5a19476837183b5636582538291825182b372b1728632653281327132613251322130)) = box12112_20_gram840_run0 := by decide +kernel

private theorem box12112_20_gram840_run : box12112_20_gram839_left.bind (run row12112Orientation.signs 19 0x71b6b1a5a19476837183b5636582538291825182b372b1728632653281327132613251322130) = box12112_20_gram840_run0 :=
  box12112_20_gram840_run0_eq

def box12112_20_gram840 : Tree 12 := .close 19 0x71b6b1a5a19476837183b5636582538291825182b372b1728632653281327132613251322130
private theorem box12112_20_gram840_checked : box12112_20_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram839_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram840_run (by decide +kernel)

private def box12112_20_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram839_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b26353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram841_run0 : Option (Grid 12) := box12112_20_gram841_run0Rows.map Grid.ofRows
private theorem box12112_20_gram841_run0_eq : (box12112_20_gram839_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b26353825182b37293626532b1328132513292712130)) = box12112_20_gram841_run0 := by decide +kernel

private theorem box12112_20_gram841_run : box12112_20_gram839_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b26353825182b37293626532b1328132513292712130) = box12112_20_gram841_run0 :=
  box12112_20_gram841_run0_eq

def box12112_20_gram841 : Tree 12 := .close 18 0x21b7b1a5a194728391837183b563b26353825182b37293626532b1328132513292712130
private theorem box12112_20_gram841_checked : box12112_20_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram839_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram841_run (by decide +kernel)

def box12112_20_gram839 : Tree 12 := .split 9 0xb263b372b263b372b263b3727283b2635382 2 3 (95430199590647) box12112_20_gram840 box12112_20_gram841
private theorem box12112_20_gram839_checked : box12112_20_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram838_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram839_run box12112_20_gram839_left_eq box12112_20_gram839_right_eq box12112_20_gram840_checked box12112_20_gram841_checked

private def box12112_20_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram838_right.bind (run row12112Orientation.signs 13 0x8142428184614251648054969586428584656582518286328132))).map Grid.toRows)
private def box12112_20_gram842_run0 : Option (Grid 12) := box12112_20_gram842_run0Rows.map Grid.ofRows
private theorem box12112_20_gram842_run0_eq : (box12112_20_gram838_right.bind (run row12112Orientation.signs 13 0x8142428184614251648054969586428584656582518286328132)) = box12112_20_gram842_run0 := by decide +kernel

private theorem box12112_20_gram842_run : box12112_20_gram838_right.bind (run row12112Orientation.signs 13 0x8142428184614251648054969586428584656582518286328132) = box12112_20_gram842_run0 :=
  box12112_20_gram842_run0_eq

def box12112_20_gram842 : Tree 12 := .close 13 0x8142428184614251648054969586428584656582518286328132
private theorem box12112_20_gram842_checked : box12112_20_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram838_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram842_run (by decide +kernel)

def box12112_20_gram838 : Tree 12 := .split 14 0x7280726376838690706390629071b160768391637063936261326032 2 8 (-81674856769581) box12112_20_gram839 box12112_20_gram842
private theorem box12112_20_gram838_checked : box12112_20_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram832_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram838_run box12112_20_gram838_left_eq box12112_20_gram838_right_eq box12112_20_gram839_checked box12112_20_gram842_checked

def box12112_20_gram832 : Tree 12 := .split 2 0x86528032 3 6 (29467159600769) box12112_20_gram833 box12112_20_gram838
private theorem box12112_20_gram832_checked : box12112_20_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram820_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram832_run box12112_20_gram832_left_eq box12112_20_gram832_right_eq box12112_20_gram833_checked box12112_20_gram838_checked

def box12112_20_gram820 : Tree 12 := .split 3 0x902192717683 2 8 (-93128684350647) box12112_20_gram821 box12112_20_gram832
private theorem box12112_20_gram820_checked : box12112_20_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram819_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram820_run box12112_20_gram820_left_eq box12112_20_gram820_right_eq box12112_20_gram821_checked box12112_20_gram832_checked

private def box12112_20_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram819_right.bind (run row12112Orientation.signs 5 0x9163936292717683b162))).map Grid.toRows)
private def box12112_20_gram843_run0 : Option (Grid 12) := box12112_20_gram843_run0Rows.map Grid.ofRows
private theorem box12112_20_gram843_run0_eq : (box12112_20_gram819_right.bind (run row12112Orientation.signs 5 0x9163936292717683b162)) = box12112_20_gram843_run0 := by decide +kernel

private theorem box12112_20_gram843_run : box12112_20_gram819_right.bind (run row12112Orientation.signs 5 0x9163936292717683b162) = box12112_20_gram843_run0 :=
  box12112_20_gram843_run0_eq

private def box12112_20_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram843_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram843_left : Option (Grid 12) := box12112_20_gram843_leftRows.map Grid.ofRows
private theorem box12112_20_gram843_left_eq : splitChild? row12112Orientation.signs box12112_20_gram843_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram843_left := by decide +kernel

private def box12112_20_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram843_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram843_right : Option (Grid 12) := box12112_20_gram843_rightRows.map Grid.ofRows
private theorem box12112_20_gram843_right_eq : splitChild? row12112Orientation.signs box12112_20_gram843_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram843_right := by decide +kernel

private def box12112_20_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram843_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_20_gram844_run0 : Option (Grid 12) := box12112_20_gram844_run0Rows.map Grid.ofRows
private theorem box12112_20_gram844_run0_eq : (box12112_20_gram843_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_20_gram844_run0 := by decide +kernel

private theorem box12112_20_gram844_run : box12112_20_gram843_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_20_gram844_run0 :=
  box12112_20_gram844_run0_eq

private def box12112_20_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram844_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram844_left : Option (Grid 12) := box12112_20_gram844_leftRows.map Grid.ofRows
private theorem box12112_20_gram844_left_eq : splitChild? row12112Orientation.signs box12112_20_gram844_run0 0 0 3 6 (53227133008841) false = box12112_20_gram844_left := by decide +kernel

private def box12112_20_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram844_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram844_right : Option (Grid 12) := box12112_20_gram844_rightRows.map Grid.ofRows
private theorem box12112_20_gram844_right_eq : splitChild? row12112Orientation.signs box12112_20_gram844_run0 0 0 3 6 (53227133008841) true = box12112_20_gram844_right := by decide +kernel

private def box12112_20_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram844_left.bind (run row12112Orientation.signs 2 0x93626032))).map Grid.toRows)
private def box12112_20_gram845_run0 : Option (Grid 12) := box12112_20_gram845_run0Rows.map Grid.ofRows
private theorem box12112_20_gram845_run0_eq : (box12112_20_gram844_left.bind (run row12112Orientation.signs 2 0x93626032)) = box12112_20_gram845_run0 := by decide +kernel

private theorem box12112_20_gram845_run : box12112_20_gram844_left.bind (run row12112Orientation.signs 2 0x93626032) = box12112_20_gram845_run0 :=
  box12112_20_gram845_run0_eq

private def box12112_20_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram845_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram845_left : Option (Grid 12) := box12112_20_gram845_leftRows.map Grid.ofRows
private theorem box12112_20_gram845_left_eq : splitChild? row12112Orientation.signs box12112_20_gram845_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram845_left := by decide +kernel

private def box12112_20_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram845_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram845_right : Option (Grid 12) := box12112_20_gram845_rightRows.map Grid.ofRows
private theorem box12112_20_gram845_right_eq : splitChild? row12112Orientation.signs box12112_20_gram845_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram845_right := by decide +kernel

private def box12112_20_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram845_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132))).map Grid.toRows)
private def box12112_20_gram846_run0 : Option (Grid 12) := box12112_20_gram846_run0Rows.map Grid.ofRows
private theorem box12112_20_gram846_run0_eq : (box12112_20_gram845_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132)) = box12112_20_gram846_run0 := by decide +kernel

private theorem box12112_20_gram846_run : box12112_20_gram845_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132) = box12112_20_gram846_run0 :=
  box12112_20_gram846_run0_eq

def box12112_20_gram846 : Tree 12 := .close 8 0x61946430406340314321439191838132
private theorem box12112_20_gram846_checked : box12112_20_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram845_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram846_run (by decide +kernel)

private theorem box12112_20_gram847_run : box12112_20_gram845_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram845_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram845_right

private def box12112_20_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram845_right 0 0 2 3 (95430199590647) false).map Grid.toRows)
private def box12112_20_gram847_left : Option (Grid 12) := box12112_20_gram847_leftRows.map Grid.ofRows
private theorem box12112_20_gram847_left_eq : splitChild? row12112Orientation.signs box12112_20_gram845_right 0 0 2 3 (95430199590647) false = box12112_20_gram847_left := by decide +kernel

private def box12112_20_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram845_right 0 0 2 3 (95430199590647) true).map Grid.toRows)
private def box12112_20_gram847_right : Option (Grid 12) := box12112_20_gram847_rightRows.map Grid.ofRows
private theorem box12112_20_gram847_right_eq : splitChild? row12112Orientation.signs box12112_20_gram845_right 0 0 2 3 (95430199590647) true = box12112_20_gram847_right := by decide +kernel

private def box12112_20_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram847_left.bind (run row12112Orientation.signs 8 0x61946430403143214391916261322130))).map Grid.toRows)
private def box12112_20_gram848_run0 : Option (Grid 12) := box12112_20_gram848_run0Rows.map Grid.ofRows
private theorem box12112_20_gram848_run0_eq : (box12112_20_gram847_left.bind (run row12112Orientation.signs 8 0x61946430403143214391916261322130)) = box12112_20_gram848_run0 := by decide +kernel

private theorem box12112_20_gram848_run : box12112_20_gram847_left.bind (run row12112Orientation.signs 8 0x61946430403143214391916261322130) = box12112_20_gram848_run0 :=
  box12112_20_gram848_run0_eq

def box12112_20_gram848 : Tree 12 := .close 8 0x61946430403143214391916261322130
private theorem box12112_20_gram848_checked : box12112_20_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram847_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram848_run (by decide +kernel)

private def box12112_20_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram847_right.bind (run row12112Orientation.signs 15 0x916464304310406361326032403143212130421032104391213091838132))).map Grid.toRows)
private def box12112_20_gram849_run0 : Option (Grid 12) := box12112_20_gram849_run0Rows.map Grid.ofRows
private theorem box12112_20_gram849_run0_eq : (box12112_20_gram847_right.bind (run row12112Orientation.signs 15 0x916464304310406361326032403143212130421032104391213091838132)) = box12112_20_gram849_run0 := by decide +kernel

private theorem box12112_20_gram849_run : box12112_20_gram847_right.bind (run row12112Orientation.signs 15 0x916464304310406361326032403143212130421032104391213091838132) = box12112_20_gram849_run0 :=
  box12112_20_gram849_run0_eq

def box12112_20_gram849 : Tree 12 := .close 15 0x916464304310406361326032403143212130421032104391213091838132
private theorem box12112_20_gram849_checked : box12112_20_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram847_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram849_run (by decide +kernel)

def box12112_20_gram847 : Tree 12 := .split 0 0x0 2 3 (95430199590647) box12112_20_gram848 box12112_20_gram849
private theorem box12112_20_gram847_checked : box12112_20_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram845_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram847_run box12112_20_gram847_left_eq box12112_20_gram847_right_eq box12112_20_gram848_checked box12112_20_gram849_checked

def box12112_20_gram845 : Tree 12 := .split 2 0x93626032 2 8 (-104582511931713) box12112_20_gram846 box12112_20_gram847
private theorem box12112_20_gram845_checked : box12112_20_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram844_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram845_run box12112_20_gram845_left_eq box12112_20_gram845_right_eq box12112_20_gram846_checked box12112_20_gram847_checked

private def box12112_20_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram844_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032))).map Grid.toRows)
private def box12112_20_gram850_run0 : Option (Grid 12) := box12112_20_gram850_run0Rows.map Grid.ofRows
private theorem box12112_20_gram850_run0_eq : (box12112_20_gram844_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032)) = box12112_20_gram850_run0 := by decide +kernel

private theorem box12112_20_gram850_run : box12112_20_gram844_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032) = box12112_20_gram850_run0 :=
  box12112_20_gram850_run0_eq

private def box12112_20_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram850_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram850_left : Option (Grid 12) := box12112_20_gram850_leftRows.map Grid.ofRows
private theorem box12112_20_gram850_left_eq : splitChild? row12112Orientation.signs box12112_20_gram850_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram850_left := by decide +kernel

private def box12112_20_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram850_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram850_right : Option (Grid 12) := box12112_20_gram850_rightRows.map Grid.ofRows
private theorem box12112_20_gram850_right_eq : splitChild? row12112Orientation.signs box12112_20_gram850_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram850_right := by decide +kernel

private def box12112_20_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram850_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_20_gram851_run0 : Option (Grid 12) := box12112_20_gram851_run0Rows.map Grid.ofRows
private theorem box12112_20_gram851_run0_eq : (box12112_20_gram850_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_20_gram851_run0 := by decide +kernel

private theorem box12112_20_gram851_run : box12112_20_gram850_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_20_gram851_run0 :=
  box12112_20_gram851_run0_eq

def box12112_20_gram851 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_20_gram851_checked : box12112_20_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram850_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram851_run (by decide +kernel)

private theorem box12112_20_gram852_run : box12112_20_gram850_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram850_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram850_right

private def box12112_20_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram850_right 0 0 2 3 (95430199590647) false).map Grid.toRows)
private def box12112_20_gram852_left : Option (Grid 12) := box12112_20_gram852_leftRows.map Grid.ofRows
private theorem box12112_20_gram852_left_eq : splitChild? row12112Orientation.signs box12112_20_gram850_right 0 0 2 3 (95430199590647) false = box12112_20_gram852_left := by decide +kernel

private def box12112_20_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram850_right 0 0 2 3 (95430199590647) true).map Grid.toRows)
private def box12112_20_gram852_right : Option (Grid 12) := box12112_20_gram852_rightRows.map Grid.ofRows
private theorem box12112_20_gram852_right_eq : splitChild? row12112Orientation.signs box12112_20_gram850_right 0 0 2 3 (95430199590647) true = box12112_20_gram852_right := by decide +kernel

private def box12112_20_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram852_left.bind (run row12112Orientation.signs 7 0x6194643040314321425151322130))).map Grid.toRows)
private def box12112_20_gram853_run0 : Option (Grid 12) := box12112_20_gram853_run0Rows.map Grid.ofRows
private theorem box12112_20_gram853_run0_eq : (box12112_20_gram852_left.bind (run row12112Orientation.signs 7 0x6194643040314321425151322130)) = box12112_20_gram853_run0 := by decide +kernel

private theorem box12112_20_gram853_run : box12112_20_gram852_left.bind (run row12112Orientation.signs 7 0x6194643040314321425151322130) = box12112_20_gram853_run0 :=
  box12112_20_gram853_run0_eq

def box12112_20_gram853 : Tree 12 := .close 7 0x6194643040314321425151322130
private theorem box12112_20_gram853_checked : box12112_20_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram852_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram853_run (by decide +kernel)

private def box12112_20_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram852_right.bind (run row12112Orientation.signs 8 0x61946430403143212130321042532130))).map Grid.toRows)
private def box12112_20_gram854_run0 : Option (Grid 12) := box12112_20_gram854_run0Rows.map Grid.ofRows
private theorem box12112_20_gram854_run0_eq : (box12112_20_gram852_right.bind (run row12112Orientation.signs 8 0x61946430403143212130321042532130)) = box12112_20_gram854_run0 := by decide +kernel

private theorem box12112_20_gram854_run : box12112_20_gram852_right.bind (run row12112Orientation.signs 8 0x61946430403143212130321042532130) = box12112_20_gram854_run0 :=
  box12112_20_gram854_run0_eq

def box12112_20_gram854 : Tree 12 := .close 8 0x61946430403143212130321042532130
private theorem box12112_20_gram854_checked : box12112_20_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram852_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram854_run (by decide +kernel)

def box12112_20_gram852 : Tree 12 := .split 0 0x0 2 3 (95430199590647) box12112_20_gram853 box12112_20_gram854
private theorem box12112_20_gram852_checked : box12112_20_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram850_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram852_run box12112_20_gram852_left_eq box12112_20_gram852_right_eq box12112_20_gram853_checked box12112_20_gram854_checked

def box12112_20_gram850 : Tree 12 := .split 8 0x42104031439193629271916261326032 2 8 (-104582511931713) box12112_20_gram851 box12112_20_gram852
private theorem box12112_20_gram850_checked : box12112_20_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram844_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram850_run box12112_20_gram850_left_eq box12112_20_gram850_right_eq box12112_20_gram851_checked box12112_20_gram852_checked

def box12112_20_gram844 : Tree 12 := .split 2 0x92717283 3 6 (53227133008841) box12112_20_gram845 box12112_20_gram850
private theorem box12112_20_gram844_checked : box12112_20_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram843_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram844_run box12112_20_gram844_left_eq box12112_20_gram844_right_eq box12112_20_gram845_checked box12112_20_gram850_checked

private def box12112_20_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram843_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_20_gram855_run0 : Option (Grid 12) := box12112_20_gram855_run0Rows.map Grid.ofRows
private theorem box12112_20_gram855_run0_eq : (box12112_20_gram843_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_20_gram855_run0 := by decide +kernel

private theorem box12112_20_gram855_run : box12112_20_gram843_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_20_gram855_run0 :=
  box12112_20_gram855_run0_eq

private def box12112_20_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram855_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram855_left : Option (Grid 12) := box12112_20_gram855_leftRows.map Grid.ofRows
private theorem box12112_20_gram855_left_eq : splitChild? row12112Orientation.signs box12112_20_gram855_run0 0 0 3 6 (53227133008841) false = box12112_20_gram855_left := by decide +kernel

private def box12112_20_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram855_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram855_right : Option (Grid 12) := box12112_20_gram855_rightRows.map Grid.ofRows
private theorem box12112_20_gram855_right_eq : splitChild? row12112Orientation.signs box12112_20_gram855_run0 0 0 3 6 (53227133008841) true = box12112_20_gram855_right := by decide +kernel

private def box12112_20_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram855_left.bind (run row12112Orientation.signs 7 0x8673763272837280706376836032))).map Grid.toRows)
private def box12112_20_gram856_run0 : Option (Grid 12) := box12112_20_gram856_run0Rows.map Grid.ofRows
private theorem box12112_20_gram856_run0_eq : (box12112_20_gram855_left.bind (run row12112Orientation.signs 7 0x8673763272837280706376836032)) = box12112_20_gram856_run0 := by decide +kernel

private theorem box12112_20_gram856_run : box12112_20_gram855_left.bind (run row12112Orientation.signs 7 0x8673763272837280706376836032) = box12112_20_gram856_run0 :=
  box12112_20_gram856_run0_eq

private def box12112_20_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram856_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram856_left : Option (Grid 12) := box12112_20_gram856_leftRows.map Grid.ofRows
private theorem box12112_20_gram856_left_eq : splitChild? row12112Orientation.signs box12112_20_gram856_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram856_left := by decide +kernel

private def box12112_20_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram856_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram856_right : Option (Grid 12) := box12112_20_gram856_rightRows.map Grid.ofRows
private theorem box12112_20_gram856_right_eq : splitChild? row12112Orientation.signs box12112_20_gram856_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram856_right := by decide +kernel

private def box12112_20_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram856_left.bind (run row12112Orientation.signs 4 0xb263b3727283b263))).map Grid.toRows)
private def box12112_20_gram857_run0 : Option (Grid 12) := box12112_20_gram857_run0Rows.map Grid.ofRows
private theorem box12112_20_gram857_run0_eq : (box12112_20_gram856_left.bind (run row12112Orientation.signs 4 0xb263b3727283b263)) = box12112_20_gram857_run0 := by decide +kernel

private theorem box12112_20_gram857_run : box12112_20_gram856_left.bind (run row12112Orientation.signs 4 0xb263b3727283b263) = box12112_20_gram857_run0 :=
  box12112_20_gram857_run0_eq

private def box12112_20_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram857_run0 0 0 2 3 (95430199590647) false).map Grid.toRows)
private def box12112_20_gram857_left : Option (Grid 12) := box12112_20_gram857_leftRows.map Grid.ofRows
private theorem box12112_20_gram857_left_eq : splitChild? row12112Orientation.signs box12112_20_gram857_run0 0 0 2 3 (95430199590647) false = box12112_20_gram857_left := by decide +kernel

private def box12112_20_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram857_run0 0 0 2 3 (95430199590647) true).map Grid.toRows)
private def box12112_20_gram857_right : Option (Grid 12) := box12112_20_gram857_rightRows.map Grid.ofRows
private theorem box12112_20_gram857_right_eq : splitChild? row12112Orientation.signs box12112_20_gram857_run0 0 0 2 3 (95430199590647) true = box12112_20_gram857_right := by decide +kernel

private def box12112_20_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram857_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563658253825182b372b1729162863265328132713261322130))).map Grid.toRows)
private def box12112_20_gram858_run0 : Option (Grid 12) := box12112_20_gram858_run0Rows.map Grid.ofRows
private theorem box12112_20_gram858_run0_eq : (box12112_20_gram857_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563658253825182b372b1729162863265328132713261322130)) = box12112_20_gram858_run0 := by decide +kernel

private theorem box12112_20_gram858_run : box12112_20_gram857_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563658253825182b372b1729162863265328132713261322130) = box12112_20_gram858_run0 :=
  box12112_20_gram858_run0_eq

def box12112_20_gram858 : Tree 12 := .close 15 0xb1a5a194b563658253825182b372b1729162863265328132713261322130
private theorem box12112_20_gram858_checked : box12112_20_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram857_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram858_run (by decide +kernel)

private def box12112_20_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram857_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b263658253825182b372916286328132613251322130))).map Grid.toRows)
private def box12112_20_gram859_run0 : Option (Grid 12) := box12112_20_gram859_run0Rows.map Grid.ofRows
private theorem box12112_20_gram859_run0_eq : (box12112_20_gram857_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b263658253825182b372916286328132613251322130)) = box12112_20_gram859_run0 := by decide +kernel

private theorem box12112_20_gram859_run : box12112_20_gram857_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b263658253825182b372916286328132613251322130) = box12112_20_gram859_run0 :=
  box12112_20_gram859_run0_eq

def box12112_20_gram859 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b263658253825182b372916286328132613251322130
private theorem box12112_20_gram859_checked : box12112_20_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram857_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram859_run (by decide +kernel)

def box12112_20_gram857 : Tree 12 := .split 4 0xb263b3727283b263 2 3 (95430199590647) box12112_20_gram858 box12112_20_gram859
private theorem box12112_20_gram857_checked : box12112_20_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram856_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram857_run box12112_20_gram857_left_eq box12112_20_gram857_right_eq box12112_20_gram858_checked box12112_20_gram859_checked

private def box12112_20_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram856_right.bind (run row12112Orientation.signs 14 0x42818461425154964285846561838163958265826182518286328132))).map Grid.toRows)
private def box12112_20_gram860_run0 : Option (Grid 12) := box12112_20_gram860_run0Rows.map Grid.ofRows
private theorem box12112_20_gram860_run0_eq : (box12112_20_gram856_right.bind (run row12112Orientation.signs 14 0x42818461425154964285846561838163958265826182518286328132)) = box12112_20_gram860_run0 := by decide +kernel

private theorem box12112_20_gram860_run : box12112_20_gram856_right.bind (run row12112Orientation.signs 14 0x42818461425154964285846561838163958265826182518286328132) = box12112_20_gram860_run0 :=
  box12112_20_gram860_run0_eq

def box12112_20_gram860 : Tree 12 := .close 14 0x42818461425154964285846561838163958265826182518286328132
private theorem box12112_20_gram860_checked : box12112_20_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram856_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram860_run (by decide +kernel)

def box12112_20_gram856 : Tree 12 := .split 7 0x8673763272837280706376836032 2 8 (-81674856769581) box12112_20_gram857 box12112_20_gram860
private theorem box12112_20_gram856_checked : box12112_20_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram855_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram856_run box12112_20_gram856_left_eq box12112_20_gram856_right_eq box12112_20_gram857_checked box12112_20_gram860_checked

private def box12112_20_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram855_right.bind (run row12112Orientation.signs 32 0x619464b3b463b43264818431432164804210b37243914031b2638063936291628632813243919271b376867381739362763271329271728372637280768381637063916261326032))).map Grid.toRows)
private def box12112_20_gram861_run0 : Option (Grid 12) := box12112_20_gram861_run0Rows.map Grid.ofRows
private theorem box12112_20_gram861_run0_eq : (box12112_20_gram855_right.bind (run row12112Orientation.signs 32 0x619464b3b463b43264818431432164804210b37243914031b2638063936291628632813243919271b376867381739362763271329271728372637280768381637063916261326032)) = box12112_20_gram861_run0 := by decide +kernel

private def box12112_20_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram861_run0.bind (run row12112Orientation.signs 4 0x619464b3b463b432))).map Grid.toRows)
private def box12112_20_gram861_run32 : Option (Grid 12) := box12112_20_gram861_run32Rows.map Grid.ofRows
private theorem box12112_20_gram861_run32_eq : (box12112_20_gram861_run0.bind (run row12112Orientation.signs 4 0x619464b3b463b432)) = box12112_20_gram861_run32 := by decide +kernel

private theorem box12112_20_gram861_run : box12112_20_gram855_right.bind (run row12112Orientation.signs 36 0x619464b3b463b43264818431432164804210b37243914031b2638063936291628632813243919271b376867381739362763271329271728372637280768381637063916261326032) = box12112_20_gram861_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x619464b3b463b43264818431432164804210b37243914031b2638063936291628632813243919271b376867381739362763271329271728372637280768381637063916261326032 box12112_20_gram861_run0_eq (box12112_20_gram861_run32_eq)

def box12112_20_gram861 : Tree 12 := .close 36 0x619464b3b463b43264818431432164804210b37243914031b2638063936291628632813243919271b376867381739362763271329271728372637280768381637063916261326032
private theorem box12112_20_gram861_checked : box12112_20_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram855_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram861_run (by decide +kernel)

def box12112_20_gram855 : Tree 12 := .split 1 0x4285 3 6 (53227133008841) box12112_20_gram856 box12112_20_gram861
private theorem box12112_20_gram855_checked : box12112_20_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram843_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram855_run box12112_20_gram855_left_eq box12112_20_gram855_right_eq box12112_20_gram856_checked box12112_20_gram861_checked

def box12112_20_gram843 : Tree 12 := .split 5 0x9163936292717683b162 2 8 (-93128684350647) box12112_20_gram844 box12112_20_gram855
private theorem box12112_20_gram843_checked : box12112_20_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram819_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram843_run box12112_20_gram843_left_eq box12112_20_gram843_right_eq box12112_20_gram844_checked box12112_20_gram855_checked

def box12112_20_gram819 : Tree 12 := .split 1 0x7283 3 6 (41347146304805) box12112_20_gram820 box12112_20_gram843
private theorem box12112_20_gram819_checked : box12112_20_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram818_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram819_run box12112_20_gram819_left_eq box12112_20_gram819_right_eq box12112_20_gram820_checked box12112_20_gram843_checked

private def box12112_20_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram818_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132))).map Grid.toRows)
private def box12112_20_gram862_run0 : Option (Grid 12) := box12112_20_gram862_run0Rows.map Grid.ofRows
private theorem box12112_20_gram862_run0_eq : (box12112_20_gram818_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132)) = box12112_20_gram862_run0 := by decide +kernel

private theorem box12112_20_gram862_run : box12112_20_gram818_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132) = box12112_20_gram862_run0 :=
  box12112_20_gram862_run0_eq

def box12112_20_gram862 : Tree 12 := .close 9 0x432043854285842142858163618286528132
private theorem box12112_20_gram862_checked : box12112_20_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram818_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram862_run (by decide +kernel)

def box12112_20_gram818 : Tree 12 := .split 3 0x516265326132 2 8 (-70221029188515) box12112_20_gram819 box12112_20_gram862
private theorem box12112_20_gram818_checked : box12112_20_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram817_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram818_run box12112_20_gram818_left_eq box12112_20_gram818_right_eq box12112_20_gram819_checked box12112_20_gram862_checked

private def box12112_20_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram817_right.bind (run row12112Orientation.signs 3 0x867376326132))).map Grid.toRows)
private def box12112_20_gram863_run0 : Option (Grid 12) := box12112_20_gram863_run0Rows.map Grid.ofRows
private theorem box12112_20_gram863_run0_eq : (box12112_20_gram817_right.bind (run row12112Orientation.signs 3 0x867376326132)) = box12112_20_gram863_run0 := by decide +kernel

private theorem box12112_20_gram863_run : box12112_20_gram817_right.bind (run row12112Orientation.signs 3 0x867376326132) = box12112_20_gram863_run0 :=
  box12112_20_gram863_run0_eq

private def box12112_20_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram863_run0 0 0 2 8 (-70221029188515) false).map Grid.toRows)
private def box12112_20_gram863_left : Option (Grid 12) := box12112_20_gram863_leftRows.map Grid.ofRows
private theorem box12112_20_gram863_left_eq : splitChild? row12112Orientation.signs box12112_20_gram863_run0 0 0 2 8 (-70221029188515) false = box12112_20_gram863_left := by decide +kernel

private def box12112_20_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram863_run0 0 0 2 8 (-70221029188515) true).map Grid.toRows)
private def box12112_20_gram863_right : Option (Grid 12) := box12112_20_gram863_rightRows.map Grid.ofRows
private theorem box12112_20_gram863_right_eq : splitChild? row12112Orientation.signs box12112_20_gram863_run0 0 0 2 8 (-70221029188515) true = box12112_20_gram863_right := by decide +kernel

private def box12112_20_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram863_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_20_gram864_run0 : Option (Grid 12) := box12112_20_gram864_run0Rows.map Grid.ofRows
private theorem box12112_20_gram864_run0_eq : (box12112_20_gram863_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_20_gram864_run0 := by decide +kernel

private theorem box12112_20_gram864_run : box12112_20_gram863_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_20_gram864_run0 :=
  box12112_20_gram864_run0_eq

private def box12112_20_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram864_run0 0 0 3 6 (88867093120948) false).map Grid.toRows)
private def box12112_20_gram864_left : Option (Grid 12) := box12112_20_gram864_leftRows.map Grid.ofRows
private theorem box12112_20_gram864_left_eq : splitChild? row12112Orientation.signs box12112_20_gram864_run0 0 0 3 6 (88867093120948) false = box12112_20_gram864_left := by decide +kernel

private def box12112_20_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram864_run0 0 0 3 6 (88867093120948) true).map Grid.toRows)
private def box12112_20_gram864_right : Option (Grid 12) := box12112_20_gram864_rightRows.map Grid.ofRows
private theorem box12112_20_gram864_right_eq : splitChild? row12112Orientation.signs box12112_20_gram864_run0 0 0 3 6 (88867093120948) true = box12112_20_gram864_right := by decide +kernel

private def box12112_20_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram864_left.bind (run row12112Orientation.signs 22 0x421043914031916243919271a1947263706393629162b1329271b1207683b2639163b0639362653261326032))).map Grid.toRows)
private def box12112_20_gram865_run0 : Option (Grid 12) := box12112_20_gram865_run0Rows.map Grid.ofRows
private theorem box12112_20_gram865_run0_eq : (box12112_20_gram864_left.bind (run row12112Orientation.signs 22 0x421043914031916243919271a1947263706393629162b1329271b1207683b2639163b0639362653261326032)) = box12112_20_gram865_run0 := by decide +kernel

private theorem box12112_20_gram865_run : box12112_20_gram864_left.bind (run row12112Orientation.signs 22 0x421043914031916243919271a1947263706393629162b1329271b1207683b2639163b0639362653261326032) = box12112_20_gram865_run0 :=
  box12112_20_gram865_run0_eq

private def box12112_20_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram865_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram865_left : Option (Grid 12) := box12112_20_gram865_leftRows.map Grid.ofRows
private theorem box12112_20_gram865_left_eq : splitChild? row12112Orientation.signs box12112_20_gram865_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram865_left := by decide +kernel

private def box12112_20_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram865_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram865_right : Option (Grid 12) := box12112_20_gram865_rightRows.map Grid.ofRows
private theorem box12112_20_gram865_right_eq : splitChild? row12112Orientation.signs box12112_20_gram865_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram865_right := by decide +kernel

private def box12112_20_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram865_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261432164304230b1a4a19461949164b172a142b4326432b2614031432142304296619440634031432164304230b172403143214391936292717283))).map Grid.toRows)
private def box12112_20_gram866_run0 : Option (Grid 12) := box12112_20_gram866_run0Rows.map Grid.ofRows
private theorem box12112_20_gram866_run0_eq : (box12112_20_gram865_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261432164304230b1a4a19461949164b172a142b4326432b2614031432142304296619440634031432164304230b172403143214391936292717283)) = box12112_20_gram866_run0 := by decide +kernel

private def box12112_20_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram866_run0.bind (run row12112Orientation.signs 2 0xb172b142))).map Grid.toRows)
private def box12112_20_gram866_run32 : Option (Grid 12) := box12112_20_gram866_run32Rows.map Grid.ofRows
private theorem box12112_20_gram866_run32_eq : (box12112_20_gram866_run0.bind (run row12112Orientation.signs 2 0xb172b142)) = box12112_20_gram866_run32 := by decide +kernel

private theorem box12112_20_gram866_run : box12112_20_gram865_left.bind (run row12112Orientation.signs 34 0xb172b142b432b2614261432164304230b1a4a19461949164b172a142b4326432b2614031432142304296619440634031432164304230b172403143214391936292717283) = box12112_20_gram866_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb172b142b432b2614261432164304230b1a4a19461949164b172a142b4326432b2614031432142304296619440634031432164304230b172403143214391936292717283 box12112_20_gram866_run0_eq (box12112_20_gram866_run32_eq)

def box12112_20_gram866 : Tree 12 := .close 34 0xb172b142b432b2614261432164304230b1a4a19461949164b172a142b4326432b2614031432142304296619440634031432164304230b172403143214391936292717283
private theorem box12112_20_gram866_checked : box12112_20_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram865_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram866_run (by decide +kernel)

private def box12112_20_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram865_right.bind (run row12112Orientation.signs 24 0xb241b42142969286b1a48673b263b4535482b372b17276324321643042307283b563b263b37240314321728042858032))).map Grid.toRows)
private def box12112_20_gram867_run0 : Option (Grid 12) := box12112_20_gram867_run0Rows.map Grid.ofRows
private theorem box12112_20_gram867_run0_eq : (box12112_20_gram865_right.bind (run row12112Orientation.signs 24 0xb241b42142969286b1a48673b263b4535482b372b17276324321643042307283b563b263b37240314321728042858032)) = box12112_20_gram867_run0 := by decide +kernel

private theorem box12112_20_gram867_run : box12112_20_gram865_right.bind (run row12112Orientation.signs 24 0xb241b42142969286b1a48673b263b4535482b372b17276324321643042307283b563b263b37240314321728042858032) = box12112_20_gram867_run0 :=
  box12112_20_gram867_run0_eq

def box12112_20_gram867 : Tree 12 := .close 24 0xb241b42142969286b1a48673b263b4535482b372b17276324321643042307283b563b263b37240314321728042858032
private theorem box12112_20_gram867_checked : box12112_20_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram865_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram867_run (by decide +kernel)

def box12112_20_gram865 : Tree 12 := .split 22 0x421043914031916243919271a1947263706393629162b1329271b1207683b2639163b0639362653261326032 2 8 (-93128684350647) box12112_20_gram866 box12112_20_gram867
private theorem box12112_20_gram865_checked : box12112_20_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram864_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram865_run box12112_20_gram865_left_eq box12112_20_gram865_right_eq box12112_20_gram866_checked box12112_20_gram867_checked

private def box12112_20_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram864_right.bind (run row12112Orientation.signs 32 0x71b2b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032))).map Grid.toRows)
private def box12112_20_gram868_run0 : Option (Grid 12) := box12112_20_gram868_run0Rows.map Grid.ofRows
private theorem box12112_20_gram868_run0_eq : (box12112_20_gram864_right.bind (run row12112Orientation.signs 32 0x71b2b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032)) = box12112_20_gram868_run0 := by decide +kernel

private def box12112_20_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram868_run0.bind (run row12112Orientation.signs 24 0x71b2b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142))).map Grid.toRows)
private def box12112_20_gram868_run32 : Option (Grid 12) := box12112_20_gram868_run32Rows.map Grid.ofRows
private theorem box12112_20_gram868_run32_eq : (box12112_20_gram868_run0.bind (run row12112Orientation.signs 24 0x71b2b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142)) = box12112_20_gram868_run32 := by decide +kernel

private theorem box12112_20_gram868_run : box12112_20_gram864_right.bind (run row12112Orientation.signs 56 0x71b2b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032) = box12112_20_gram868_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x71b2b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032 box12112_20_gram868_run0_eq (box12112_20_gram868_run32_eq)

def box12112_20_gram868 : Tree 12 := .close 56 0x71b2b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032
private theorem box12112_20_gram868_checked : box12112_20_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram864_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram868_run (by decide +kernel)

def box12112_20_gram864 : Tree 12 := .split 2 0x92717283 3 6 (88867093120948) box12112_20_gram865 box12112_20_gram868
private theorem box12112_20_gram864_checked : box12112_20_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram863_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram864_run box12112_20_gram864_left_eq box12112_20_gram864_right_eq box12112_20_gram865_checked box12112_20_gram868_checked

private def box12112_20_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram863_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_20_gram869_run0 : Option (Grid 12) := box12112_20_gram869_run0Rows.map Grid.ofRows
private theorem box12112_20_gram869_run0_eq : (box12112_20_gram863_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_20_gram869_run0 := by decide +kernel

private theorem box12112_20_gram869_run : box12112_20_gram863_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_20_gram869_run0 :=
  box12112_20_gram869_run0_eq

def box12112_20_gram869 : Tree 12 := .close 3 0x816286328132
private theorem box12112_20_gram869_checked : box12112_20_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram863_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram869_run (by decide +kernel)

def box12112_20_gram863 : Tree 12 := .split 3 0x867376326132 2 8 (-70221029188515) box12112_20_gram864 box12112_20_gram869
private theorem box12112_20_gram863_checked : box12112_20_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram817_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram863_run box12112_20_gram863_left_eq box12112_20_gram863_right_eq box12112_20_gram864_checked box12112_20_gram869_checked

def box12112_20_gram817 : Tree 12 := .split 20 0x42103210213032107283213032102130321021303210213032106130213032104253603272302130 3 6 (65107119712877) box12112_20_gram818 box12112_20_gram863
theorem box12112_20_gram817_checked : box12112_20_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram737_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram817_run box12112_20_gram817_left_eq box12112_20_gram817_right_eq box12112_20_gram818_checked box12112_20_gram863_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
