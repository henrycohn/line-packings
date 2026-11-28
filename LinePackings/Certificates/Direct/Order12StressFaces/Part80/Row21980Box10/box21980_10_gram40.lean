module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.Bounds

/-! # Gram checks for row 21980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21980_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram0_right.bind (run row21980Orientation.signs 10 0x2153321021532130321021533210213063103210))).map Grid.toRows)
private def box21980_10_gram40_run0 : Option (Grid 12) := box21980_10_gram40_run0Rows.map Grid.ofRows
private theorem box21980_10_gram40_run0_eq : (box21980_10_gram0_right.bind (run row21980Orientation.signs 10 0x2153321021532130321021533210213063103210)) = box21980_10_gram40_run0 := by decide +kernel

private theorem box21980_10_gram40_run : box21980_10_gram0_right.bind (run row21980Orientation.signs 10 0x2153321021532130321021533210213063103210) = box21980_10_gram40_run0 :=
  box21980_10_gram40_run0_eq

private def box21980_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram40_run0 0 0 1 2 (86627610976879) false).map Grid.toRows)
private def box21980_10_gram40_left : Option (Grid 12) := box21980_10_gram40_leftRows.map Grid.ofRows
private theorem box21980_10_gram40_left_eq : splitChild? row21980Orientation.signs box21980_10_gram40_run0 0 0 1 2 (86627610976879) false = box21980_10_gram40_left := by decide +kernel

private def box21980_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram40_run0 0 0 1 2 (86627610976879) true).map Grid.toRows)
private def box21980_10_gram40_right : Option (Grid 12) := box21980_10_gram40_rightRows.map Grid.ofRows
private theorem box21980_10_gram40_right_eq : splitChild? row21980Orientation.signs box21980_10_gram40_run0 0 0 1 2 (86627610976879) true = box21980_10_gram40_right := by decide +kernel

private def box21980_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram40_left.bind (run row21980Orientation.signs 27 0x816286328132826132618621632161208675825321536532613263416031632153214321321086532153613232516341532143213210))).map Grid.toRows)
private def box21980_10_gram41_run0 : Option (Grid 12) := box21980_10_gram41_run0Rows.map Grid.ofRows
private theorem box21980_10_gram41_run0_eq : (box21980_10_gram40_left.bind (run row21980Orientation.signs 27 0x816286328132826132618621632161208675825321536532613263416031632153214321321086532153613232516341532143213210)) = box21980_10_gram41_run0 := by decide +kernel

private theorem box21980_10_gram41_run : box21980_10_gram40_left.bind (run row21980Orientation.signs 27 0x816286328132826132618621632161208675825321536532613263416031632153214321321086532153613232516341532143213210) = box21980_10_gram41_run0 :=
  box21980_10_gram41_run0_eq

def box21980_10_gram41 : Tree 12 := .close 27 0x816286328132826132618621632161208675825321536532613263416031632153214321321086532153613232516341532143213210
private theorem box21980_10_gram41_checked : box21980_10_gram41.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram41_run (by decide +kernel)

private def box21980_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram40_right.bind (run row21980Orientation.signs 16 0x3210738582536172713253214321213071203210738570322130321021303210))).map Grid.toRows)
private def box21980_10_gram42_run0 : Option (Grid 12) := box21980_10_gram42_run0Rows.map Grid.ofRows
private theorem box21980_10_gram42_run0_eq : (box21980_10_gram40_right.bind (run row21980Orientation.signs 16 0x3210738582536172713253214321213071203210738570322130321021303210)) = box21980_10_gram42_run0 := by decide +kernel

private theorem box21980_10_gram42_run : box21980_10_gram40_right.bind (run row21980Orientation.signs 16 0x3210738582536172713253214321213071203210738570322130321021303210) = box21980_10_gram42_run0 :=
  box21980_10_gram42_run0_eq

private def box21980_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram42_run0 0 0 1 6 (-67946628318404) false).map Grid.toRows)
private def box21980_10_gram42_left : Option (Grid 12) := box21980_10_gram42_leftRows.map Grid.ofRows
private theorem box21980_10_gram42_left_eq : splitChild? row21980Orientation.signs box21980_10_gram42_run0 0 0 1 6 (-67946628318404) false = box21980_10_gram42_left := by decide +kernel

private def box21980_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram42_run0 0 0 1 6 (-67946628318404) true).map Grid.toRows)
private def box21980_10_gram42_right : Option (Grid 12) := box21980_10_gram42_rightRows.map Grid.ofRows
private theorem box21980_10_gram42_right_eq : splitChild? row21980Orientation.signs box21980_10_gram42_run0 0 0 1 6 (-67946628318404) true = box21980_10_gram42_right := by decide +kernel

private theorem box21980_10_gram43_run : box21980_10_gram42_left.bind (run row21980Orientation.signs 0 0x0) = box21980_10_gram42_left :=
  run_from_zero row21980Orientation.signs 0 box21980_10_gram42_left

private def box21980_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram42_left 0 0 1 6 (-81650523171252) false).map Grid.toRows)
private def box21980_10_gram43_left : Option (Grid 12) := box21980_10_gram43_leftRows.map Grid.ofRows
private theorem box21980_10_gram43_left_eq : splitChild? row21980Orientation.signs box21980_10_gram42_left 0 0 1 6 (-81650523171252) false = box21980_10_gram43_left := by decide +kernel

private def box21980_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram42_left 0 0 1 6 (-81650523171252) true).map Grid.toRows)
private def box21980_10_gram43_right : Option (Grid 12) := box21980_10_gram43_rightRows.map Grid.ofRows
private theorem box21980_10_gram43_right_eq : splitChild? row21980Orientation.signs box21980_10_gram42_left 0 0 1 6 (-81650523171252) true = box21980_10_gram43_right := by decide +kernel

private def box21980_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram43_left.bind (run row21980Orientation.signs 1 0x6310))).map Grid.toRows)
private def box21980_10_gram44_run0 : Option (Grid 12) := box21980_10_gram44_run0Rows.map Grid.ofRows
private theorem box21980_10_gram44_run0_eq : (box21980_10_gram43_left.bind (run row21980Orientation.signs 1 0x6310)) = box21980_10_gram44_run0 := by decide +kernel

private theorem box21980_10_gram44_run : box21980_10_gram43_left.bind (run row21980Orientation.signs 1 0x6310) = box21980_10_gram44_run0 :=
  box21980_10_gram44_run0_eq

private def box21980_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram44_run0 0 0 1 2 (96637891142234) false).map Grid.toRows)
private def box21980_10_gram44_left : Option (Grid 12) := box21980_10_gram44_leftRows.map Grid.ofRows
private theorem box21980_10_gram44_left_eq : splitChild? row21980Orientation.signs box21980_10_gram44_run0 0 0 1 2 (96637891142234) false = box21980_10_gram44_left := by decide +kernel

private def box21980_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram44_run0 0 0 1 2 (96637891142234) true).map Grid.toRows)
private def box21980_10_gram44_right : Option (Grid 12) := box21980_10_gram44_rightRows.map Grid.ofRows
private theorem box21980_10_gram44_right_eq : splitChild? row21980Orientation.signs box21980_10_gram44_run0 0 0 1 2 (96637891142234) true = box21980_10_gram44_right := by decide +kernel

private def box21980_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram44_left.bind (run row21980Orientation.signs 5 0x10323261634143213210))).map Grid.toRows)
private def box21980_10_gram45_run0 : Option (Grid 12) := box21980_10_gram45_run0Rows.map Grid.ofRows
private theorem box21980_10_gram45_run0_eq : (box21980_10_gram44_left.bind (run row21980Orientation.signs 5 0x10323261634143213210)) = box21980_10_gram45_run0 := by decide +kernel

private theorem box21980_10_gram45_run : box21980_10_gram44_left.bind (run row21980Orientation.signs 5 0x10323261634143213210) = box21980_10_gram45_run0 :=
  box21980_10_gram45_run0_eq

def box21980_10_gram45 : Tree 12 := .close 5 0x10323261634143213210
private theorem box21980_10_gram45_checked : box21980_10_gram45.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram45_run (by decide +kernel)

private def box21980_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram44_right.bind (run row21980Orientation.signs 14 0x63727132213071203210738575325321213032107385532121303210))).map Grid.toRows)
private def box21980_10_gram46_run0 : Option (Grid 12) := box21980_10_gram46_run0Rows.map Grid.ofRows
private theorem box21980_10_gram46_run0_eq : (box21980_10_gram44_right.bind (run row21980Orientation.signs 14 0x63727132213071203210738575325321213032107385532121303210)) = box21980_10_gram46_run0 := by decide +kernel

private theorem box21980_10_gram46_run : box21980_10_gram44_right.bind (run row21980Orientation.signs 14 0x63727132213071203210738575325321213032107385532121303210) = box21980_10_gram46_run0 :=
  box21980_10_gram46_run0_eq

private def box21980_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram46_run0 0 0 1 6 (-88502470597676) false).map Grid.toRows)
private def box21980_10_gram46_left : Option (Grid 12) := box21980_10_gram46_leftRows.map Grid.ofRows
private theorem box21980_10_gram46_left_eq : splitChild? row21980Orientation.signs box21980_10_gram46_run0 0 0 1 6 (-88502470597676) false = box21980_10_gram46_left := by decide +kernel

private def box21980_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram46_run0 0 0 1 6 (-88502470597676) true).map Grid.toRows)
private def box21980_10_gram46_right : Option (Grid 12) := box21980_10_gram46_rightRows.map Grid.ofRows
private theorem box21980_10_gram46_right_eq : splitChild? row21980Orientation.signs box21980_10_gram46_run0 0 0 1 6 (-88502470597676) true = box21980_10_gram46_right := by decide +kernel

private def box21980_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram46_left.bind (run row21980Orientation.signs 2 0x63106031))).map Grid.toRows)
private def box21980_10_gram47_run0 : Option (Grid 12) := box21980_10_gram47_run0Rows.map Grid.ofRows
private theorem box21980_10_gram47_run0_eq : (box21980_10_gram46_left.bind (run row21980Orientation.signs 2 0x63106031)) = box21980_10_gram47_run0 := by decide +kernel

private theorem box21980_10_gram47_run : box21980_10_gram46_left.bind (run row21980Orientation.signs 2 0x63106031) = box21980_10_gram47_run0 :=
  box21980_10_gram47_run0_eq

private def box21980_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram47_run0 0 0 1 2 (100301785731597) false).map Grid.toRows)
private def box21980_10_gram47_left : Option (Grid 12) := box21980_10_gram47_leftRows.map Grid.ofRows
private theorem box21980_10_gram47_left_eq : splitChild? row21980Orientation.signs box21980_10_gram47_run0 0 0 1 2 (100301785731597) false = box21980_10_gram47_left := by decide +kernel

private def box21980_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram47_run0 0 0 1 2 (100301785731597) true).map Grid.toRows)
private def box21980_10_gram47_right : Option (Grid 12) := box21980_10_gram47_rightRows.map Grid.ofRows
private theorem box21980_10_gram47_right_eq : splitChild? row21980Orientation.signs box21980_10_gram47_run0 0 0 1 2 (100301785731597) true = box21980_10_gram47_right := by decide +kernel

private def box21980_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram47_left.bind (run row21980Orientation.signs 3 0x326163213210))).map Grid.toRows)
private def box21980_10_gram48_run0 : Option (Grid 12) := box21980_10_gram48_run0Rows.map Grid.ofRows
private theorem box21980_10_gram48_run0_eq : (box21980_10_gram47_left.bind (run row21980Orientation.signs 3 0x326163213210)) = box21980_10_gram48_run0 := by decide +kernel

private theorem box21980_10_gram48_run : box21980_10_gram47_left.bind (run row21980Orientation.signs 3 0x326163213210) = box21980_10_gram48_run0 :=
  box21980_10_gram48_run0_eq

def box21980_10_gram48 : Tree 12 := .close 3 0x326163213210
private theorem box21980_10_gram48_checked : box21980_10_gram48.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram48_run (by decide +kernel)

private def box21980_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram47_right.bind (run row21980Orientation.signs 5 0x71207162713221303210))).map Grid.toRows)
private def box21980_10_gram49_run0 : Option (Grid 12) := box21980_10_gram49_run0Rows.map Grid.ofRows
private theorem box21980_10_gram49_run0_eq : (box21980_10_gram47_right.bind (run row21980Orientation.signs 5 0x71207162713221303210)) = box21980_10_gram49_run0 := by decide +kernel

private theorem box21980_10_gram49_run : box21980_10_gram47_right.bind (run row21980Orientation.signs 5 0x71207162713221303210) = box21980_10_gram49_run0 :=
  box21980_10_gram49_run0_eq

def box21980_10_gram49 : Tree 12 := .close 5 0x71207162713221303210
private theorem box21980_10_gram49_checked : box21980_10_gram49.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram49_run (by decide +kernel)

def box21980_10_gram47 : Tree 12 := .split 2 0x63106031 1 2 (100301785731597) box21980_10_gram48 box21980_10_gram49
private theorem box21980_10_gram47_checked : box21980_10_gram47.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram47_run box21980_10_gram47_left_eq box21980_10_gram47_right_eq box21980_10_gram48_checked box21980_10_gram49_checked

private def box21980_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram46_right.bind (run row21980Orientation.signs 1 0x7621))).map Grid.toRows)
private def box21980_10_gram50_run0 : Option (Grid 12) := box21980_10_gram50_run0Rows.map Grid.ofRows
private theorem box21980_10_gram50_run0_eq : (box21980_10_gram46_right.bind (run row21980Orientation.signs 1 0x7621)) = box21980_10_gram50_run0 := by decide +kernel

private theorem box21980_10_gram50_run : box21980_10_gram46_right.bind (run row21980Orientation.signs 1 0x7621) = box21980_10_gram50_run0 :=
  box21980_10_gram50_run0_eq

def box21980_10_gram50 : Tree 12 := .close 1 0x7621
private theorem box21980_10_gram50_checked : box21980_10_gram50.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram50_run (by decide +kernel)

def box21980_10_gram46 : Tree 12 := .split 14 0x63727132213071203210738575325321213032107385532121303210 1 6 (-88502470597676) box21980_10_gram47 box21980_10_gram50
private theorem box21980_10_gram46_checked : box21980_10_gram46.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram46_run box21980_10_gram46_left_eq box21980_10_gram46_right_eq box21980_10_gram47_checked box21980_10_gram50_checked

def box21980_10_gram44 : Tree 12 := .split 1 0x6310 1 2 (96637891142234) box21980_10_gram45 box21980_10_gram46
private theorem box21980_10_gram44_checked : box21980_10_gram44.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram44_run box21980_10_gram44_left_eq box21980_10_gram44_right_eq box21980_10_gram45_checked box21980_10_gram46_checked

private def box21980_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram43_right.bind (run row21980Orientation.signs 8 0x71646173736271627432736163216310))).map Grid.toRows)
private def box21980_10_gram51_run0 : Option (Grid 12) := box21980_10_gram51_run0Rows.map Grid.ofRows
private theorem box21980_10_gram51_run0_eq : (box21980_10_gram43_right.bind (run row21980Orientation.signs 8 0x71646173736271627432736163216310)) = box21980_10_gram51_run0 := by decide +kernel

private theorem box21980_10_gram51_run : box21980_10_gram43_right.bind (run row21980Orientation.signs 8 0x71646173736271627432736163216310) = box21980_10_gram51_run0 :=
  box21980_10_gram51_run0_eq

def box21980_10_gram51 : Tree 12 := .close 8 0x71646173736271627432736163216310
private theorem box21980_10_gram51_checked : box21980_10_gram51.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram51_run (by decide +kernel)

def box21980_10_gram43 : Tree 12 := .split 0 0x0 1 6 (-81650523171252) box21980_10_gram44 box21980_10_gram51
private theorem box21980_10_gram43_checked : box21980_10_gram43.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram43_run box21980_10_gram43_left_eq box21980_10_gram43_right_eq box21980_10_gram44_checked box21980_10_gram51_checked

private def box21980_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram42_right.bind (run row21980Orientation.signs 3 0x863186216321))).map Grid.toRows)
private def box21980_10_gram52_run0 : Option (Grid 12) := box21980_10_gram52_run0Rows.map Grid.ofRows
private theorem box21980_10_gram52_run0_eq : (box21980_10_gram42_right.bind (run row21980Orientation.signs 3 0x863186216321)) = box21980_10_gram52_run0 := by decide +kernel

private theorem box21980_10_gram52_run : box21980_10_gram42_right.bind (run row21980Orientation.signs 3 0x863186216321) = box21980_10_gram52_run0 :=
  box21980_10_gram52_run0_eq

def box21980_10_gram52 : Tree 12 := .close 3 0x863186216321
private theorem box21980_10_gram52_checked : box21980_10_gram52.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram52_run (by decide +kernel)

def box21980_10_gram42 : Tree 12 := .split 16 0x3210738582536172713253214321213071203210738570322130321021303210 1 6 (-67946628318404) box21980_10_gram43 box21980_10_gram52
private theorem box21980_10_gram42_checked : box21980_10_gram42.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram42_run box21980_10_gram42_left_eq box21980_10_gram42_right_eq box21980_10_gram43_checked box21980_10_gram52_checked

def box21980_10_gram40 : Tree 12 := .split 10 0x2153321021532130321021533210213063103210 1 2 (86627610976879) box21980_10_gram41 box21980_10_gram42
theorem box21980_10_gram40_checked : box21980_10_gram40.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram40_run box21980_10_gram40_left_eq box21980_10_gram40_right_eq box21980_10_gram41_checked box21980_10_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
