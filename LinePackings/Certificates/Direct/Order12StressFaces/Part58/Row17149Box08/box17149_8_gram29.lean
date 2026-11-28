module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.Bounds

/-! # Gram checks for row 17149 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_8_gram29_run : box17149_8_gram3_right.bind (run row17149Orientation.signs 0 0x0) = box17149_8_gram3_right :=
  run_from_zero row17149Orientation.signs 0 box17149_8_gram3_right

private def box17149_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram3_right 0 0 5 6 (147038578884996) false).map Grid.toRows)
private def box17149_8_gram29_left : Option (Grid 12) := box17149_8_gram29_leftRows.map Grid.ofRows
private theorem box17149_8_gram29_left_eq : splitChild? row17149Orientation.signs box17149_8_gram3_right 0 0 5 6 (147038578884996) false = box17149_8_gram29_left := by decide +kernel

private def box17149_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram3_right 0 0 5 6 (147038578884996) true).map Grid.toRows)
private def box17149_8_gram29_right : Option (Grid 12) := box17149_8_gram29_rightRows.map Grid.ofRows
private theorem box17149_8_gram29_right_eq : splitChild? row17149Orientation.signs box17149_8_gram3_right 0 0 5 6 (147038578884996) true = box17149_8_gram29_right := by decide +kernel

private theorem box17149_8_gram30_run : box17149_8_gram29_left.bind (run row17149Orientation.signs 0 0x0) = box17149_8_gram29_left :=
  run_from_zero row17149Orientation.signs 0 box17149_8_gram29_left

private def box17149_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram29_left 0 0 4 5 (91561698861648) false).map Grid.toRows)
private def box17149_8_gram30_left : Option (Grid 12) := box17149_8_gram30_leftRows.map Grid.ofRows
private theorem box17149_8_gram30_left_eq : splitChild? row17149Orientation.signs box17149_8_gram29_left 0 0 4 5 (91561698861648) false = box17149_8_gram30_left := by decide +kernel

private def box17149_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram29_left 0 0 4 5 (91561698861648) true).map Grid.toRows)
private def box17149_8_gram30_right : Option (Grid 12) := box17149_8_gram30_rightRows.map Grid.ofRows
private theorem box17149_8_gram30_right_eq : splitChild? row17149Orientation.signs box17149_8_gram29_left 0 0 4 5 (91561698861648) true = box17149_8_gram30_right := by decide +kernel

private theorem box17149_8_gram31_run : box17149_8_gram30_left.bind (run row17149Orientation.signs 0 0x0) = box17149_8_gram30_left :=
  run_from_zero row17149Orientation.signs 0 box17149_8_gram30_left

private def box17149_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram30_left 0 0 5 6 (133819742357090) false).map Grid.toRows)
private def box17149_8_gram31_left : Option (Grid 12) := box17149_8_gram31_leftRows.map Grid.ofRows
private theorem box17149_8_gram31_left_eq : splitChild? row17149Orientation.signs box17149_8_gram30_left 0 0 5 6 (133819742357090) false = box17149_8_gram31_left := by decide +kernel

private def box17149_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram30_left 0 0 5 6 (133819742357090) true).map Grid.toRows)
private def box17149_8_gram31_right : Option (Grid 12) := box17149_8_gram31_rightRows.map Grid.ofRows
private theorem box17149_8_gram31_right_eq : splitChild? row17149Orientation.signs box17149_8_gram30_left 0 0 5 6 (133819742357090) true = box17149_8_gram31_right := by decide +kernel

private def box17149_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram31_left.bind (run row17149Orientation.signs 32 0x74a64296507676a4a294407240319460431074a6429676a4407240319460431074a676a44031431074a6429676a4407274a676a471a4402174a6706576a432909460214074a6429650969465926576a47652))).map Grid.toRows)
private def box17149_8_gram32_run0 : Option (Grid 12) := box17149_8_gram32_run0Rows.map Grid.ofRows
private theorem box17149_8_gram32_run0_eq : (box17149_8_gram31_left.bind (run row17149Orientation.signs 32 0x74a64296507676a4a294407240319460431074a6429676a4407240319460431074a676a44031431074a6429676a4407274a676a471a4402174a6706576a432909460214074a6429650969465926576a47652)) = box17149_8_gram32_run0 := by decide +kernel

private def box17149_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram32_run0.bind (run row17149Orientation.signs 9 0x74a64296507676a4a2944072403194604310))).map Grid.toRows)
private def box17149_8_gram32_run32 : Option (Grid 12) := box17149_8_gram32_run32Rows.map Grid.ofRows
private theorem box17149_8_gram32_run32_eq : (box17149_8_gram32_run0.bind (run row17149Orientation.signs 9 0x74a64296507676a4a2944072403194604310)) = box17149_8_gram32_run32 := by decide +kernel

private theorem box17149_8_gram32_run : box17149_8_gram31_left.bind (run row17149Orientation.signs 41 0x74a64296507676a4a294407240319460431074a6429676a4407240319460431074a676a44031431074a6429676a4407274a676a471a4402174a6706576a432909460214074a6429650969465926576a47652) = box17149_8_gram32_run32 :=
  run_from_eq row17149Orientation.signs 32 9 0x74a64296507676a4a294407240319460431074a6429676a4407240319460431074a676a44031431074a6429676a4407274a676a471a4402174a6706576a432909460214074a6429650969465926576a47652 box17149_8_gram32_run0_eq (box17149_8_gram32_run32_eq)

private def box17149_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram32_run32 0 0 4 5 (80006588117722) false).map Grid.toRows)
private def box17149_8_gram32_left : Option (Grid 12) := box17149_8_gram32_leftRows.map Grid.ofRows
private theorem box17149_8_gram32_left_eq : splitChild? row17149Orientation.signs box17149_8_gram32_run32 0 0 4 5 (80006588117722) false = box17149_8_gram32_left := by decide +kernel

private def box17149_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram32_run32 0 0 4 5 (80006588117722) true).map Grid.toRows)
private def box17149_8_gram32_right : Option (Grid 12) := box17149_8_gram32_rightRows.map Grid.ofRows
private theorem box17149_8_gram32_right_eq : splitChild? row17149Orientation.signs box17149_8_gram32_run32 0 0 4 5 (80006588117722) true = box17149_8_gram32_right := by decide +kernel

private def box17149_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram32_left.bind (run row17149Orientation.signs 32 0x817585b471b451b4b78485745174b754b15484b2b18275628432827132402140743071307310431074a571a5a5b476a43274b2544072ba62a562734251427042403121404310429674a59465a294a564b25470544072a5627562403194604310))).map Grid.toRows)
private def box17149_8_gram33_run0 : Option (Grid 12) := box17149_8_gram33_run0Rows.map Grid.ofRows
private theorem box17149_8_gram33_run0_eq : (box17149_8_gram32_left.bind (run row17149Orientation.signs 32 0x817585b471b451b4b78485745174b754b15484b2b18275628432827132402140743071307310431074a571a5a5b476a43274b2544072ba62a562734251427042403121404310429674a59465a294a564b25470544072a5627562403194604310)) = box17149_8_gram33_run0 := by decide +kernel

private def box17149_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram33_run0.bind (run row17149Orientation.signs 16 0x817585b471b451b4b78485745174b754b15484b2b18275628432827132402140))).map Grid.toRows)
private def box17149_8_gram33_run32 : Option (Grid 12) := box17149_8_gram33_run32Rows.map Grid.ofRows
private theorem box17149_8_gram33_run32_eq : (box17149_8_gram33_run0.bind (run row17149Orientation.signs 16 0x817585b471b451b4b78485745174b754b15484b2b18275628432827132402140)) = box17149_8_gram33_run32 := by decide +kernel

private theorem box17149_8_gram33_run : box17149_8_gram32_left.bind (run row17149Orientation.signs 48 0x817585b471b451b4b78485745174b754b15484b2b18275628432827132402140743071307310431074a571a5a5b476a43274b2544072ba62a562734251427042403121404310429674a59465a294a564b25470544072a5627562403194604310) = box17149_8_gram33_run32 :=
  run_from_eq row17149Orientation.signs 32 16 0x817585b471b451b4b78485745174b754b15484b2b18275628432827132402140743071307310431074a571a5a5b476a43274b2544072ba62a562734251427042403121404310429674a59465a294a564b25470544072a5627562403194604310 box17149_8_gram33_run0_eq (box17149_8_gram33_run32_eq)

def box17149_8_gram33 : Tree 12 := .close 48 0x817585b471b451b4b78485745174b754b15484b2b18275628432827132402140743071307310431074a571a5a5b476a43274b2544072ba62a562734251427042403121404310429674a59465a294a564b25470544072a5627562403194604310
private theorem box17149_8_gram33_checked : box17149_8_gram33.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box17149_8_gram33_run (by decide +kernel)

private def box17149_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram32_right.bind (run row17149Orientation.signs 17 0xa097a0947094907497439742403173b874a59465a564b754b354a562734253424310))).map Grid.toRows)
private def box17149_8_gram34_run0 : Option (Grid 12) := box17149_8_gram34_run0Rows.map Grid.ofRows
private theorem box17149_8_gram34_run0_eq : (box17149_8_gram32_right.bind (run row17149Orientation.signs 17 0xa097a0947094907497439742403173b874a59465a564b754b354a562734253424310)) = box17149_8_gram34_run0 := by decide +kernel

private theorem box17149_8_gram34_run : box17149_8_gram32_right.bind (run row17149Orientation.signs 17 0xa097a0947094907497439742403173b874a59465a564b754b354a562734253424310) = box17149_8_gram34_run0 :=
  box17149_8_gram34_run0_eq

def box17149_8_gram34 : Tree 12 := .close 17 0xa097a0947094907497439742403173b874a59465a564b754b354a562734253424310
private theorem box17149_8_gram34_checked : box17149_8_gram34.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram34_run (by decide +kernel)

def box17149_8_gram32 : Tree 12 := .split 41 0x74a64296507676a4a294407240319460431074a6429676a4407240319460431074a676a44031431074a6429676a4407274a676a471a4402174a6706576a432909460214074a6429650969465926576a47652 4 5 (80006588117722) box17149_8_gram33 box17149_8_gram34
private theorem box17149_8_gram32_checked : box17149_8_gram32.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram32_run box17149_8_gram32_left_eq box17149_8_gram32_right_eq box17149_8_gram33_checked box17149_8_gram34_checked

private def box17149_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram31_right.bind (run row17149Orientation.signs 32 0xa310a097a387a8b47394a0949074a964ba549743ba629742734240319460431040a674a5a094b25484b2a072a5627062605232104296507676a5a29594659265a564))).map Grid.toRows)
private def box17149_8_gram35_run0 : Option (Grid 12) := box17149_8_gram35_run0Rows.map Grid.ofRows
private theorem box17149_8_gram35_run0_eq : (box17149_8_gram31_right.bind (run row17149Orientation.signs 32 0xa310a097a387a8b47394a0949074a964ba549743ba629742734240319460431040a674a5a094b25484b2a072a5627062605232104296507676a5a29594659265a564)) = box17149_8_gram35_run0 := by decide +kernel

private def box17149_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram35_run0.bind (run row17149Orientation.signs 1 0xa310))).map Grid.toRows)
private def box17149_8_gram35_run32 : Option (Grid 12) := box17149_8_gram35_run32Rows.map Grid.ofRows
private theorem box17149_8_gram35_run32_eq : (box17149_8_gram35_run0.bind (run row17149Orientation.signs 1 0xa310)) = box17149_8_gram35_run32 := by decide +kernel

private theorem box17149_8_gram35_run : box17149_8_gram31_right.bind (run row17149Orientation.signs 33 0xa310a097a387a8b47394a0949074a964ba549743ba629742734240319460431040a674a5a094b25484b2a072a5627062605232104296507676a5a29594659265a564) = box17149_8_gram35_run32 :=
  run_from_eq row17149Orientation.signs 32 1 0xa310a097a387a8b47394a0949074a964ba549743ba629742734240319460431040a674a5a094b25484b2a072a5627062605232104296507676a5a29594659265a564 box17149_8_gram35_run0_eq (box17149_8_gram35_run32_eq)

def box17149_8_gram35 : Tree 12 := .close 33 0xa310a097a387a8b47394a0949074a964ba549743ba629742734240319460431040a674a5a094b25484b2a072a5627062605232104296507676a5a29594659265a564
private theorem box17149_8_gram35_checked : box17149_8_gram35.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram35_run (by decide +kernel)

def box17149_8_gram31 : Tree 12 := .split 0 0x0 5 6 (133819742357090) box17149_8_gram32 box17149_8_gram35
private theorem box17149_8_gram31_checked : box17149_8_gram31.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram31_run box17149_8_gram31_left_eq box17149_8_gram31_right_eq box17149_8_gram32_checked box17149_8_gram35_checked

private def box17149_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram30_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_8_gram36_run0 : Option (Grid 12) := box17149_8_gram36_run0Rows.map Grid.ofRows
private theorem box17149_8_gram36_run0_eq : (box17149_8_gram30_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_8_gram36_run0 := by decide +kernel

private theorem box17149_8_gram36_run : box17149_8_gram30_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_8_gram36_run0 :=
  box17149_8_gram36_run0_eq

def box17149_8_gram36 : Tree 12 := .close 1 0x6054
private theorem box17149_8_gram36_checked : box17149_8_gram36.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram36_run (by decide +kernel)

def box17149_8_gram30 : Tree 12 := .split 0 0x0 4 5 (91561698861648) box17149_8_gram31 box17149_8_gram36
private theorem box17149_8_gram30_checked : box17149_8_gram30.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram30_run box17149_8_gram30_left_eq box17149_8_gram30_right_eq box17149_8_gram31_checked box17149_8_gram36_checked

private def box17149_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram29_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_8_gram37_run0 : Option (Grid 12) := box17149_8_gram37_run0Rows.map Grid.ofRows
private theorem box17149_8_gram37_run0_eq : (box17149_8_gram29_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_8_gram37_run0 := by decide +kernel

private theorem box17149_8_gram37_run : box17149_8_gram29_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_8_gram37_run0 :=
  box17149_8_gram37_run0_eq

def box17149_8_gram37 : Tree 12 := .close 1 0x6054
private theorem box17149_8_gram37_checked : box17149_8_gram37.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram37_run (by decide +kernel)

def box17149_8_gram29 : Tree 12 := .split 0 0x0 5 6 (147038578884996) box17149_8_gram30 box17149_8_gram37
theorem box17149_8_gram29_checked : box17149_8_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_8_gram29_run box17149_8_gram29_left_eq box17149_8_gram29_right_eq box17149_8_gram30_checked box17149_8_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
