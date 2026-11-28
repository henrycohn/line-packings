module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17149_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box17149_5_start : Option (Grid 12) := box17149_5_startRows.map Grid.ofRows
private theorem box17149_5_start_eq : (some (angleStart row17149Pattern row17149Cuts (205635062673177, 206004498580110))) = box17149_5_start := by decide +kernel

private def box17149_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_start.bind (run row17149Orientation.signs 10 0x74a64021214076a4402174a676a474a6a0967642))).map Grid.toRows)
private def box17149_5_gram0_run0 : Option (Grid 12) := box17149_5_gram0_run0Rows.map Grid.ofRows
private theorem box17149_5_gram0_run0_eq : (box17149_5_start.bind (run row17149Orientation.signs 10 0x74a64021214076a4402174a676a474a6a0967642)) = box17149_5_gram0_run0 := by decide +kernel

private theorem box17149_5_gram0_run : box17149_5_start.bind (run row17149Orientation.signs 10 0x74a64021214076a4402174a676a474a6a0967642) = box17149_5_gram0_run0 :=
  box17149_5_gram0_run0_eq

private def box17149_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram0_run0 0 0 4 5 (112494026408898) false).map Grid.toRows)
private def box17149_5_gram0_left : Option (Grid 12) := box17149_5_gram0_leftRows.map Grid.ofRows
private theorem box17149_5_gram0_left_eq : splitChild? row17149Orientation.signs box17149_5_gram0_run0 0 0 4 5 (112494026408898) false = box17149_5_gram0_left := by decide +kernel

private def box17149_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram0_run0 0 0 4 5 (112494026408898) true).map Grid.toRows)
private def box17149_5_gram0_right : Option (Grid 12) := box17149_5_gram0_rightRows.map Grid.ofRows
private theorem box17149_5_gram0_right_eq : splitChild? row17149Orientation.signs box17149_5_gram0_run0 0 0 4 5 (112494026408898) true = box17149_5_gram0_right := by decide +kernel

private def box17149_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram0_left.bind (run row17149Orientation.signs 8 0x74a676a474a676a474a676a474a676a4))).map Grid.toRows)
private def box17149_5_gram1_run0 : Option (Grid 12) := box17149_5_gram1_run0Rows.map Grid.ofRows
private theorem box17149_5_gram1_run0_eq : (box17149_5_gram0_left.bind (run row17149Orientation.signs 8 0x74a676a474a676a474a676a474a676a4)) = box17149_5_gram1_run0 := by decide +kernel

private theorem box17149_5_gram1_run : box17149_5_gram0_left.bind (run row17149Orientation.signs 8 0x74a676a474a676a474a676a474a676a4) = box17149_5_gram1_run0 :=
  box17149_5_gram1_run0_eq

private def box17149_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram1_run0 0 0 5 6 (116895269938491) false).map Grid.toRows)
private def box17149_5_gram1_left : Option (Grid 12) := box17149_5_gram1_leftRows.map Grid.ofRows
private theorem box17149_5_gram1_left_eq : splitChild? row17149Orientation.signs box17149_5_gram1_run0 0 0 5 6 (116895269938491) false = box17149_5_gram1_left := by decide +kernel

private def box17149_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram1_run0 0 0 5 6 (116895269938491) true).map Grid.toRows)
private def box17149_5_gram1_right : Option (Grid 12) := box17149_5_gram1_rightRows.map Grid.ofRows
private theorem box17149_5_gram1_right_eq : splitChild? row17149Orientation.signs box17149_5_gram1_run0 0 0 5 6 (116895269938491) true = box17149_5_gram1_right := by decide +kernel

private def box17149_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram1_left.bind (run row17149Orientation.signs 26 0x43707340431074a676a440727342704240313290431074a6926576a440724031431074a6706576a4407274a65096706550627652))).map Grid.toRows)
private def box17149_5_gram2_run0 : Option (Grid 12) := box17149_5_gram2_run0Rows.map Grid.ofRows
private theorem box17149_5_gram2_run0_eq : (box17149_5_gram1_left.bind (run row17149Orientation.signs 26 0x43707340431074a676a440727342704240313290431074a6926576a440724031431074a6706576a4407274a65096706550627652)) = box17149_5_gram2_run0 := by decide +kernel

private theorem box17149_5_gram2_run : box17149_5_gram1_left.bind (run row17149Orientation.signs 26 0x43707340431074a676a440727342704240313290431074a6926576a440724031431074a6706576a4407274a65096706550627652) = box17149_5_gram2_run0 :=
  box17149_5_gram2_run0_eq

def box17149_5_gram2 : Tree 12 := .close 26 0x43707340431074a676a440727342704240313290431074a6926576a440724031431074a6706576a4407274a65096706550627652
private theorem box17149_5_gram2_checked : box17149_5_gram2.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box17149_5_gram2_run (by decide +kernel)

private def box17149_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram1_right.bind (run row17149Orientation.signs 5 0x76a474a676a474a676a4))).map Grid.toRows)
private def box17149_5_gram3_run0 : Option (Grid 12) := box17149_5_gram3_run0Rows.map Grid.ofRows
private theorem box17149_5_gram3_run0_eq : (box17149_5_gram1_right.bind (run row17149Orientation.signs 5 0x76a474a676a474a676a4)) = box17149_5_gram3_run0 := by decide +kernel

private theorem box17149_5_gram3_run : box17149_5_gram1_right.bind (run row17149Orientation.signs 5 0x76a474a676a474a676a4) = box17149_5_gram3_run0 :=
  box17149_5_gram3_run0_eq

private def box17149_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram3_run0 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box17149_5_gram3_left : Option (Grid 12) := box17149_5_gram3_leftRows.map Grid.ofRows
private theorem box17149_5_gram3_left_eq : splitChild? row17149Orientation.signs box17149_5_gram3_run0 0 0 4 5 (65738790323292) false = box17149_5_gram3_left := by decide +kernel

private def box17149_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram3_run0 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box17149_5_gram3_right : Option (Grid 12) := box17149_5_gram3_rightRows.map Grid.ofRows
private theorem box17149_5_gram3_right_eq : splitChild? row17149Orientation.signs box17149_5_gram3_run0 0 0 4 5 (65738790323292) true = box17149_5_gram3_right := by decide +kernel

private theorem box17149_5_gram4_run : box17149_5_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_5_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_5_gram3_left

private def box17149_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram3_left 0 0 5 6 (161449884259300) false).map Grid.toRows)
private def box17149_5_gram4_left : Option (Grid 12) := box17149_5_gram4_leftRows.map Grid.ofRows
private theorem box17149_5_gram4_left_eq : splitChild? row17149Orientation.signs box17149_5_gram3_left 0 0 5 6 (161449884259300) false = box17149_5_gram4_left := by decide +kernel

private def box17149_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram3_left 0 0 5 6 (161449884259300) true).map Grid.toRows)
private def box17149_5_gram4_right : Option (Grid 12) := box17149_5_gram4_rightRows.map Grid.ofRows
private theorem box17149_5_gram4_right_eq : splitChild? row17149Orientation.signs box17149_5_gram3_left 0 0 5 6 (161449884259300) true = box17149_5_gram4_right := by decide +kernel

private theorem box17149_5_gram5_run : box17149_5_gram4_left.bind (run row17149Orientation.signs 0 0x0) = box17149_5_gram4_left :=
  run_from_zero row17149Orientation.signs 0 box17149_5_gram4_left

private def box17149_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram4_left 0 0 4 5 (42361172280489) false).map Grid.toRows)
private def box17149_5_gram5_left : Option (Grid 12) := box17149_5_gram5_leftRows.map Grid.ofRows
private theorem box17149_5_gram5_left_eq : splitChild? row17149Orientation.signs box17149_5_gram4_left 0 0 4 5 (42361172280489) false = box17149_5_gram5_left := by decide +kernel

private def box17149_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram4_left 0 0 4 5 (42361172280489) true).map Grid.toRows)
private def box17149_5_gram5_right : Option (Grid 12) := box17149_5_gram5_rightRows.map Grid.ofRows
private theorem box17149_5_gram5_right_eq : splitChild? row17149Orientation.signs box17149_5_gram4_left 0 0 4 5 (42361172280489) true = box17149_5_gram5_right := by decide +kernel

private theorem box17149_5_gram6_run : box17149_5_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_5_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_5_gram5_left

private def box17149_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram5_left 0 0 5 6 (139172577098895) false).map Grid.toRows)
private def box17149_5_gram6_left : Option (Grid 12) := box17149_5_gram6_leftRows.map Grid.ofRows
private theorem box17149_5_gram6_left_eq : splitChild? row17149Orientation.signs box17149_5_gram5_left 0 0 5 6 (139172577098895) false = box17149_5_gram6_left := by decide +kernel

private def box17149_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram5_left 0 0 5 6 (139172577098895) true).map Grid.toRows)
private def box17149_5_gram6_right : Option (Grid 12) := box17149_5_gram6_rightRows.map Grid.ofRows
private theorem box17149_5_gram6_right_eq : splitChild? row17149Orientation.signs box17149_5_gram5_left 0 0 5 6 (139172577098895) true = box17149_5_gram6_right := by decide +kernel

private def box17149_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram6_left.bind (run row17149Orientation.signs 31 0x4075746576a45074506460724072754270424031431074a6706576a476544072504274a6429676a59465706576a4a564a562945274a6a296509692657652))).map Grid.toRows)
private def box17149_5_gram7_run0 : Option (Grid 12) := box17149_5_gram7_run0Rows.map Grid.ofRows
private theorem box17149_5_gram7_run0_eq : (box17149_5_gram6_left.bind (run row17149Orientation.signs 31 0x4075746576a45074506460724072754270424031431074a6706576a476544072504274a6429676a59465706576a4a564a562945274a6a296509692657652)) = box17149_5_gram7_run0 := by decide +kernel

private theorem box17149_5_gram7_run : box17149_5_gram6_left.bind (run row17149Orientation.signs 31 0x4075746576a45074506460724072754270424031431074a6706576a476544072504274a6429676a59465706576a4a564a562945274a6a296509692657652) = box17149_5_gram7_run0 :=
  box17149_5_gram7_run0_eq

def box17149_5_gram7 : Tree 12 := .close 31 0x4075746576a45074506460724072754270424031431074a6706576a476544072504274a6429676a59465706576a4a564a562945274a6a296509692657652
private theorem box17149_5_gram7_checked : box17149_5_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box17149_5_gram7_run (by decide +kernel)

private def box17149_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram6_right.bind (run row17149Orientation.signs 32 0x542050a7428740a674a5a064a072a5626052754270428432a281a571827140315140214071304310321051a9509671544072a562605273425142704250424031214071305120431032105096a27674a576a4705491434072a5626052504240314310509674a5a25470544072a56260527542509674a5a2547054a56260527542509674a5a254a56294526052a29650969265a564))).map Grid.toRows)
private def box17149_5_gram8_run0 : Option (Grid 12) := box17149_5_gram8_run0Rows.map Grid.ofRows
private theorem box17149_5_gram8_run0_eq : (box17149_5_gram6_right.bind (run row17149Orientation.signs 32 0x542050a7428740a674a5a064a072a5626052754270428432a281a571827140315140214071304310321051a9509671544072a562605273425142704250424031214071305120431032105096a27674a576a4705491434072a5626052504240314310509674a5a25470544072a56260527542509674a5a2547054a56260527542509674a5a254a56294526052a29650969265a564)) = box17149_5_gram8_run0 := by decide +kernel

private def box17149_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram8_run0.bind (run row17149Orientation.signs 32 0x542050a7428740a674a5a064a072a5626052754270428432a281a571827140315140214071304310321051a9509671544072a562605273425142704250424031214071305120431032105096a27674a576a47054))).map Grid.toRows)
private def box17149_5_gram8_run32 : Option (Grid 12) := box17149_5_gram8_run32Rows.map Grid.ofRows
private theorem box17149_5_gram8_run32_eq : (box17149_5_gram8_run0.bind (run row17149Orientation.signs 32 0x542050a7428740a674a5a064a072a5626052754270428432a281a571827140315140214071304310321051a9509671544072a562605273425142704250424031214071305120431032105096a27674a576a47054)) = box17149_5_gram8_run32 := by decide +kernel

private def box17149_5_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram8_run32.bind (run row17149Orientation.signs 10 0x542050a7428740a674a5a064a072a56260527542))).map Grid.toRows)
private def box17149_5_gram8_run64 : Option (Grid 12) := box17149_5_gram8_run64Rows.map Grid.ofRows
private theorem box17149_5_gram8_run64_eq : (box17149_5_gram8_run32.bind (run row17149Orientation.signs 10 0x542050a7428740a674a5a064a072a56260527542)) = box17149_5_gram8_run64 := by decide +kernel

private theorem box17149_5_gram8_run : box17149_5_gram6_right.bind (run row17149Orientation.signs 74 0x542050a7428740a674a5a064a072a5626052754270428432a281a571827140315140214071304310321051a9509671544072a562605273425142704250424031214071305120431032105096a27674a576a4705491434072a5626052504240314310509674a5a25470544072a56260527542509674a5a2547054a56260527542509674a5a254a56294526052a29650969265a564) = box17149_5_gram8_run64 :=
  run_from_eq row17149Orientation.signs 32 42 0x542050a7428740a674a5a064a072a5626052754270428432a281a571827140315140214071304310321051a9509671544072a562605273425142704250424031214071305120431032105096a27674a576a4705491434072a5626052504240314310509674a5a25470544072a56260527542509674a5a2547054a56260527542509674a5a254a56294526052a29650969265a564 box17149_5_gram8_run0_eq (run_from_eq row17149Orientation.signs 32 10 0x542050a7428740a674a5a064a072a5626052754270428432a281a571827140315140214071304310321051a9509671544072a562605273425142704250424031214071305120431032105096a27674a576a47054 box17149_5_gram8_run32_eq (box17149_5_gram8_run64_eq))

def box17149_5_gram8 : Tree 12 := .close 74 0x542050a7428740a674a5a064a072a5626052754270428432a281a571827140315140214071304310321051a9509671544072a562605273425142704250424031214071305120431032105096a27674a576a4705491434072a5626052504240314310509674a5a25470544072a56260527542509674a5a2547054a56260527542509674a5a254a56294526052a29650969265a564
private theorem box17149_5_gram8_checked : box17149_5_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box17149_5_gram8_run (by decide +kernel)

def box17149_5_gram6 : Tree 12 := .split 0 0x0 5 6 (139172577098895) box17149_5_gram7 box17149_5_gram8
private theorem box17149_5_gram6_checked : box17149_5_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_5_gram6_run box17149_5_gram6_left_eq box17149_5_gram6_right_eq box17149_5_gram7_checked box17149_5_gram8_checked

private theorem box17149_5_gram9_run : box17149_5_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_5_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_5_gram5_right

private def box17149_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram5_right 0 0 5 6 (139172577098895) false).map Grid.toRows)
private def box17149_5_gram9_left : Option (Grid 12) := box17149_5_gram9_leftRows.map Grid.ofRows
private theorem box17149_5_gram9_left_eq : splitChild? row17149Orientation.signs box17149_5_gram5_right 0 0 5 6 (139172577098895) false = box17149_5_gram9_left := by decide +kernel

private def box17149_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram5_right 0 0 5 6 (139172577098895) true).map Grid.toRows)
private def box17149_5_gram9_right : Option (Grid 12) := box17149_5_gram9_rightRows.map Grid.ofRows
private theorem box17149_5_gram9_right_eq : splitChild? row17149Orientation.signs box17149_5_gram5_right 0 0 5 6 (139172577098895) true = box17149_5_gram9_right := by decide +kernel

private def box17149_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram9_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a484328271214071307420431074a676a4327471544072734251427042403174204310321074a676a44072403121407420431074a676a440724031431074a676a4705440724031431074a676a4407250424031431074a676a47054407250424031431074a676a471a47054407250424031431074a6706576a440724031431074a6706576a4407274a6706576a474a6509650627652))).map Grid.toRows)
private def box17149_5_gram10_run0 : Option (Grid 12) := box17149_5_gram10_run0Rows.map Grid.ofRows
private theorem box17149_5_gram10_run0_eq : (box17149_5_gram9_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a484328271214071307420431074a676a4327471544072734251427042403174204310321074a676a44072403121407420431074a676a440724031431074a676a4705440724031431074a676a4407250424031431074a676a47054407250424031431074a676a471a47054407250424031431074a6706576a440724031431074a6706576a4407274a6706576a474a6509650627652)) = box17149_5_gram10_run0 := by decide +kernel

private def box17149_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram10_run0.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a484328271214071307420431074a676a4327471544072734251427042403174204310321074a676a44072403121407420431074a676a440724031431074a676a4705440724031431074a676a44072504240314310))).map Grid.toRows)
private def box17149_5_gram10_run32 : Option (Grid 12) := box17149_5_gram10_run32Rows.map Grid.ofRows
private theorem box17149_5_gram10_run32_eq : (box17149_5_gram10_run0.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a484328271214071307420431074a676a4327471544072734251427042403174204310321074a676a44072403121407420431074a676a440724031431074a676a4705440724031431074a676a44072504240314310)) = box17149_5_gram10_run32 := by decide +kernel

private def box17149_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram10_run32.bind (run row17149Orientation.signs 15 0x428774a642a6a27676a484328271214071307420431074a676a432747154))).map Grid.toRows)
private def box17149_5_gram10_run64 : Option (Grid 12) := box17149_5_gram10_run64Rows.map Grid.ofRows
private theorem box17149_5_gram10_run64_eq : (box17149_5_gram10_run32.bind (run row17149Orientation.signs 15 0x428774a642a6a27676a484328271214071307420431074a676a432747154)) = box17149_5_gram10_run64 := by decide +kernel

private theorem box17149_5_gram10_run : box17149_5_gram9_left.bind (run row17149Orientation.signs 79 0x428774a642a6a27676a484328271214071307420431074a676a4327471544072734251427042403174204310321074a676a44072403121407420431074a676a440724031431074a676a4705440724031431074a676a4407250424031431074a676a47054407250424031431074a676a471a47054407250424031431074a6706576a440724031431074a6706576a4407274a6706576a474a6509650627652) = box17149_5_gram10_run64 :=
  run_from_eq row17149Orientation.signs 32 47 0x428774a642a6a27676a484328271214071307420431074a676a4327471544072734251427042403174204310321074a676a44072403121407420431074a676a440724031431074a676a4705440724031431074a676a4407250424031431074a676a47054407250424031431074a676a471a47054407250424031431074a6706576a440724031431074a6706576a4407274a6706576a474a6509650627652 box17149_5_gram10_run0_eq (run_from_eq row17149Orientation.signs 32 15 0x428774a642a6a27676a484328271214071307420431074a676a4327471544072734251427042403174204310321074a676a44072403121407420431074a676a440724031431074a676a4705440724031431074a676a44072504240314310 box17149_5_gram10_run32_eq (box17149_5_gram10_run64_eq))

def box17149_5_gram10 : Tree 12 := .close 79 0x428774a642a6a27676a484328271214071307420431074a676a4327471544072734251427042403174204310321074a676a44072403121407420431074a676a440724031431074a676a4705440724031431074a676a4407250424031431074a676a47054407250424031431074a676a471a47054407250424031431074a6706576a440724031431074a6706576a4407274a6706576a474a6509650627652
private theorem box17149_5_gram10_checked : box17149_5_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_5_gram10_run (by decide +kernel)

private def box17149_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram9_right.bind (run row17149Orientation.signs 32 0x90767695976576a49743904373429460324074204310321040a6429674a59783a072a562605298a140319460a260214043105096a064a0724072605273425096a09470549143407260525042403194604310321050967054407260524031214043105096705440726052509670546052509674a5a5626052a29650969265a564))).map Grid.toRows)
private def box17149_5_gram11_run0 : Option (Grid 12) := box17149_5_gram11_run0Rows.map Grid.ofRows
private theorem box17149_5_gram11_run0_eq : (box17149_5_gram9_right.bind (run row17149Orientation.signs 32 0x90767695976576a49743904373429460324074204310321040a6429674a59783a072a562605298a140319460a260214043105096a064a0724072605273425096a09470549143407260525042403194604310321050967054407260524031214043105096705440726052509670546052509674a5a5626052a29650969265a564)) = box17149_5_gram11_run0 := by decide +kernel

private def box17149_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram11_run0.bind (run row17149Orientation.signs 32 0x90767695976576a49743904373429460324074204310321040a6429674a59783a072a562605298a140319460a260214043105096a064a0724072605273425096))).map Grid.toRows)
private def box17149_5_gram11_run32 : Option (Grid 12) := box17149_5_gram11_run32Rows.map Grid.ofRows
private theorem box17149_5_gram11_run32_eq : (box17149_5_gram11_run0.bind (run row17149Orientation.signs 32 0x90767695976576a49743904373429460324074204310321040a6429674a59783a072a562605298a140319460a260214043105096a064a0724072605273425096)) = box17149_5_gram11_run32 := by decide +kernel

private theorem box17149_5_gram11_run : box17149_5_gram9_right.bind (run row17149Orientation.signs 64 0x90767695976576a49743904373429460324074204310321040a6429674a59783a072a562605298a140319460a260214043105096a064a0724072605273425096a09470549143407260525042403194604310321050967054407260524031214043105096705440726052509670546052509674a5a5626052a29650969265a564) = box17149_5_gram11_run32 :=
  run_from_eq row17149Orientation.signs 32 32 0x90767695976576a49743904373429460324074204310321040a6429674a59783a072a562605298a140319460a260214043105096a064a0724072605273425096a09470549143407260525042403194604310321050967054407260524031214043105096705440726052509670546052509674a5a5626052a29650969265a564 box17149_5_gram11_run0_eq (box17149_5_gram11_run32_eq)

def box17149_5_gram11 : Tree 12 := .close 64 0x90767695976576a49743904373429460324074204310321040a6429674a59783a072a562605298a140319460a260214043105096a064a0724072605273425096a09470549143407260525042403194604310321050967054407260524031214043105096705440726052509670546052509674a5a5626052a29650969265a564
private theorem box17149_5_gram11_checked : box17149_5_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box17149_5_gram11_run (by decide +kernel)

def box17149_5_gram9 : Tree 12 := .split 0 0x0 5 6 (139172577098895) box17149_5_gram10 box17149_5_gram11
private theorem box17149_5_gram9_checked : box17149_5_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_5_gram9_run box17149_5_gram9_left_eq box17149_5_gram9_right_eq box17149_5_gram10_checked box17149_5_gram11_checked

def box17149_5_gram5 : Tree 12 := .split 0 0x0 4 5 (42361172280489) box17149_5_gram6 box17149_5_gram9
private theorem box17149_5_gram5_checked : box17149_5_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_5_gram5_run box17149_5_gram5_left_eq box17149_5_gram5_right_eq box17149_5_gram6_checked box17149_5_gram9_checked

private def box17149_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram4_right.bind (run row17149Orientation.signs 2 0xa2969265))).map Grid.toRows)
private def box17149_5_gram12_run0 : Option (Grid 12) := box17149_5_gram12_run0Rows.map Grid.ofRows
private theorem box17149_5_gram12_run0_eq : (box17149_5_gram4_right.bind (run row17149Orientation.signs 2 0xa2969265)) = box17149_5_gram12_run0 := by decide +kernel

private theorem box17149_5_gram12_run : box17149_5_gram4_right.bind (run row17149Orientation.signs 2 0xa2969265) = box17149_5_gram12_run0 :=
  box17149_5_gram12_run0_eq

private def box17149_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram12_run0 0 0 4 5 (42361172280489) false).map Grid.toRows)
private def box17149_5_gram12_left : Option (Grid 12) := box17149_5_gram12_leftRows.map Grid.ofRows
private theorem box17149_5_gram12_left_eq : splitChild? row17149Orientation.signs box17149_5_gram12_run0 0 0 4 5 (42361172280489) false = box17149_5_gram12_left := by decide +kernel

private def box17149_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram12_run0 0 0 4 5 (42361172280489) true).map Grid.toRows)
private def box17149_5_gram12_right : Option (Grid 12) := box17149_5_gram12_rightRows.map Grid.ofRows
private theorem box17149_5_gram12_right_eq : splitChild? row17149Orientation.signs box17149_5_gram12_run0 0 0 4 5 (42361172280489) true = box17149_5_gram12_right := by decide +kernel

private def box17149_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram12_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_5_gram13_run0 : Option (Grid 12) := box17149_5_gram13_run0Rows.map Grid.ofRows
private theorem box17149_5_gram13_run0_eq : (box17149_5_gram12_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_5_gram13_run0 := by decide +kernel

private theorem box17149_5_gram13_run : box17149_5_gram12_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_5_gram13_run0 :=
  box17149_5_gram13_run0_eq

private def box17149_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram13_run0 0 0 5 6 (183727191419705) false).map Grid.toRows)
private def box17149_5_gram13_left : Option (Grid 12) := box17149_5_gram13_leftRows.map Grid.ofRows
private theorem box17149_5_gram13_left_eq : splitChild? row17149Orientation.signs box17149_5_gram13_run0 0 0 5 6 (183727191419705) false = box17149_5_gram13_left := by decide +kernel

private def box17149_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram13_run0 0 0 5 6 (183727191419705) true).map Grid.toRows)
private def box17149_5_gram13_right : Option (Grid 12) := box17149_5_gram13_rightRows.map Grid.ofRows
private theorem box17149_5_gram13_right_eq : splitChild? row17149Orientation.signs box17149_5_gram13_run0 0 0 5 6 (183727191419705) true = box17149_5_gram13_right := by decide +kernel

private def box17149_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram13_left.bind (run row17149Orientation.signs 32 0x4031437074307310431074a5735471544072a562754251427042403121407120431051a974a5a25470544072a562754250424031431074a571a4a25470544072a5627542514240212140509674a5a2547054a56260524052a296509674a59265a562))).map Grid.toRows)
private def box17149_5_gram14_run0 : Option (Grid 12) := box17149_5_gram14_run0Rows.map Grid.ofRows
private theorem box17149_5_gram14_run0_eq : (box17149_5_gram13_left.bind (run row17149Orientation.signs 32 0x4031437074307310431074a5735471544072a562754251427042403121407120431051a974a5a25470544072a562754250424031431074a571a4a25470544072a5627542514240212140509674a5a2547054a56260524052a296509674a59265a562)) = box17149_5_gram14_run0 := by decide +kernel

private def box17149_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram14_run0.bind (run row17149Orientation.signs 17 0x4031437074307310431074a5735471544072a5627542514270424031214071204310))).map Grid.toRows)
private def box17149_5_gram14_run32 : Option (Grid 12) := box17149_5_gram14_run32Rows.map Grid.ofRows
private theorem box17149_5_gram14_run32_eq : (box17149_5_gram14_run0.bind (run row17149Orientation.signs 17 0x4031437074307310431074a5735471544072a5627542514270424031214071204310)) = box17149_5_gram14_run32 := by decide +kernel

private theorem box17149_5_gram14_run : box17149_5_gram13_left.bind (run row17149Orientation.signs 49 0x4031437074307310431074a5735471544072a562754251427042403121407120431051a974a5a25470544072a562754250424031431074a571a4a25470544072a5627542514240212140509674a5a2547054a56260524052a296509674a59265a562) = box17149_5_gram14_run32 :=
  run_from_eq row17149Orientation.signs 32 17 0x4031437074307310431074a5735471544072a562754251427042403121407120431051a974a5a25470544072a562754250424031431074a571a4a25470544072a5627542514240212140509674a5a2547054a56260524052a296509674a59265a562 box17149_5_gram14_run0_eq (box17149_5_gram14_run32_eq)

def box17149_5_gram14 : Tree 12 := .close 49 0x4031437074307310431074a5735471544072a562754251427042403121407120431051a974a5a25470544072a562754250424031431074a571a4a25470544072a5627542514240212140509674a5a2547054a56260524052a296509674a59265a562
private theorem box17149_5_gram14_checked : box17149_5_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box17149_5_gram14_run (by decide +kernel)

private def box17149_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram13_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_5_gram15_run0 : Option (Grid 12) := box17149_5_gram15_run0Rows.map Grid.ofRows
private theorem box17149_5_gram15_run0_eq : (box17149_5_gram13_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_5_gram15_run0 := by decide +kernel

private theorem box17149_5_gram15_run : box17149_5_gram13_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_5_gram15_run0 :=
  box17149_5_gram15_run0_eq

def box17149_5_gram15 : Tree 12 := .close 1 0x6054
private theorem box17149_5_gram15_checked : box17149_5_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box17149_5_gram15_run (by decide +kernel)

def box17149_5_gram13 : Tree 12 := .split 1 0xa564 5 6 (183727191419705) box17149_5_gram14 box17149_5_gram15
private theorem box17149_5_gram13_checked : box17149_5_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box17149_5_gram13_run box17149_5_gram13_left_eq box17149_5_gram13_right_eq box17149_5_gram14_checked box17149_5_gram15_checked

private def box17149_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram12_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_5_gram16_run0 : Option (Grid 12) := box17149_5_gram16_run0Rows.map Grid.ofRows
private theorem box17149_5_gram16_run0_eq : (box17149_5_gram12_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_5_gram16_run0 := by decide +kernel

private theorem box17149_5_gram16_run : box17149_5_gram12_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_5_gram16_run0 :=
  box17149_5_gram16_run0_eq

def box17149_5_gram16 : Tree 12 := .close 1 0x6054
private theorem box17149_5_gram16_checked : box17149_5_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box17149_5_gram16_run (by decide +kernel)

def box17149_5_gram12 : Tree 12 := .split 2 0xa2969265 4 5 (42361172280489) box17149_5_gram13 box17149_5_gram16
private theorem box17149_5_gram12_checked : box17149_5_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_5_gram12_run box17149_5_gram12_left_eq box17149_5_gram12_right_eq box17149_5_gram13_checked box17149_5_gram16_checked

def box17149_5_gram4 : Tree 12 := .split 0 0x0 5 6 (161449884259300) box17149_5_gram5 box17149_5_gram12
private theorem box17149_5_gram4_checked : box17149_5_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_5_gram4_run box17149_5_gram4_left_eq box17149_5_gram4_right_eq box17149_5_gram5_checked box17149_5_gram12_checked

private theorem box17149_5_gram17_run : box17149_5_gram3_right.bind (run row17149Orientation.signs 0 0x0) = box17149_5_gram3_right :=
  run_from_zero row17149Orientation.signs 0 box17149_5_gram3_right

private def box17149_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram3_right 0 0 5 6 (146599980060303) false).map Grid.toRows)
private def box17149_5_gram17_left : Option (Grid 12) := box17149_5_gram17_leftRows.map Grid.ofRows
private theorem box17149_5_gram17_left_eq : splitChild? row17149Orientation.signs box17149_5_gram3_right 0 0 5 6 (146599980060303) false = box17149_5_gram17_left := by decide +kernel

private def box17149_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram3_right 0 0 5 6 (146599980060303) true).map Grid.toRows)
private def box17149_5_gram17_right : Option (Grid 12) := box17149_5_gram17_rightRows.map Grid.ofRows
private theorem box17149_5_gram17_right_eq : splitChild? row17149Orientation.signs box17149_5_gram3_right 0 0 5 6 (146599980060303) true = box17149_5_gram17_right := by decide +kernel

private def box17149_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram17_left.bind (run row17149Orientation.signs 4 0x5096926597627652))).map Grid.toRows)
private def box17149_5_gram18_run0 : Option (Grid 12) := box17149_5_gram18_run0Rows.map Grid.ofRows
private theorem box17149_5_gram18_run0_eq : (box17149_5_gram17_left.bind (run row17149Orientation.signs 4 0x5096926597627652)) = box17149_5_gram18_run0 := by decide +kernel

private theorem box17149_5_gram18_run : box17149_5_gram17_left.bind (run row17149Orientation.signs 4 0x5096926597627652) = box17149_5_gram18_run0 :=
  box17149_5_gram18_run0_eq

private def box17149_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram18_run0 0 0 4 5 (89116408366095) false).map Grid.toRows)
private def box17149_5_gram18_left : Option (Grid 12) := box17149_5_gram18_leftRows.map Grid.ofRows
private theorem box17149_5_gram18_left_eq : splitChild? row17149Orientation.signs box17149_5_gram18_run0 0 0 4 5 (89116408366095) false = box17149_5_gram18_left := by decide +kernel

private def box17149_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram18_run0 0 0 4 5 (89116408366095) true).map Grid.toRows)
private def box17149_5_gram18_right : Option (Grid 12) := box17149_5_gram18_rightRows.map Grid.ofRows
private theorem box17149_5_gram18_right_eq : splitChild? row17149Orientation.signs box17149_5_gram18_run0 0 0 4 5 (89116408366095) true = box17149_5_gram18_right := by decide +kernel

private def box17149_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram18_left.bind (run row17149Orientation.signs 6 0x76a474a676a474a676a474a6))).map Grid.toRows)
private def box17149_5_gram19_run0 : Option (Grid 12) := box17149_5_gram19_run0Rows.map Grid.ofRows
private theorem box17149_5_gram19_run0_eq : (box17149_5_gram18_left.bind (run row17149Orientation.signs 6 0x76a474a676a474a676a474a6)) = box17149_5_gram19_run0 := by decide +kernel

private theorem box17149_5_gram19_run : box17149_5_gram18_left.bind (run row17149Orientation.signs 6 0x76a474a676a474a676a474a6) = box17149_5_gram19_run0 :=
  box17149_5_gram19_run0_eq

private def box17149_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram19_run0 0 0 5 6 (131747624999397) false).map Grid.toRows)
private def box17149_5_gram19_left : Option (Grid 12) := box17149_5_gram19_leftRows.map Grid.ofRows
private theorem box17149_5_gram19_left_eq : splitChild? row17149Orientation.signs box17149_5_gram19_run0 0 0 5 6 (131747624999397) false = box17149_5_gram19_left := by decide +kernel

private def box17149_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_5_gram19_run0 0 0 5 6 (131747624999397) true).map Grid.toRows)
private def box17149_5_gram19_right : Option (Grid 12) := box17149_5_gram19_rightRows.map Grid.ofRows
private theorem box17149_5_gram19_right_eq : splitChild? row17149Orientation.signs box17149_5_gram19_run0 0 0 5 6 (131747624999397) true = box17149_5_gram19_right := by decide +kernel

private def box17149_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram19_left.bind (run row17149Orientation.signs 32 0x9076976576a497436052974294607420431074a6507676a4704340727562734240317420431074a676a43274407273424031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652))).map Grid.toRows)
private def box17149_5_gram20_run0 : Option (Grid 12) := box17149_5_gram20_run0Rows.map Grid.ofRows
private theorem box17149_5_gram20_run0_eq : (box17149_5_gram19_left.bind (run row17149Orientation.signs 32 0x9076976576a497436052974294607420431074a6507676a4704340727562734240317420431074a676a43274407273424031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652)) = box17149_5_gram20_run0 := by decide +kernel

private def box17149_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram20_run0.bind (run row17149Orientation.signs 11 0x9076976576a497436052974294607420431074a65076))).map Grid.toRows)
private def box17149_5_gram20_run32 : Option (Grid 12) := box17149_5_gram20_run32Rows.map Grid.ofRows
private theorem box17149_5_gram20_run32_eq : (box17149_5_gram20_run0.bind (run row17149Orientation.signs 11 0x9076976576a497436052974294607420431074a65076)) = box17149_5_gram20_run32 := by decide +kernel

private theorem box17149_5_gram20_run : box17149_5_gram19_left.bind (run row17149Orientation.signs 43 0x9076976576a497436052974294607420431074a6507676a4704340727562734240317420431074a676a43274407273424031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652) = box17149_5_gram20_run32 :=
  run_from_eq row17149Orientation.signs 32 11 0x9076976576a497436052974294607420431074a6507676a4704340727562734240317420431074a676a43274407273424031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652 box17149_5_gram20_run0_eq (box17149_5_gram20_run32_eq)

def box17149_5_gram20 : Tree 12 := .close 43 0x9076976576a497436052974294607420431074a6507676a4704340727562734240317420431074a676a43274407273424031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652
private theorem box17149_5_gram20_checked : box17149_5_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box17149_5_gram20_run (by decide +kernel)

private def box17149_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram19_right.bind (run row17149Orientation.signs 32 0xa0979074a06497439043407260529742734270424031a96094603240431032105076a0647054a07240727562605240314310507676a4a0947054407274a57065a56242965096a29594659265a564))).map Grid.toRows)
private def box17149_5_gram21_run0 : Option (Grid 12) := box17149_5_gram21_run0Rows.map Grid.ofRows
private theorem box17149_5_gram21_run0_eq : (box17149_5_gram19_right.bind (run row17149Orientation.signs 32 0xa0979074a06497439043407260529742734270424031a96094603240431032105076a0647054a07240727562605240314310507676a4a0947054407274a57065a56242965096a29594659265a564)) = box17149_5_gram21_run0 := by decide +kernel

private def box17149_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram21_run0.bind (run row17149Orientation.signs 7 0xa0979074a0649743904340726052))).map Grid.toRows)
private def box17149_5_gram21_run32 : Option (Grid 12) := box17149_5_gram21_run32Rows.map Grid.ofRows
private theorem box17149_5_gram21_run32_eq : (box17149_5_gram21_run0.bind (run row17149Orientation.signs 7 0xa0979074a0649743904340726052)) = box17149_5_gram21_run32 := by decide +kernel

private theorem box17149_5_gram21_run : box17149_5_gram19_right.bind (run row17149Orientation.signs 39 0xa0979074a06497439043407260529742734270424031a96094603240431032105076a0647054a07240727562605240314310507676a4a0947054407274a57065a56242965096a29594659265a564) = box17149_5_gram21_run32 :=
  run_from_eq row17149Orientation.signs 32 7 0xa0979074a06497439043407260529742734270424031a96094603240431032105076a0647054a07240727562605240314310507676a4a0947054407274a57065a56242965096a29594659265a564 box17149_5_gram21_run0_eq (box17149_5_gram21_run32_eq)

def box17149_5_gram21 : Tree 12 := .close 39 0xa0979074a06497439043407260529742734270424031a96094603240431032105076a0647054a07240727562605240314310507676a4a0947054407274a57065a56242965096a29594659265a564
private theorem box17149_5_gram21_checked : box17149_5_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box17149_5_gram21_run (by decide +kernel)

def box17149_5_gram19 : Tree 12 := .split 6 0x76a474a676a474a676a474a6 5 6 (131747624999397) box17149_5_gram20 box17149_5_gram21
private theorem box17149_5_gram19_checked : box17149_5_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box17149_5_gram19_run box17149_5_gram19_left_eq box17149_5_gram19_right_eq box17149_5_gram20_checked box17149_5_gram21_checked

private def box17149_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram18_right.bind (run row17149Orientation.signs 30 0xa09797a5a064974360527342403194603240431032105064407275624031431040a697a574a570a5a094a072a56270626052507676a5a2959465a564))).map Grid.toRows)
private def box17149_5_gram22_run0 : Option (Grid 12) := box17149_5_gram22_run0Rows.map Grid.ofRows
private theorem box17149_5_gram22_run0_eq : (box17149_5_gram18_right.bind (run row17149Orientation.signs 30 0xa09797a5a064974360527342403194603240431032105064407275624031431040a697a574a570a5a094a072a56270626052507676a5a2959465a564)) = box17149_5_gram22_run0 := by decide +kernel

private theorem box17149_5_gram22_run : box17149_5_gram18_right.bind (run row17149Orientation.signs 30 0xa09797a5a064974360527342403194603240431032105064407275624031431040a697a574a570a5a094a072a56270626052507676a5a2959465a564) = box17149_5_gram22_run0 :=
  box17149_5_gram22_run0_eq

def box17149_5_gram22 : Tree 12 := .close 30 0xa09797a5a064974360527342403194603240431032105064407275624031431040a697a574a570a5a094a072a56270626052507676a5a2959465a564
private theorem box17149_5_gram22_checked : box17149_5_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box17149_5_gram22_run (by decide +kernel)

def box17149_5_gram18 : Tree 12 := .split 4 0x5096926597627652 4 5 (89116408366095) box17149_5_gram19 box17149_5_gram22
private theorem box17149_5_gram18_checked : box17149_5_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box17149_5_gram18_run box17149_5_gram18_left_eq box17149_5_gram18_right_eq box17149_5_gram19_checked box17149_5_gram22_checked

private def box17149_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram17_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_5_gram23_run0 : Option (Grid 12) := box17149_5_gram23_run0Rows.map Grid.ofRows
private theorem box17149_5_gram23_run0_eq : (box17149_5_gram17_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_5_gram23_run0 := by decide +kernel

private theorem box17149_5_gram23_run : box17149_5_gram17_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_5_gram23_run0 :=
  box17149_5_gram23_run0_eq

def box17149_5_gram23 : Tree 12 := .close 1 0x6054
private theorem box17149_5_gram23_checked : box17149_5_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_5_gram23_run (by decide +kernel)

def box17149_5_gram17 : Tree 12 := .split 0 0x0 5 6 (146599980060303) box17149_5_gram18 box17149_5_gram23
private theorem box17149_5_gram17_checked : box17149_5_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_5_gram17_run box17149_5_gram17_left_eq box17149_5_gram17_right_eq box17149_5_gram18_checked box17149_5_gram23_checked

def box17149_5_gram3 : Tree 12 := .split 5 0x76a474a676a474a676a4 4 5 (65738790323292) box17149_5_gram4 box17149_5_gram17
private theorem box17149_5_gram3_checked : box17149_5_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_5_gram3_run box17149_5_gram3_left_eq box17149_5_gram3_right_eq box17149_5_gram4_checked box17149_5_gram17_checked

def box17149_5_gram1 : Tree 12 := .split 8 0x74a676a474a676a474a676a474a676a4 5 6 (116895269938491) box17149_5_gram2 box17149_5_gram3
private theorem box17149_5_gram1_checked : box17149_5_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_5_gram1_run box17149_5_gram1_left_eq box17149_5_gram1_right_eq box17149_5_gram2_checked box17149_5_gram3_checked

private def box17149_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_5_gram0_right.bind (run row17149Orientation.signs 11 0x76a47462764242b576a4b26474a642b576a476526542))).map Grid.toRows)
private def box17149_5_gram24_run0 : Option (Grid 12) := box17149_5_gram24_run0Rows.map Grid.ofRows
private theorem box17149_5_gram24_run0_eq : (box17149_5_gram0_right.bind (run row17149Orientation.signs 11 0x76a47462764242b576a4b26474a642b576a476526542)) = box17149_5_gram24_run0 := by decide +kernel

private theorem box17149_5_gram24_run : box17149_5_gram0_right.bind (run row17149Orientation.signs 11 0x76a47462764242b576a4b26474a642b576a476526542) = box17149_5_gram24_run0 :=
  box17149_5_gram24_run0_eq

def box17149_5_gram24 : Tree 12 := .close 11 0x76a47462764242b576a4b26474a642b576a476526542
private theorem box17149_5_gram24_checked : box17149_5_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box17149_5_gram24_run (by decide +kernel)

def box17149_5_gram0 : Tree 12 := .split 10 0x74a64021214076a4402174a676a474a6a0967642 4 5 (112494026408898) box17149_5_gram1 box17149_5_gram24
private theorem box17149_5_gram0_checked : box17149_5_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_5_start = true :=
  Tree.checkToFrom_split_eq box17149_5_gram0_run box17149_5_gram0_left_eq box17149_5_gram0_right_eq box17149_5_gram1_checked box17149_5_gram24_checked

def box17149_5 : CoherenceTree 12 := .box box17149_5_gram0

theorem box17149_5_checked : box17149_5.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box17149_5_gram0)
    box17149_5_start_eq box17149_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
