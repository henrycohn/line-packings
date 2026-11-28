module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17149_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box17149_4_start : Option (Grid 12) := box17149_4_startRows.map Grid.ofRows
private theorem box17149_4_start_eq : (some (angleStart row17149Pattern row17149Cuts (205265626766245, 205635062673177))) = box17149_4_start := by decide +kernel

private def box17149_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_start.bind (run row17149Orientation.signs 10 0x74a676a474a676a474a676a474a6764240212140))).map Grid.toRows)
private def box17149_4_gram0_run0 : Option (Grid 12) := box17149_4_gram0_run0Rows.map Grid.ofRows
private theorem box17149_4_gram0_run0_eq : (box17149_4_start.bind (run row17149Orientation.signs 10 0x74a676a474a676a474a676a474a6764240212140)) = box17149_4_gram0_run0 := by decide +kernel

private theorem box17149_4_gram0_run : box17149_4_start.bind (run row17149Orientation.signs 10 0x74a676a474a676a474a676a474a6764240212140) = box17149_4_gram0_run0 :=
  box17149_4_gram0_run0_eq

private def box17149_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram0_run0 0 0 4 5 (111770001300543) false).map Grid.toRows)
private def box17149_4_gram0_left : Option (Grid 12) := box17149_4_gram0_leftRows.map Grid.ofRows
private theorem box17149_4_gram0_left_eq : splitChild? row17149Orientation.signs box17149_4_gram0_run0 0 0 4 5 (111770001300543) false = box17149_4_gram0_left := by decide +kernel

private def box17149_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram0_run0 0 0 4 5 (111770001300543) true).map Grid.toRows)
private def box17149_4_gram0_right : Option (Grid 12) := box17149_4_gram0_rightRows.map Grid.ofRows
private theorem box17149_4_gram0_right_eq : splitChild? row17149Orientation.signs box17149_4_gram0_run0 0 0 4 5 (111770001300543) true = box17149_4_gram0_right := by decide +kernel

private def box17149_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram0_left.bind (run row17149Orientation.signs 2 0x74a676a4))).map Grid.toRows)
private def box17149_4_gram1_run0 : Option (Grid 12) := box17149_4_gram1_run0Rows.map Grid.ofRows
private theorem box17149_4_gram1_run0_eq : (box17149_4_gram0_left.bind (run row17149Orientation.signs 2 0x74a676a4)) = box17149_4_gram1_run0 := by decide +kernel

private theorem box17149_4_gram1_run : box17149_4_gram0_left.bind (run row17149Orientation.signs 2 0x74a676a4) = box17149_4_gram1_run0 :=
  box17149_4_gram1_run0_eq

private def box17149_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram1_run0 0 0 5 6 (115716335466228) false).map Grid.toRows)
private def box17149_4_gram1_left : Option (Grid 12) := box17149_4_gram1_leftRows.map Grid.ofRows
private theorem box17149_4_gram1_left_eq : splitChild? row17149Orientation.signs box17149_4_gram1_run0 0 0 5 6 (115716335466228) false = box17149_4_gram1_left := by decide +kernel

private def box17149_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram1_run0 0 0 5 6 (115716335466228) true).map Grid.toRows)
private def box17149_4_gram1_right : Option (Grid 12) := box17149_4_gram1_rightRows.map Grid.ofRows
private theorem box17149_4_gram1_right_eq : splitChild? row17149Orientation.signs box17149_4_gram1_run0 0 0 5 6 (115716335466228) true = box17149_4_gram1_right := by decide +kernel

private def box17149_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram1_left.bind (run row17149Orientation.signs 29 0x724074304230431074a676a4327440727342704240313290431074a6926576a4657240724031431074a6706576a4407274a65096706576a47652))).map Grid.toRows)
private def box17149_4_gram2_run0 : Option (Grid 12) := box17149_4_gram2_run0Rows.map Grid.ofRows
private theorem box17149_4_gram2_run0_eq : (box17149_4_gram1_left.bind (run row17149Orientation.signs 29 0x724074304230431074a676a4327440727342704240313290431074a6926576a4657240724031431074a6706576a4407274a65096706576a47652)) = box17149_4_gram2_run0 := by decide +kernel

private theorem box17149_4_gram2_run : box17149_4_gram1_left.bind (run row17149Orientation.signs 29 0x724074304230431074a676a4327440727342704240313290431074a6926576a4657240724031431074a6706576a4407274a65096706576a47652) = box17149_4_gram2_run0 :=
  box17149_4_gram2_run0_eq

def box17149_4_gram2 : Tree 12 := .close 29 0x724074304230431074a676a4327440727342704240313290431074a6926576a4657240724031431074a6706576a4407274a65096706576a47652
private theorem box17149_4_gram2_checked : box17149_4_gram2.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box17149_4_gram2_run (by decide +kernel)

private theorem box17149_4_gram3_run : box17149_4_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_4_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_4_gram1_right

private def box17149_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram1_right 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box17149_4_gram3_left : Option (Grid 12) := box17149_4_gram3_leftRows.map Grid.ofRows
private theorem box17149_4_gram3_left_eq : splitChild? row17149Orientation.signs box17149_4_gram1_right 0 0 4 5 (64837470614226) false = box17149_4_gram3_left := by decide +kernel

private def box17149_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram1_right 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box17149_4_gram3_right : Option (Grid 12) := box17149_4_gram3_rightRows.map Grid.ofRows
private theorem box17149_4_gram3_right_eq : splitChild? row17149Orientation.signs box17149_4_gram1_right 0 0 4 5 (64837470614226) true = box17149_4_gram3_right := by decide +kernel

private theorem box17149_4_gram4_run : box17149_4_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_4_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_4_gram3_left

private def box17149_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram3_left 0 0 5 6 (160675699069702) false).map Grid.toRows)
private def box17149_4_gram4_left : Option (Grid 12) := box17149_4_gram4_leftRows.map Grid.ofRows
private theorem box17149_4_gram4_left_eq : splitChild? row17149Orientation.signs box17149_4_gram3_left 0 0 5 6 (160675699069702) false = box17149_4_gram4_left := by decide +kernel

private def box17149_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram3_left 0 0 5 6 (160675699069702) true).map Grid.toRows)
private def box17149_4_gram4_right : Option (Grid 12) := box17149_4_gram4_rightRows.map Grid.ofRows
private theorem box17149_4_gram4_right_eq : splitChild? row17149Orientation.signs box17149_4_gram3_left 0 0 5 6 (160675699069702) true = box17149_4_gram4_right := by decide +kernel

private def box17149_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram4_left.bind (run row17149Orientation.signs 1 0x9265))).map Grid.toRows)
private def box17149_4_gram5_run0 : Option (Grid 12) := box17149_4_gram5_run0Rows.map Grid.ofRows
private theorem box17149_4_gram5_run0_eq : (box17149_4_gram4_left.bind (run row17149Orientation.signs 1 0x9265)) = box17149_4_gram5_run0 := by decide +kernel

private theorem box17149_4_gram5_run : box17149_4_gram4_left.bind (run row17149Orientation.signs 1 0x9265) = box17149_4_gram5_run0 :=
  box17149_4_gram5_run0_eq

private def box17149_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram5_run0 0 0 4 5 (41371205271068) false).map Grid.toRows)
private def box17149_4_gram5_left : Option (Grid 12) := box17149_4_gram5_leftRows.map Grid.ofRows
private theorem box17149_4_gram5_left_eq : splitChild? row17149Orientation.signs box17149_4_gram5_run0 0 0 4 5 (41371205271068) false = box17149_4_gram5_left := by decide +kernel

private def box17149_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram5_run0 0 0 4 5 (41371205271068) true).map Grid.toRows)
private def box17149_4_gram5_right : Option (Grid 12) := box17149_4_gram5_rightRows.map Grid.ofRows
private theorem box17149_4_gram5_right_eq : splitChild? row17149Orientation.signs box17149_4_gram5_run0 0 0 4 5 (41371205271068) true = box17149_4_gram5_right := by decide +kernel

private theorem box17149_4_gram6_run : box17149_4_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_4_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_4_gram5_left

private def box17149_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram5_left 0 0 5 6 (138196017267965) false).map Grid.toRows)
private def box17149_4_gram6_left : Option (Grid 12) := box17149_4_gram6_leftRows.map Grid.ofRows
private theorem box17149_4_gram6_left_eq : splitChild? row17149Orientation.signs box17149_4_gram5_left 0 0 5 6 (138196017267965) false = box17149_4_gram6_left := by decide +kernel

private def box17149_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram5_left 0 0 5 6 (138196017267965) true).map Grid.toRows)
private def box17149_4_gram6_right : Option (Grid 12) := box17149_4_gram6_rightRows.map Grid.ofRows
private theorem box17149_4_gram6_right_eq : splitChild? row17149Orientation.signs box17149_4_gram5_left 0 0 5 6 (138196017267965) true = box17149_4_gram6_right := by decide +kernel

private def box17149_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram6_left.bind (run row17149Orientation.signs 31 0x70424031431074a64296947540757465706576a47654754250424031431074a64296409676a594759765946576a4a564a562945274a6a296926597627652))).map Grid.toRows)
private def box17149_4_gram7_run0 : Option (Grid 12) := box17149_4_gram7_run0Rows.map Grid.ofRows
private theorem box17149_4_gram7_run0_eq : (box17149_4_gram6_left.bind (run row17149Orientation.signs 31 0x70424031431074a64296947540757465706576a47654754250424031431074a64296409676a594759765946576a4a564a562945274a6a296926597627652)) = box17149_4_gram7_run0 := by decide +kernel

private theorem box17149_4_gram7_run : box17149_4_gram6_left.bind (run row17149Orientation.signs 31 0x70424031431074a64296947540757465706576a47654754250424031431074a64296409676a594759765946576a4a564a562945274a6a296926597627652) = box17149_4_gram7_run0 :=
  box17149_4_gram7_run0_eq

def box17149_4_gram7 : Tree 12 := .close 31 0x70424031431074a64296947540757465706576a47654754250424031431074a64296409676a594759765946576a4a564a562945274a6a296926597627652
private theorem box17149_4_gram7_checked : box17149_4_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box17149_4_gram7_run (by decide +kernel)

private def box17149_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram6_right.bind (run row17149Orientation.signs 32 0x70527542504275a1a57174514031a56051407130512043105096a064a07240726052514270425042403121404310509674a570544072605275427342403143103210509674a570544072a5626052754240212140509674a5a2547054a562605240527542509674a5a254a5626052a29650969265a564))).map Grid.toRows)
private def box17149_4_gram8_run0 : Option (Grid 12) := box17149_4_gram8_run0Rows.map Grid.ofRows
private theorem box17149_4_gram8_run0_eq : (box17149_4_gram6_right.bind (run row17149Orientation.signs 32 0x70527542504275a1a57174514031a56051407130512043105096a064a07240726052514270425042403121404310509674a570544072605275427342403143103210509674a570544072a5626052754240212140509674a5a2547054a562605240527542509674a5a254a5626052a29650969265a564)) = box17149_4_gram8_run0 := by decide +kernel

private def box17149_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram8_run0.bind (run row17149Orientation.signs 27 0x70527542504275a1a57174514031a56051407130512043105096a064a07240726052514270425042403121404310509674a570544072))).map Grid.toRows)
private def box17149_4_gram8_run32 : Option (Grid 12) := box17149_4_gram8_run32Rows.map Grid.ofRows
private theorem box17149_4_gram8_run32_eq : (box17149_4_gram8_run0.bind (run row17149Orientation.signs 27 0x70527542504275a1a57174514031a56051407130512043105096a064a07240726052514270425042403121404310509674a570544072)) = box17149_4_gram8_run32 := by decide +kernel

private theorem box17149_4_gram8_run : box17149_4_gram6_right.bind (run row17149Orientation.signs 59 0x70527542504275a1a57174514031a56051407130512043105096a064a07240726052514270425042403121404310509674a570544072605275427342403143103210509674a570544072a5626052754240212140509674a5a2547054a562605240527542509674a5a254a5626052a29650969265a564) = box17149_4_gram8_run32 :=
  run_from_eq row17149Orientation.signs 32 27 0x70527542504275a1a57174514031a56051407130512043105096a064a07240726052514270425042403121404310509674a570544072605275427342403143103210509674a570544072a5626052754240212140509674a5a2547054a562605240527542509674a5a254a5626052a29650969265a564 box17149_4_gram8_run0_eq (box17149_4_gram8_run32_eq)

def box17149_4_gram8 : Tree 12 := .close 59 0x70527542504275a1a57174514031a56051407130512043105096a064a07240726052514270425042403121404310509674a570544072605275427342403143103210509674a570544072a5626052754240212140509674a5a2547054a562605240527542509674a5a254a5626052a29650969265a564
private theorem box17149_4_gram8_checked : box17149_4_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box17149_4_gram8_run (by decide +kernel)

def box17149_4_gram6 : Tree 12 := .split 0 0x0 5 6 (138196017267965) box17149_4_gram7 box17149_4_gram8
private theorem box17149_4_gram6_checked : box17149_4_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_4_gram6_run box17149_4_gram6_left_eq box17149_4_gram6_right_eq box17149_4_gram7_checked box17149_4_gram8_checked

private theorem box17149_4_gram9_run : box17149_4_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_4_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_4_gram5_right

private def box17149_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram5_right 0 0 5 6 (138196017267965) false).map Grid.toRows)
private def box17149_4_gram9_left : Option (Grid 12) := box17149_4_gram9_leftRows.map Grid.ofRows
private theorem box17149_4_gram9_left_eq : splitChild? row17149Orientation.signs box17149_4_gram5_right 0 0 5 6 (138196017267965) false = box17149_4_gram9_left := by decide +kernel

private def box17149_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram5_right 0 0 5 6 (138196017267965) true).map Grid.toRows)
private def box17149_4_gram9_right : Option (Grid 12) := box17149_4_gram9_rightRows.map Grid.ofRows
private theorem box17149_4_gram9_right_eq : splitChild? row17149Orientation.signs box17149_4_gram5_right 0 0 5 6 (138196017267965) true = box17149_4_gram9_right := by decide +kernel

private def box17149_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram9_left.bind (run row17149Orientation.signs 32 0x428774a6427676a47652754284328271214071307420431082a774a6a27676a471544072514270424031713074204310321074a676a4403121404310705440727342504240314310321074a676a47054407250424031431074a676a4705440724031431074a6706576a4407274a6706576a474a6509650627652))).map Grid.toRows)
private def box17149_4_gram10_run0 : Option (Grid 12) := box17149_4_gram10_run0Rows.map Grid.ofRows
private theorem box17149_4_gram10_run0_eq : (box17149_4_gram9_left.bind (run row17149Orientation.signs 32 0x428774a6427676a47652754284328271214071307420431082a774a6a27676a471544072514270424031713074204310321074a676a4403121404310705440727342504240314310321074a676a47054407250424031431074a676a4705440724031431074a6706576a4407274a6706576a474a6509650627652)) = box17149_4_gram10_run0 := by decide +kernel

private def box17149_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram10_run0.bind (run row17149Orientation.signs 29 0x428774a6427676a47652754284328271214071307420431082a774a6a27676a471544072514270424031713074204310321074a676a440312140))).map Grid.toRows)
private def box17149_4_gram10_run32 : Option (Grid 12) := box17149_4_gram10_run32Rows.map Grid.ofRows
private theorem box17149_4_gram10_run32_eq : (box17149_4_gram10_run0.bind (run row17149Orientation.signs 29 0x428774a6427676a47652754284328271214071307420431082a774a6a27676a471544072514270424031713074204310321074a676a440312140)) = box17149_4_gram10_run32 := by decide +kernel

private theorem box17149_4_gram10_run : box17149_4_gram9_left.bind (run row17149Orientation.signs 61 0x428774a6427676a47652754284328271214071307420431082a774a6a27676a471544072514270424031713074204310321074a676a4403121404310705440727342504240314310321074a676a47054407250424031431074a676a4705440724031431074a6706576a4407274a6706576a474a6509650627652) = box17149_4_gram10_run32 :=
  run_from_eq row17149Orientation.signs 32 29 0x428774a6427676a47652754284328271214071307420431082a774a6a27676a471544072514270424031713074204310321074a676a4403121404310705440727342504240314310321074a676a47054407250424031431074a676a4705440724031431074a6706576a4407274a6706576a474a6509650627652 box17149_4_gram10_run0_eq (box17149_4_gram10_run32_eq)

def box17149_4_gram10 : Tree 12 := .close 61 0x428774a6427676a47652754284328271214071307420431082a774a6a27676a471544072514270424031713074204310321074a676a4403121404310705440727342504240314310321074a676a47054407250424031431074a676a4705440724031431074a6706576a4407274a6706576a474a6509650627652
private theorem box17149_4_gram10_checked : box17149_4_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_4_gram10_run (by decide +kernel)

private def box17149_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram9_right.bind (run row17149Orientation.signs 32 0xa052a571a271a260514021407130512040a64296509671a5a064a072a562605273425142704240319460214051204310321042965096a294705440725042403194604310705440726052403143105096705440726052509671a470546052509674a5a5626052a29650969265a564))).map Grid.toRows)
private def box17149_4_gram11_run0 : Option (Grid 12) := box17149_4_gram11_run0Rows.map Grid.ofRows
private theorem box17149_4_gram11_run0_eq : (box17149_4_gram9_right.bind (run row17149Orientation.signs 32 0xa052a571a271a260514021407130512040a64296509671a5a064a072a562605273425142704240319460214051204310321042965096a294705440725042403194604310705440726052403143105096705440726052509671a470546052509674a5a5626052a29650969265a564)) = box17149_4_gram11_run0 := by decide +kernel

private def box17149_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram11_run0.bind (run row17149Orientation.signs 23 0xa052a571a271a260514021407130512040a64296509671a5a064a072a56260527342514270424031946021405120))).map Grid.toRows)
private def box17149_4_gram11_run32 : Option (Grid 12) := box17149_4_gram11_run32Rows.map Grid.ofRows
private theorem box17149_4_gram11_run32_eq : (box17149_4_gram11_run0.bind (run row17149Orientation.signs 23 0xa052a571a271a260514021407130512040a64296509671a5a064a072a56260527342514270424031946021405120)) = box17149_4_gram11_run32 := by decide +kernel

private theorem box17149_4_gram11_run : box17149_4_gram9_right.bind (run row17149Orientation.signs 55 0xa052a571a271a260514021407130512040a64296509671a5a064a072a562605273425142704240319460214051204310321042965096a294705440725042403194604310705440726052403143105096705440726052509671a470546052509674a5a5626052a29650969265a564) = box17149_4_gram11_run32 :=
  run_from_eq row17149Orientation.signs 32 23 0xa052a571a271a260514021407130512040a64296509671a5a064a072a562605273425142704240319460214051204310321042965096a294705440725042403194604310705440726052403143105096705440726052509671a470546052509674a5a5626052a29650969265a564 box17149_4_gram11_run0_eq (box17149_4_gram11_run32_eq)

def box17149_4_gram11 : Tree 12 := .close 55 0xa052a571a271a260514021407130512040a64296509671a5a064a072a562605273425142704240319460214051204310321042965096a294705440725042403194604310705440726052403143105096705440726052509671a470546052509674a5a5626052a29650969265a564
private theorem box17149_4_gram11_checked : box17149_4_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box17149_4_gram11_run (by decide +kernel)

def box17149_4_gram9 : Tree 12 := .split 0 0x0 5 6 (138196017267965) box17149_4_gram10 box17149_4_gram11
private theorem box17149_4_gram9_checked : box17149_4_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_4_gram9_run box17149_4_gram9_left_eq box17149_4_gram9_right_eq box17149_4_gram10_checked box17149_4_gram11_checked

def box17149_4_gram5 : Tree 12 := .split 1 0x9265 4 5 (41371205271068) box17149_4_gram6 box17149_4_gram9
private theorem box17149_4_gram5_checked : box17149_4_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_4_gram5_run box17149_4_gram5_left_eq box17149_4_gram5_right_eq box17149_4_gram6_checked box17149_4_gram9_checked

private theorem box17149_4_gram12_run : box17149_4_gram4_right.bind (run row17149Orientation.signs 0 0x0) = box17149_4_gram4_right :=
  run_from_zero row17149Orientation.signs 0 box17149_4_gram4_right

private def box17149_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram4_right 0 0 4 5 (41371205271068) false).map Grid.toRows)
private def box17149_4_gram12_left : Option (Grid 12) := box17149_4_gram12_leftRows.map Grid.ofRows
private theorem box17149_4_gram12_left_eq : splitChild? row17149Orientation.signs box17149_4_gram4_right 0 0 4 5 (41371205271068) false = box17149_4_gram12_left := by decide +kernel

private def box17149_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram4_right 0 0 4 5 (41371205271068) true).map Grid.toRows)
private def box17149_4_gram12_right : Option (Grid 12) := box17149_4_gram12_rightRows.map Grid.ofRows
private theorem box17149_4_gram12_right_eq : splitChild? row17149Orientation.signs box17149_4_gram4_right 0 0 4 5 (41371205271068) true = box17149_4_gram12_right := by decide +kernel

private def box17149_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram12_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_4_gram13_run0 : Option (Grid 12) := box17149_4_gram13_run0Rows.map Grid.ofRows
private theorem box17149_4_gram13_run0_eq : (box17149_4_gram12_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_4_gram13_run0 := by decide +kernel

private theorem box17149_4_gram13_run : box17149_4_gram12_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_4_gram13_run0 :=
  box17149_4_gram13_run0_eq

private def box17149_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram13_run0 0 0 5 6 (183155380871439) false).map Grid.toRows)
private def box17149_4_gram13_left : Option (Grid 12) := box17149_4_gram13_leftRows.map Grid.ofRows
private theorem box17149_4_gram13_left_eq : splitChild? row17149Orientation.signs box17149_4_gram13_run0 0 0 5 6 (183155380871439) false = box17149_4_gram13_left := by decide +kernel

private def box17149_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram13_run0 0 0 5 6 (183155380871439) true).map Grid.toRows)
private def box17149_4_gram13_right : Option (Grid 12) := box17149_4_gram13_rightRows.map Grid.ofRows
private theorem box17149_4_gram13_right_eq : splitChild? row17149Orientation.signs box17149_4_gram13_run0 0 0 5 6 (183155380871439) true = box17149_4_gram13_right := by decide +kernel

private def box17149_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram13_left.bind (run row17149Orientation.signs 32 0x731071a55174514270424031214071307310431051a974a5715470544072a56275427342514250424031214071204310321051a974a571b4a2547054a562405275425142504240314310509674a5b754a254a56260524052a29650969265))).map Grid.toRows)
private def box17149_4_gram14_run0 : Option (Grid 12) := box17149_4_gram14_run0Rows.map Grid.ofRows
private theorem box17149_4_gram14_run0_eq : (box17149_4_gram13_left.bind (run row17149Orientation.signs 32 0x731071a55174514270424031214071307310431051a974a5715470544072a56275427342514250424031214071204310321051a974a571b4a2547054a562405275425142504240314310509674a5b754a254a56260524052a29650969265)) = box17149_4_gram14_run0 := by decide +kernel

private def box17149_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram14_run0.bind (run row17149Orientation.signs 15 0x731071a55174514270424031214071307310431051a974a5715470544072))).map Grid.toRows)
private def box17149_4_gram14_run32 : Option (Grid 12) := box17149_4_gram14_run32Rows.map Grid.ofRows
private theorem box17149_4_gram14_run32_eq : (box17149_4_gram14_run0.bind (run row17149Orientation.signs 15 0x731071a55174514270424031214071307310431051a974a5715470544072)) = box17149_4_gram14_run32 := by decide +kernel

private theorem box17149_4_gram14_run : box17149_4_gram13_left.bind (run row17149Orientation.signs 47 0x731071a55174514270424031214071307310431051a974a5715470544072a56275427342514250424031214071204310321051a974a571b4a2547054a562405275425142504240314310509674a5b754a254a56260524052a29650969265) = box17149_4_gram14_run32 :=
  run_from_eq row17149Orientation.signs 32 15 0x731071a55174514270424031214071307310431051a974a5715470544072a56275427342514250424031214071204310321051a974a571b4a2547054a562405275425142504240314310509674a5b754a254a56260524052a29650969265 box17149_4_gram14_run0_eq (box17149_4_gram14_run32_eq)

def box17149_4_gram14 : Tree 12 := .close 47 0x731071a55174514270424031214071307310431051a974a5715470544072a56275427342514250424031214071204310321051a974a571b4a2547054a562405275425142504240314310509674a5b754a254a56260524052a29650969265
private theorem box17149_4_gram14_checked : box17149_4_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box17149_4_gram14_run (by decide +kernel)

private def box17149_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram13_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_4_gram15_run0 : Option (Grid 12) := box17149_4_gram15_run0Rows.map Grid.ofRows
private theorem box17149_4_gram15_run0_eq : (box17149_4_gram13_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_4_gram15_run0 := by decide +kernel

private theorem box17149_4_gram15_run : box17149_4_gram13_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_4_gram15_run0 :=
  box17149_4_gram15_run0_eq

def box17149_4_gram15 : Tree 12 := .close 1 0x6054
private theorem box17149_4_gram15_checked : box17149_4_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box17149_4_gram15_run (by decide +kernel)

def box17149_4_gram13 : Tree 12 := .split 1 0xa564 5 6 (183155380871439) box17149_4_gram14 box17149_4_gram15
private theorem box17149_4_gram13_checked : box17149_4_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box17149_4_gram13_run box17149_4_gram13_left_eq box17149_4_gram13_right_eq box17149_4_gram14_checked box17149_4_gram15_checked

private def box17149_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram12_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_4_gram16_run0 : Option (Grid 12) := box17149_4_gram16_run0Rows.map Grid.ofRows
private theorem box17149_4_gram16_run0_eq : (box17149_4_gram12_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_4_gram16_run0 := by decide +kernel

private theorem box17149_4_gram16_run : box17149_4_gram12_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_4_gram16_run0 :=
  box17149_4_gram16_run0_eq

def box17149_4_gram16 : Tree 12 := .close 1 0x6054
private theorem box17149_4_gram16_checked : box17149_4_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box17149_4_gram16_run (by decide +kernel)

def box17149_4_gram12 : Tree 12 := .split 0 0x0 4 5 (41371205271068) box17149_4_gram13 box17149_4_gram16
private theorem box17149_4_gram12_checked : box17149_4_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_4_gram12_run box17149_4_gram12_left_eq box17149_4_gram12_right_eq box17149_4_gram13_checked box17149_4_gram16_checked

def box17149_4_gram4 : Tree 12 := .split 0 0x0 5 6 (160675699069702) box17149_4_gram5 box17149_4_gram12
private theorem box17149_4_gram4_checked : box17149_4_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_4_gram4_run box17149_4_gram4_left_eq box17149_4_gram4_right_eq box17149_4_gram5_checked box17149_4_gram12_checked

private theorem box17149_4_gram17_run : box17149_4_gram3_right.bind (run row17149Orientation.signs 0 0x0) = box17149_4_gram3_right :=
  run_from_zero row17149Orientation.signs 0 box17149_4_gram3_right

private def box17149_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram3_right 0 0 5 6 (146467393508676) false).map Grid.toRows)
private def box17149_4_gram17_left : Option (Grid 12) := box17149_4_gram17_leftRows.map Grid.ofRows
private theorem box17149_4_gram17_left_eq : splitChild? row17149Orientation.signs box17149_4_gram3_right 0 0 5 6 (146467393508676) false = box17149_4_gram17_left := by decide +kernel

private def box17149_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram3_right 0 0 5 6 (146467393508676) true).map Grid.toRows)
private def box17149_4_gram17_right : Option (Grid 12) := box17149_4_gram17_rightRows.map Grid.ofRows
private theorem box17149_4_gram17_right_eq : splitChild? row17149Orientation.signs box17149_4_gram3_right 0 0 5 6 (146467393508676) true = box17149_4_gram17_right := by decide +kernel

private def box17149_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram17_left.bind (run row17149Orientation.signs 5 0x97625096926550627652))).map Grid.toRows)
private def box17149_4_gram18_run0 : Option (Grid 12) := box17149_4_gram18_run0Rows.map Grid.ofRows
private theorem box17149_4_gram18_run0_eq : (box17149_4_gram17_left.bind (run row17149Orientation.signs 5 0x97625096926550627652)) = box17149_4_gram18_run0 := by decide +kernel

private theorem box17149_4_gram18_run : box17149_4_gram17_left.bind (run row17149Orientation.signs 5 0x97625096926550627652) = box17149_4_gram18_run0 :=
  box17149_4_gram18_run0_eq

private def box17149_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram18_run0 0 0 4 5 (88303735957384) false).map Grid.toRows)
private def box17149_4_gram18_left : Option (Grid 12) := box17149_4_gram18_leftRows.map Grid.ofRows
private theorem box17149_4_gram18_left_eq : splitChild? row17149Orientation.signs box17149_4_gram18_run0 0 0 4 5 (88303735957384) false = box17149_4_gram18_left := by decide +kernel

private def box17149_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram18_run0 0 0 4 5 (88303735957384) true).map Grid.toRows)
private def box17149_4_gram18_right : Option (Grid 12) := box17149_4_gram18_rightRows.map Grid.ofRows
private theorem box17149_4_gram18_right_eq : splitChild? row17149Orientation.signs box17149_4_gram18_run0 0 0 4 5 (88303735957384) true = box17149_4_gram18_right := by decide +kernel

private def box17149_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram18_left.bind (run row17149Orientation.signs 6 0x76a474a676a474a676a474a6))).map Grid.toRows)
private def box17149_4_gram19_run0 : Option (Grid 12) := box17149_4_gram19_run0Rows.map Grid.ofRows
private theorem box17149_4_gram19_run0_eq : (box17149_4_gram18_left.bind (run row17149Orientation.signs 6 0x76a474a676a474a676a474a6)) = box17149_4_gram19_run0 := by decide +kernel

private theorem box17149_4_gram19_run : box17149_4_gram18_left.bind (run row17149Orientation.signs 6 0x76a474a676a474a676a474a6) = box17149_4_gram19_run0 :=
  box17149_4_gram19_run0_eq

private def box17149_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram19_run0 0 0 5 6 (131091864487452) false).map Grid.toRows)
private def box17149_4_gram19_left : Option (Grid 12) := box17149_4_gram19_leftRows.map Grid.ofRows
private theorem box17149_4_gram19_left_eq : splitChild? row17149Orientation.signs box17149_4_gram19_run0 0 0 5 6 (131091864487452) false = box17149_4_gram19_left := by decide +kernel

private def box17149_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_4_gram19_run0 0 0 5 6 (131091864487452) true).map Grid.toRows)
private def box17149_4_gram19_right : Option (Grid 12) := box17149_4_gram19_rightRows.map Grid.ofRows
private theorem box17149_4_gram19_right_eq : splitChild? row17149Orientation.signs box17149_4_gram19_run0 0 0 5 6 (131091864487452) true = box17149_4_gram19_right := by decide +kernel

private def box17149_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram19_left.bind (run row17149Orientation.signs 32 0x43707340431074a676a44072704240317420431074a676a47054407273424031431074a676a440724031431074a6706576a44072329074a650969265706550627652))).map Grid.toRows)
private def box17149_4_gram20_run0 : Option (Grid 12) := box17149_4_gram20_run0Rows.map Grid.ofRows
private theorem box17149_4_gram20_run0_eq : (box17149_4_gram19_left.bind (run row17149Orientation.signs 32 0x43707340431074a676a44072704240317420431074a676a47054407273424031431074a676a440724031431074a6706576a44072329074a650969265706550627652)) = box17149_4_gram20_run0 := by decide +kernel

private def box17149_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram20_run0.bind (run row17149Orientation.signs 1 0x4370))).map Grid.toRows)
private def box17149_4_gram20_run32 : Option (Grid 12) := box17149_4_gram20_run32Rows.map Grid.ofRows
private theorem box17149_4_gram20_run32_eq : (box17149_4_gram20_run0.bind (run row17149Orientation.signs 1 0x4370)) = box17149_4_gram20_run32 := by decide +kernel

private theorem box17149_4_gram20_run : box17149_4_gram19_left.bind (run row17149Orientation.signs 33 0x43707340431074a676a44072704240317420431074a676a47054407273424031431074a676a440724031431074a6706576a44072329074a650969265706550627652) = box17149_4_gram20_run32 :=
  run_from_eq row17149Orientation.signs 32 1 0x43707340431074a676a44072704240317420431074a676a47054407273424031431074a676a440724031431074a6706576a44072329074a650969265706550627652 box17149_4_gram20_run0_eq (box17149_4_gram20_run32_eq)

def box17149_4_gram20 : Tree 12 := .close 33 0x43707340431074a676a44072704240317420431074a676a47054407273424031431074a676a440724031431074a6706576a44072329074a650969265706550627652
private theorem box17149_4_gram20_checked : box17149_4_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box17149_4_gram20_run (by decide +kernel)

private def box17149_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram19_right.bind (run row17149Orientation.signs 32 0x90a7a06497439043a07240726052974273424031946043103210507676a4705440724031431074a570544072a56274a5a294a562402142965096a295946592657065a564))).map Grid.toRows)
private def box17149_4_gram21_run0 : Option (Grid 12) := box17149_4_gram21_run0Rows.map Grid.ofRows
private theorem box17149_4_gram21_run0_eq : (box17149_4_gram19_right.bind (run row17149Orientation.signs 32 0x90a7a06497439043a07240726052974273424031946043103210507676a4705440724031431074a570544072a56274a5a294a562402142965096a295946592657065a564)) = box17149_4_gram21_run0 := by decide +kernel

private def box17149_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram21_run0.bind (run row17149Orientation.signs 2 0x90a7a064))).map Grid.toRows)
private def box17149_4_gram21_run32 : Option (Grid 12) := box17149_4_gram21_run32Rows.map Grid.ofRows
private theorem box17149_4_gram21_run32_eq : (box17149_4_gram21_run0.bind (run row17149Orientation.signs 2 0x90a7a064)) = box17149_4_gram21_run32 := by decide +kernel

private theorem box17149_4_gram21_run : box17149_4_gram19_right.bind (run row17149Orientation.signs 34 0x90a7a06497439043a07240726052974273424031946043103210507676a4705440724031431074a570544072a56274a5a294a562402142965096a295946592657065a564) = box17149_4_gram21_run32 :=
  run_from_eq row17149Orientation.signs 32 2 0x90a7a06497439043a07240726052974273424031946043103210507676a4705440724031431074a570544072a56274a5a294a562402142965096a295946592657065a564 box17149_4_gram21_run0_eq (box17149_4_gram21_run32_eq)

def box17149_4_gram21 : Tree 12 := .close 34 0x90a7a06497439043a07240726052974273424031946043103210507676a4705440724031431074a570544072a56274a5a294a562402142965096a295946592657065a564
private theorem box17149_4_gram21_checked : box17149_4_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box17149_4_gram21_run (by decide +kernel)

def box17149_4_gram19 : Tree 12 := .split 6 0x76a474a676a474a676a474a6 5 6 (131091864487452) box17149_4_gram20 box17149_4_gram21
private theorem box17149_4_gram19_checked : box17149_4_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box17149_4_gram19_run box17149_4_gram19_left_eq box17149_4_gram19_right_eq box17149_4_gram20_checked box17149_4_gram21_checked

private def box17149_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram18_right.bind (run row17149Orientation.signs 32 0x731070a973b890a7a09771a5a094b754b3549743407273424031946071204310321051a970544072a562403191a02140431074a571a4a294a0947054a0724072a562403194604310507697a574a576a4a29470944072a56240219460214097a574a5706576a4a294a56274a5a2959465a56453425142))).map Grid.toRows)
private def box17149_4_gram22_run0 : Option (Grid 12) := box17149_4_gram22_run0Rows.map Grid.ofRows
private theorem box17149_4_gram22_run0_eq : (box17149_4_gram18_right.bind (run row17149Orientation.signs 32 0x731070a973b890a7a09771a5a094b754b3549743407273424031946071204310321051a970544072a562403191a02140431074a571a4a294a0947054a0724072a562403194604310507697a574a576a4a29470944072a56240219460214097a574a5706576a4a294a56274a5a2959465a56453425142)) = box17149_4_gram22_run0 := by decide +kernel

private def box17149_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram22_run0.bind (run row17149Orientation.signs 27 0x731070a973b890a7a09771a5a094b754b3549743407273424031946071204310321051a970544072a562403191a02140431074a571a4))).map Grid.toRows)
private def box17149_4_gram22_run32 : Option (Grid 12) := box17149_4_gram22_run32Rows.map Grid.ofRows
private theorem box17149_4_gram22_run32_eq : (box17149_4_gram22_run0.bind (run row17149Orientation.signs 27 0x731070a973b890a7a09771a5a094b754b3549743407273424031946071204310321051a970544072a562403191a02140431074a571a4)) = box17149_4_gram22_run32 := by decide +kernel

private theorem box17149_4_gram22_run : box17149_4_gram18_right.bind (run row17149Orientation.signs 59 0x731070a973b890a7a09771a5a094b754b3549743407273424031946071204310321051a970544072a562403191a02140431074a571a4a294a0947054a0724072a562403194604310507697a574a576a4a29470944072a56240219460214097a574a5706576a4a294a56274a5a2959465a56453425142) = box17149_4_gram22_run32 :=
  run_from_eq row17149Orientation.signs 32 27 0x731070a973b890a7a09771a5a094b754b3549743407273424031946071204310321051a970544072a562403191a02140431074a571a4a294a0947054a0724072a562403194604310507697a574a576a4a29470944072a56240219460214097a574a5706576a4a294a56274a5a2959465a56453425142 box17149_4_gram22_run0_eq (box17149_4_gram22_run32_eq)

def box17149_4_gram22 : Tree 12 := .close 59 0x731070a973b890a7a09771a5a094b754b3549743407273424031946071204310321051a970544072a562403191a02140431074a571a4a294a0947054a0724072a562403194604310507697a574a576a4a29470944072a56240219460214097a574a5706576a4a294a56274a5a2959465a56453425142
private theorem box17149_4_gram22_checked : box17149_4_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box17149_4_gram22_run (by decide +kernel)

def box17149_4_gram18 : Tree 12 := .split 5 0x97625096926550627652 4 5 (88303735957384) box17149_4_gram19 box17149_4_gram22
private theorem box17149_4_gram18_checked : box17149_4_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box17149_4_gram18_run box17149_4_gram18_left_eq box17149_4_gram18_right_eq box17149_4_gram19_checked box17149_4_gram22_checked

private def box17149_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram17_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_4_gram23_run0 : Option (Grid 12) := box17149_4_gram23_run0Rows.map Grid.ofRows
private theorem box17149_4_gram23_run0_eq : (box17149_4_gram17_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_4_gram23_run0 := by decide +kernel

private theorem box17149_4_gram23_run : box17149_4_gram17_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_4_gram23_run0 :=
  box17149_4_gram23_run0_eq

def box17149_4_gram23 : Tree 12 := .close 1 0x6054
private theorem box17149_4_gram23_checked : box17149_4_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_4_gram23_run (by decide +kernel)

def box17149_4_gram17 : Tree 12 := .split 0 0x0 5 6 (146467393508676) box17149_4_gram18 box17149_4_gram23
private theorem box17149_4_gram17_checked : box17149_4_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_4_gram17_run box17149_4_gram17_left_eq box17149_4_gram17_right_eq box17149_4_gram18_checked box17149_4_gram23_checked

def box17149_4_gram3 : Tree 12 := .split 0 0x0 4 5 (64837470614226) box17149_4_gram4 box17149_4_gram17
private theorem box17149_4_gram3_checked : box17149_4_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_4_gram3_run box17149_4_gram3_left_eq box17149_4_gram3_right_eq box17149_4_gram4_checked box17149_4_gram17_checked

def box17149_4_gram1 : Tree 12 := .split 2 0x74a676a4 5 6 (115716335466228) box17149_4_gram2 box17149_4_gram3
private theorem box17149_4_gram1_checked : box17149_4_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_4_gram1_run box17149_4_gram1_left_eq box17149_4_gram1_right_eq box17149_4_gram2_checked box17149_4_gram3_checked

private def box17149_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_4_gram0_right.bind (run row17149Orientation.signs 15 0x3041407274a6706576a476426542659074a6509642b576a4765265425042))).map Grid.toRows)
private def box17149_4_gram24_run0 : Option (Grid 12) := box17149_4_gram24_run0Rows.map Grid.ofRows
private theorem box17149_4_gram24_run0_eq : (box17149_4_gram0_right.bind (run row17149Orientation.signs 15 0x3041407274a6706576a476426542659074a6509642b576a4765265425042)) = box17149_4_gram24_run0 := by decide +kernel

private theorem box17149_4_gram24_run : box17149_4_gram0_right.bind (run row17149Orientation.signs 15 0x3041407274a6706576a476426542659074a6509642b576a4765265425042) = box17149_4_gram24_run0 :=
  box17149_4_gram24_run0_eq

def box17149_4_gram24 : Tree 12 := .close 15 0x3041407274a6706576a476426542659074a6509642b576a4765265425042
private theorem box17149_4_gram24_checked : box17149_4_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box17149_4_gram24_run (by decide +kernel)

def box17149_4_gram0 : Tree 12 := .split 10 0x74a676a474a676a474a676a474a6764240212140 4 5 (111770001300543) box17149_4_gram1 box17149_4_gram24
private theorem box17149_4_gram0_checked : box17149_4_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_4_start = true :=
  Tree.checkToFrom_split_eq box17149_4_gram0_run box17149_4_gram0_left_eq box17149_4_gram0_right_eq box17149_4_gram1_checked box17149_4_gram24_checked

def box17149_4 : CoherenceTree 12 := .box box17149_4_gram0

theorem box17149_4_checked : box17149_4.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box17149_4_gram0)
    box17149_4_start_eq box17149_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
