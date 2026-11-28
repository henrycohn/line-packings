module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17149_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box17149_3_start : Option (Grid 12) := box17149_3_startRows.map Grid.ofRows
private theorem box17149_3_start_eq : (some (angleStart row17149Pattern row17149Cuts (204896190859312, 205265626766245))) = box17149_3_start := by decide +kernel

private def box17149_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_start.bind (run row17149Orientation.signs 7 0x74a676a44021214074a6a0967642))).map Grid.toRows)
private def box17149_3_gram0_run0 : Option (Grid 12) := box17149_3_gram0_run0Rows.map Grid.ofRows
private theorem box17149_3_gram0_run0_eq : (box17149_3_start.bind (run row17149Orientation.signs 7 0x74a676a44021214074a6a0967642)) = box17149_3_gram0_run0 := by decide +kernel

private theorem box17149_3_gram0_run : box17149_3_start.bind (run row17149Orientation.signs 7 0x74a676a44021214074a6a0967642) = box17149_3_gram0_run0 :=
  box17149_3_gram0_run0_eq

private def box17149_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram0_run0 0 0 4 5 (111046945961443) false).map Grid.toRows)
private def box17149_3_gram0_left : Option (Grid 12) := box17149_3_gram0_leftRows.map Grid.ofRows
private theorem box17149_3_gram0_left_eq : splitChild? row17149Orientation.signs box17149_3_gram0_run0 0 0 4 5 (111046945961443) false = box17149_3_gram0_left := by decide +kernel

private def box17149_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram0_run0 0 0 4 5 (111046945961443) true).map Grid.toRows)
private def box17149_3_gram0_right : Option (Grid 12) := box17149_3_gram0_rightRows.map Grid.ofRows
private theorem box17149_3_gram0_right_eq : splitChild? row17149Orientation.signs box17149_3_gram0_run0 0 0 4 5 (111046945961443) true = box17149_3_gram0_right := by decide +kernel

private def box17149_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram0_left.bind (run row17149Orientation.signs 12 0x74a676a474a676a474a676a474a676a474a676a474a676a4))).map Grid.toRows)
private def box17149_3_gram1_run0 : Option (Grid 12) := box17149_3_gram1_run0Rows.map Grid.ofRows
private theorem box17149_3_gram1_run0_eq : (box17149_3_gram0_left.bind (run row17149Orientation.signs 12 0x74a676a474a676a474a676a474a676a474a676a474a676a4)) = box17149_3_gram1_run0 := by decide +kernel

private theorem box17149_3_gram1_run : box17149_3_gram0_left.bind (run row17149Orientation.signs 12 0x74a676a474a676a474a676a474a676a474a676a474a676a4) = box17149_3_gram1_run0 :=
  box17149_3_gram1_run0_eq

private def box17149_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram1_run0 0 0 5 6 (114564960772116) false).map Grid.toRows)
private def box17149_3_gram1_left : Option (Grid 12) := box17149_3_gram1_leftRows.map Grid.ofRows
private theorem box17149_3_gram1_left_eq : splitChild? row17149Orientation.signs box17149_3_gram1_run0 0 0 5 6 (114564960772116) false = box17149_3_gram1_left := by decide +kernel

private def box17149_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram1_run0 0 0 5 6 (114564960772116) true).map Grid.toRows)
private def box17149_3_gram1_right : Option (Grid 12) := box17149_3_gram1_rightRows.map Grid.ofRows
private theorem box17149_3_gram1_right_eq : splitChild? row17149Orientation.signs box17149_3_gram1_run0 0 0 5 6 (114564960772116) true = box17149_3_gram1_right := by decide +kernel

private def box17149_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram1_left.bind (run row17149Orientation.signs 32 0xa310a097a387a874a06484739743904360724072976273427042a34140319460324094307420431074a676a432744072734240313290431074a69265706576a4407274a65096706576a450627652))).map Grid.toRows)
private def box17149_3_gram2_run0 : Option (Grid 12) := box17149_3_gram2_run0Rows.map Grid.ofRows
private theorem box17149_3_gram2_run0_eq : (box17149_3_gram1_left.bind (run row17149Orientation.signs 32 0xa310a097a387a874a06484739743904360724072976273427042a34140319460324094307420431074a676a432744072734240313290431074a69265706576a4407274a65096706576a450627652)) = box17149_3_gram2_run0 := by decide +kernel

private def box17149_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram2_run0.bind (run row17149Orientation.signs 7 0xa310a097a387a874a06484739743))).map Grid.toRows)
private def box17149_3_gram2_run32 : Option (Grid 12) := box17149_3_gram2_run32Rows.map Grid.ofRows
private theorem box17149_3_gram2_run32_eq : (box17149_3_gram2_run0.bind (run row17149Orientation.signs 7 0xa310a097a387a874a06484739743)) = box17149_3_gram2_run32 := by decide +kernel

private theorem box17149_3_gram2_run : box17149_3_gram1_left.bind (run row17149Orientation.signs 39 0xa310a097a387a874a06484739743904360724072976273427042a34140319460324094307420431074a676a432744072734240313290431074a69265706576a4407274a65096706576a450627652) = box17149_3_gram2_run32 :=
  run_from_eq row17149Orientation.signs 32 7 0xa310a097a387a874a06484739743904360724072976273427042a34140319460324094307420431074a676a432744072734240313290431074a69265706576a4407274a65096706576a450627652 box17149_3_gram2_run0_eq (box17149_3_gram2_run32_eq)

def box17149_3_gram2 : Tree 12 := .close 39 0xa310a097a387a874a06484739743904360724072976273427042a34140319460324094307420431074a676a432744072734240313290431074a69265706576a4407274a65096706576a450627652
private theorem box17149_3_gram2_checked : box17149_3_gram2.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box17149_3_gram2_run (by decide +kernel)

private theorem box17149_3_gram3_run : box17149_3_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_3_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_3_gram1_right

private def box17149_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram1_right 0 0 4 5 (63937605559042) false).map Grid.toRows)
private def box17149_3_gram3_left : Option (Grid 12) := box17149_3_gram3_leftRows.map Grid.ofRows
private theorem box17149_3_gram3_left_eq : splitChild? row17149Orientation.signs box17149_3_gram1_right 0 0 4 5 (63937605559042) false = box17149_3_gram3_left := by decide +kernel

private def box17149_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram1_right 0 0 4 5 (63937605559042) true).map Grid.toRows)
private def box17149_3_gram3_right : Option (Grid 12) := box17149_3_gram3_rightRows.map Grid.ofRows
private theorem box17149_3_gram3_right_eq : splitChild? row17149Orientation.signs box17149_3_gram1_right 0 0 4 5 (63937605559042) true = box17149_3_gram3_right := by decide +kernel

private theorem box17149_3_gram4_run : box17149_3_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_3_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_3_gram3_left

private def box17149_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram3_left 0 0 5 6 (159915293769180) false).map Grid.toRows)
private def box17149_3_gram4_left : Option (Grid 12) := box17149_3_gram4_leftRows.map Grid.ofRows
private theorem box17149_3_gram4_left_eq : splitChild? row17149Orientation.signs box17149_3_gram3_left 0 0 5 6 (159915293769180) false = box17149_3_gram4_left := by decide +kernel

private def box17149_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram3_left 0 0 5 6 (159915293769180) true).map Grid.toRows)
private def box17149_3_gram4_right : Option (Grid 12) := box17149_3_gram4_rightRows.map Grid.ofRows
private theorem box17149_3_gram4_right_eq : splitChild? row17149Orientation.signs box17149_3_gram3_left 0 0 5 6 (159915293769180) true = box17149_3_gram4_right := by decide +kernel

private def box17149_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram4_left.bind (run row17149Orientation.signs 1 0x9265))).map Grid.toRows)
private def box17149_3_gram5_run0 : Option (Grid 12) := box17149_3_gram5_run0Rows.map Grid.ofRows
private theorem box17149_3_gram5_run0_eq : (box17149_3_gram4_left.bind (run row17149Orientation.signs 1 0x9265)) = box17149_3_gram5_run0 := by decide +kernel

private theorem box17149_3_gram5_run : box17149_3_gram4_left.bind (run row17149Orientation.signs 1 0x9265) = box17149_3_gram5_run0 :=
  box17149_3_gram5_run0_eq

private def box17149_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram5_run0 0 0 4 5 (40382935357842) false).map Grid.toRows)
private def box17149_3_gram5_left : Option (Grid 12) := box17149_3_gram5_leftRows.map Grid.ofRows
private theorem box17149_3_gram5_left_eq : splitChild? row17149Orientation.signs box17149_3_gram5_run0 0 0 4 5 (40382935357842) false = box17149_3_gram5_left := by decide +kernel

private def box17149_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram5_run0 0 0 4 5 (40382935357842) true).map Grid.toRows)
private def box17149_3_gram5_right : Option (Grid 12) := box17149_3_gram5_rightRows.map Grid.ofRows
private theorem box17149_3_gram5_right_eq : splitChild? row17149Orientation.signs box17149_3_gram5_run0 0 0 4 5 (40382935357842) true = box17149_3_gram5_right := by decide +kernel

private theorem box17149_3_gram6_run : box17149_3_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_3_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_3_gram5_left

private def box17149_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram5_left 0 0 5 6 (137240127270648) false).map Grid.toRows)
private def box17149_3_gram6_left : Option (Grid 12) := box17149_3_gram6_leftRows.map Grid.ofRows
private theorem box17149_3_gram6_left_eq : splitChild? row17149Orientation.signs box17149_3_gram5_left 0 0 5 6 (137240127270648) false = box17149_3_gram6_left := by decide +kernel

private def box17149_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram5_left 0 0 5 6 (137240127270648) true).map Grid.toRows)
private def box17149_3_gram6_right : Option (Grid 12) := box17149_3_gram6_rightRows.map Grid.ofRows
private theorem box17149_3_gram6_right_eq : splitChild? row17149Orientation.signs box17149_3_gram5_left 0 0 5 6 (137240127270648) true = box17149_3_gram6_right := by decide +kernel

private def box17149_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram6_left.bind (run row17149Orientation.signs 32 0x40a6a076607576a45074a0647654a0547054407270526052754250424031431074a642964096947597659465746576a47654a562945274a6a296926597627652))).map Grid.toRows)
private def box17149_3_gram7_run0 : Option (Grid 12) := box17149_3_gram7_run0Rows.map Grid.ofRows
private theorem box17149_3_gram7_run0_eq : (box17149_3_gram6_left.bind (run row17149Orientation.signs 32 0x40a6a076607576a45074a0647654a0547054407270526052754250424031431074a642964096947597659465746576a47654a562945274a6a296926597627652)) = box17149_3_gram7_run0 := by decide +kernel

private theorem box17149_3_gram7_run : box17149_3_gram6_left.bind (run row17149Orientation.signs 32 0x40a6a076607576a45074a0647654a0547054407270526052754250424031431074a642964096947597659465746576a47654a562945274a6a296926597627652) = box17149_3_gram7_run0 :=
  box17149_3_gram7_run0_eq

def box17149_3_gram7 : Tree 12 := .close 32 0x40a6a076607576a45074a0647654a0547054407270526052754250424031431074a642964096947597659465746576a47654a562945274a6a296926597627652
private theorem box17149_3_gram7_checked : box17149_3_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box17149_3_gram7_run (by decide +kernel)

private def box17149_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram6_right.bind (run row17149Orientation.signs 32 0xa581a871a571713073107354715451427042403153402140713051204310509674a570544072a56260527542504240314310509674a5a2547054a562605240527542504240212140509674a5a254a56260524052a29650969265a564))).map Grid.toRows)
private def box17149_3_gram8_run0 : Option (Grid 12) := box17149_3_gram8_run0Rows.map Grid.ofRows
private theorem box17149_3_gram8_run0_eq : (box17149_3_gram6_right.bind (run row17149Orientation.signs 32 0xa581a871a571713073107354715451427042403153402140713051204310509674a570544072a56260527542504240314310509674a5a2547054a562605240527542504240212140509674a5a254a56260524052a29650969265a564)) = box17149_3_gram8_run0 := by decide +kernel

private def box17149_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram8_run0.bind (run row17149Orientation.signs 14 0xa581a871a57171307310735471545142704240315340214071305120))).map Grid.toRows)
private def box17149_3_gram8_run32 : Option (Grid 12) := box17149_3_gram8_run32Rows.map Grid.ofRows
private theorem box17149_3_gram8_run32_eq : (box17149_3_gram8_run0.bind (run row17149Orientation.signs 14 0xa581a871a57171307310735471545142704240315340214071305120)) = box17149_3_gram8_run32 := by decide +kernel

private theorem box17149_3_gram8_run : box17149_3_gram6_right.bind (run row17149Orientation.signs 46 0xa581a871a571713073107354715451427042403153402140713051204310509674a570544072a56260527542504240314310509674a5a2547054a562605240527542504240212140509674a5a254a56260524052a29650969265a564) = box17149_3_gram8_run32 :=
  run_from_eq row17149Orientation.signs 32 14 0xa581a871a571713073107354715451427042403153402140713051204310509674a570544072a56260527542504240314310509674a5a2547054a562605240527542504240212140509674a5a254a56260524052a29650969265a564 box17149_3_gram8_run0_eq (box17149_3_gram8_run32_eq)

def box17149_3_gram8 : Tree 12 := .close 46 0xa581a871a571713073107354715451427042403153402140713051204310509674a570544072a56260527542504240314310509674a5a2547054a562605240527542504240212140509674a5a254a56260524052a29650969265a564
private theorem box17149_3_gram8_checked : box17149_3_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box17149_3_gram8_run (by decide +kernel)

def box17149_3_gram6 : Tree 12 := .split 0 0x0 5 6 (137240127270648) box17149_3_gram7 box17149_3_gram8
private theorem box17149_3_gram6_checked : box17149_3_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_3_gram6_run box17149_3_gram6_left_eq box17149_3_gram6_right_eq box17149_3_gram7_checked box17149_3_gram8_checked

private theorem box17149_3_gram9_run : box17149_3_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_3_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_3_gram5_right

private def box17149_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram5_right 0 0 5 6 (137240127270648) false).map Grid.toRows)
private def box17149_3_gram9_left : Option (Grid 12) := box17149_3_gram9_leftRows.map Grid.ofRows
private theorem box17149_3_gram9_left_eq : splitChild? row17149Orientation.signs box17149_3_gram5_right 0 0 5 6 (137240127270648) false = box17149_3_gram9_left := by decide +kernel

private def box17149_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram5_right 0 0 5 6 (137240127270648) true).map Grid.toRows)
private def box17149_3_gram9_right : Option (Grid 12) := box17149_3_gram9_rightRows.map Grid.ofRows
private theorem box17149_3_gram9_right_eq : splitChild? row17149Orientation.signs box17149_3_gram5_right 0 0 5 6 (137240127270648) true = box17149_3_gram9_right := by decide +kernel

private def box17149_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram9_left.bind (run row17149Orientation.signs 32 0x421021a742a6a27676a440727130742070424031431074a676a4715470544072734251425042403121404310321074a676a471a47054407250424031431074a6706576a4407274a6706576a474a650967652))).map Grid.toRows)
private def box17149_3_gram10_run0 : Option (Grid 12) := box17149_3_gram10_run0Rows.map Grid.ofRows
private theorem box17149_3_gram10_run0_eq : (box17149_3_gram9_left.bind (run row17149Orientation.signs 32 0x421021a742a6a27676a440727130742070424031431074a676a4715470544072734251425042403121404310321074a676a471a47054407250424031431074a6706576a4407274a6706576a474a650967652)) = box17149_3_gram10_run0 := by decide +kernel

private def box17149_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram10_run0.bind (run row17149Orientation.signs 9 0x421021a742a6a27676a44072713074207042))).map Grid.toRows)
private def box17149_3_gram10_run32 : Option (Grid 12) := box17149_3_gram10_run32Rows.map Grid.ofRows
private theorem box17149_3_gram10_run32_eq : (box17149_3_gram10_run0.bind (run row17149Orientation.signs 9 0x421021a742a6a27676a44072713074207042)) = box17149_3_gram10_run32 := by decide +kernel

private theorem box17149_3_gram10_run : box17149_3_gram9_left.bind (run row17149Orientation.signs 41 0x421021a742a6a27676a440727130742070424031431074a676a4715470544072734251425042403121404310321074a676a471a47054407250424031431074a6706576a4407274a6706576a474a650967652) = box17149_3_gram10_run32 :=
  run_from_eq row17149Orientation.signs 32 9 0x421021a742a6a27676a440727130742070424031431074a676a4715470544072734251425042403121404310321074a676a471a47054407250424031431074a6706576a4407274a6706576a474a650967652 box17149_3_gram10_run0_eq (box17149_3_gram10_run32_eq)

def box17149_3_gram10 : Tree 12 := .close 41 0x421021a742a6a27676a440727130742070424031431074a676a4715470544072734251425042403121404310321074a676a471a47054407250424031431074a6706576a4407274a6706576a474a650967652
private theorem box17149_3_gram10_checked : box17149_3_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_3_gram10_run (by decide +kernel)

private def box17149_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram9_right.bind (run row17149Orientation.signs 32 0x7052504275a1a5714031a56051407130512043105096a064a0724072a5626052734251427042504240312140431032105096a29470544072605250424031946043105096705440726052509670546052509674a5a5626052a29650969265a564))).map Grid.toRows)
private def box17149_3_gram11_run0 : Option (Grid 12) := box17149_3_gram11_run0Rows.map Grid.ofRows
private theorem box17149_3_gram11_run0_eq : (box17149_3_gram9_right.bind (run row17149Orientation.signs 32 0x7052504275a1a5714031a56051407130512043105096a064a0724072a5626052734251427042504240312140431032105096a29470544072605250424031946043105096705440726052509670546052509674a5a5626052a29650969265a564)) = box17149_3_gram11_run0 := by decide +kernel

private def box17149_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram11_run0.bind (run row17149Orientation.signs 16 0x7052504275a1a5714031a56051407130512043105096a064a0724072a5626052))).map Grid.toRows)
private def box17149_3_gram11_run32 : Option (Grid 12) := box17149_3_gram11_run32Rows.map Grid.ofRows
private theorem box17149_3_gram11_run32_eq : (box17149_3_gram11_run0.bind (run row17149Orientation.signs 16 0x7052504275a1a5714031a56051407130512043105096a064a0724072a5626052)) = box17149_3_gram11_run32 := by decide +kernel

private theorem box17149_3_gram11_run : box17149_3_gram9_right.bind (run row17149Orientation.signs 48 0x7052504275a1a5714031a56051407130512043105096a064a0724072a5626052734251427042504240312140431032105096a29470544072605250424031946043105096705440726052509670546052509674a5a5626052a29650969265a564) = box17149_3_gram11_run32 :=
  run_from_eq row17149Orientation.signs 32 16 0x7052504275a1a5714031a56051407130512043105096a064a0724072a5626052734251427042504240312140431032105096a29470544072605250424031946043105096705440726052509670546052509674a5a5626052a29650969265a564 box17149_3_gram11_run0_eq (box17149_3_gram11_run32_eq)

def box17149_3_gram11 : Tree 12 := .close 48 0x7052504275a1a5714031a56051407130512043105096a064a0724072a5626052734251427042504240312140431032105096a29470544072605250424031946043105096705440726052509670546052509674a5a5626052a29650969265a564
private theorem box17149_3_gram11_checked : box17149_3_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box17149_3_gram11_run (by decide +kernel)

def box17149_3_gram9 : Tree 12 := .split 0 0x0 5 6 (137240127270648) box17149_3_gram10 box17149_3_gram11
private theorem box17149_3_gram9_checked : box17149_3_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_3_gram9_run box17149_3_gram9_left_eq box17149_3_gram9_right_eq box17149_3_gram10_checked box17149_3_gram11_checked

def box17149_3_gram5 : Tree 12 := .split 1 0x9265 4 5 (40382935357842) box17149_3_gram6 box17149_3_gram9
private theorem box17149_3_gram5_checked : box17149_3_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_3_gram5_run box17149_3_gram5_left_eq box17149_3_gram5_right_eq box17149_3_gram6_checked box17149_3_gram9_checked

private def box17149_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram4_right.bind (run row17149Orientation.signs 1 0x5096))).map Grid.toRows)
private def box17149_3_gram12_run0 : Option (Grid 12) := box17149_3_gram12_run0Rows.map Grid.ofRows
private theorem box17149_3_gram12_run0_eq : (box17149_3_gram4_right.bind (run row17149Orientation.signs 1 0x5096)) = box17149_3_gram12_run0 := by decide +kernel

private theorem box17149_3_gram12_run : box17149_3_gram4_right.bind (run row17149Orientation.signs 1 0x5096) = box17149_3_gram12_run0 :=
  box17149_3_gram12_run0_eq

private def box17149_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram12_run0 0 0 4 5 (40382935357842) false).map Grid.toRows)
private def box17149_3_gram12_left : Option (Grid 12) := box17149_3_gram12_leftRows.map Grid.ofRows
private theorem box17149_3_gram12_left_eq : splitChild? row17149Orientation.signs box17149_3_gram12_run0 0 0 4 5 (40382935357842) false = box17149_3_gram12_left := by decide +kernel

private def box17149_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram12_run0 0 0 4 5 (40382935357842) true).map Grid.toRows)
private def box17149_3_gram12_right : Option (Grid 12) := box17149_3_gram12_rightRows.map Grid.ofRows
private theorem box17149_3_gram12_right_eq : splitChild? row17149Orientation.signs box17149_3_gram12_run0 0 0 4 5 (40382935357842) true = box17149_3_gram12_right := by decide +kernel

private def box17149_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram12_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_3_gram13_run0 : Option (Grid 12) := box17149_3_gram13_run0Rows.map Grid.ofRows
private theorem box17149_3_gram13_run0_eq : (box17149_3_gram12_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_3_gram13_run0 := by decide +kernel

private theorem box17149_3_gram13_run : box17149_3_gram12_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_3_gram13_run0 :=
  box17149_3_gram13_run0_eq

private def box17149_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram13_run0 0 0 5 6 (182590460267712) false).map Grid.toRows)
private def box17149_3_gram13_left : Option (Grid 12) := box17149_3_gram13_leftRows.map Grid.ofRows
private theorem box17149_3_gram13_left_eq : splitChild? row17149Orientation.signs box17149_3_gram13_run0 0 0 5 6 (182590460267712) false = box17149_3_gram13_left := by decide +kernel

private def box17149_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram13_run0 0 0 5 6 (182590460267712) true).map Grid.toRows)
private def box17149_3_gram13_right : Option (Grid 12) := box17149_3_gram13_rightRows.map Grid.ofRows
private theorem box17149_3_gram13_right_eq : splitChild? row17149Orientation.signs box17149_3_gram13_run0 0 0 5 6 (182590460267712) true = box17149_3_gram13_right := by decide +kernel

private def box17149_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram13_left.bind (run row17149Orientation.signs 32 0x713073107354715451427042403153402140713051204310509674a57054a562605240527542504240314310509674a5a254a56260524052a296509692656052))).map Grid.toRows)
private def box17149_3_gram14_run0 : Option (Grid 12) := box17149_3_gram14_run0Rows.map Grid.ofRows
private theorem box17149_3_gram14_run0_eq : (box17149_3_gram13_left.bind (run row17149Orientation.signs 32 0x713073107354715451427042403153402140713051204310509674a57054a562605240527542504240314310509674a5a254a56260524052a296509692656052)) = box17149_3_gram14_run0 := by decide +kernel

private theorem box17149_3_gram14_run : box17149_3_gram13_left.bind (run row17149Orientation.signs 32 0x713073107354715451427042403153402140713051204310509674a57054a562605240527542504240314310509674a5a254a56260524052a296509692656052) = box17149_3_gram14_run0 :=
  box17149_3_gram14_run0_eq

def box17149_3_gram14 : Tree 12 := .close 32 0x713073107354715451427042403153402140713051204310509674a57054a562605240527542504240314310509674a5a254a56260524052a296509692656052
private theorem box17149_3_gram14_checked : box17149_3_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box17149_3_gram14_run (by decide +kernel)

private def box17149_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram13_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_3_gram15_run0 : Option (Grid 12) := box17149_3_gram15_run0Rows.map Grid.ofRows
private theorem box17149_3_gram15_run0_eq : (box17149_3_gram13_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_3_gram15_run0 := by decide +kernel

private theorem box17149_3_gram15_run : box17149_3_gram13_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_3_gram15_run0 :=
  box17149_3_gram15_run0_eq

def box17149_3_gram15 : Tree 12 := .close 1 0x6054
private theorem box17149_3_gram15_checked : box17149_3_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box17149_3_gram15_run (by decide +kernel)

def box17149_3_gram13 : Tree 12 := .split 1 0xa564 5 6 (182590460267712) box17149_3_gram14 box17149_3_gram15
private theorem box17149_3_gram13_checked : box17149_3_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box17149_3_gram13_run box17149_3_gram13_left_eq box17149_3_gram13_right_eq box17149_3_gram14_checked box17149_3_gram15_checked

private def box17149_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram12_right.bind (run row17149Orientation.signs 32 0xa654a5715140713051a9509671a54072605265427342514270425042403191a021404310321051a94296509674a594659265a5649143a072407260526542514250424031946043104296509674a59465a054705440726052654250424031431042969465926571a4a294a094a5647054407294626542402121404296509674a594659265a564705440726542402121404296509674a594659265a56470546542))).map Grid.toRows)
private def box17149_3_gram16_run0 : Option (Grid 12) := box17149_3_gram16_run0Rows.map Grid.ofRows
private theorem box17149_3_gram16_run0_eq : (box17149_3_gram12_right.bind (run row17149Orientation.signs 32 0xa654a5715140713051a9509671a54072605265427342514270425042403191a021404310321051a94296509674a594659265a5649143a072407260526542514250424031946043104296509674a59465a054705440726052654250424031431042969465926571a4a294a094a5647054407294626542402121404296509674a594659265a564705440726542402121404296509674a594659265a56470546542)) = box17149_3_gram16_run0 := by decide +kernel

private def box17149_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram16_run0.bind (run row17149Orientation.signs 32 0xa654a5715140713051a9509671a54072605265427342514270425042403191a021404310321051a94296509674a594659265a5649143a072407260526542514250424031946043104296509674a59465a0547054407260526542504240314310))).map Grid.toRows)
private def box17149_3_gram16_run32 : Option (Grid 12) := box17149_3_gram16_run32Rows.map Grid.ofRows
private theorem box17149_3_gram16_run32_eq : (box17149_3_gram16_run0.bind (run row17149Orientation.signs 32 0xa654a5715140713051a9509671a54072605265427342514270425042403191a021404310321051a94296509674a594659265a5649143a072407260526542514250424031946043104296509674a59465a0547054407260526542504240314310)) = box17149_3_gram16_run32 := by decide +kernel

private def box17149_3_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram16_run32.bind (run row17149Orientation.signs 16 0xa654a5715140713051a9509671a54072605265427342514270425042403191a0))).map Grid.toRows)
private def box17149_3_gram16_run64 : Option (Grid 12) := box17149_3_gram16_run64Rows.map Grid.ofRows
private theorem box17149_3_gram16_run64_eq : (box17149_3_gram16_run32.bind (run row17149Orientation.signs 16 0xa654a5715140713051a9509671a54072605265427342514270425042403191a0)) = box17149_3_gram16_run64 := by decide +kernel

private theorem box17149_3_gram16_run : box17149_3_gram12_right.bind (run row17149Orientation.signs 80 0xa654a5715140713051a9509671a54072605265427342514270425042403191a021404310321051a94296509674a594659265a5649143a072407260526542514250424031946043104296509674a59465a054705440726052654250424031431042969465926571a4a294a094a5647054407294626542402121404296509674a594659265a564705440726542402121404296509674a594659265a56470546542) = box17149_3_gram16_run64 :=
  run_from_eq row17149Orientation.signs 32 48 0xa654a5715140713051a9509671a54072605265427342514270425042403191a021404310321051a94296509674a594659265a5649143a072407260526542514250424031946043104296509674a59465a054705440726052654250424031431042969465926571a4a294a094a5647054407294626542402121404296509674a594659265a564705440726542402121404296509674a594659265a56470546542 box17149_3_gram16_run0_eq (run_from_eq row17149Orientation.signs 32 16 0xa654a5715140713051a9509671a54072605265427342514270425042403191a021404310321051a94296509674a594659265a5649143a072407260526542514250424031946043104296509674a59465a0547054407260526542504240314310 box17149_3_gram16_run32_eq (box17149_3_gram16_run64_eq))

def box17149_3_gram16 : Tree 12 := .close 80 0xa654a5715140713051a9509671a54072605265427342514270425042403191a021404310321051a94296509674a594659265a5649143a072407260526542514250424031946043104296509674a59465a054705440726052654250424031431042969465926571a4a294a094a5647054407294626542402121404296509674a594659265a564705440726542402121404296509674a594659265a56470546542
private theorem box17149_3_gram16_checked : box17149_3_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box17149_3_gram16_run (by decide +kernel)

def box17149_3_gram12 : Tree 12 := .split 1 0x5096 4 5 (40382935357842) box17149_3_gram13 box17149_3_gram16
private theorem box17149_3_gram12_checked : box17149_3_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_3_gram12_run box17149_3_gram12_left_eq box17149_3_gram12_right_eq box17149_3_gram13_checked box17149_3_gram16_checked

def box17149_3_gram4 : Tree 12 := .split 0 0x0 5 6 (159915293769180) box17149_3_gram5 box17149_3_gram12
private theorem box17149_3_gram4_checked : box17149_3_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_3_gram4_run box17149_3_gram4_left_eq box17149_3_gram4_right_eq box17149_3_gram5_checked box17149_3_gram12_checked

private theorem box17149_3_gram17_run : box17149_3_gram3_right.bind (run row17149Orientation.signs 0 0x0) = box17149_3_gram3_right :=
  run_from_zero row17149Orientation.signs 0 box17149_3_gram3_right

private def box17149_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram3_right 0 0 5 6 (146341637829459) false).map Grid.toRows)
private def box17149_3_gram17_left : Option (Grid 12) := box17149_3_gram17_leftRows.map Grid.ofRows
private theorem box17149_3_gram17_left_eq : splitChild? row17149Orientation.signs box17149_3_gram3_right 0 0 5 6 (146341637829459) false = box17149_3_gram17_left := by decide +kernel

private def box17149_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram3_right 0 0 5 6 (146341637829459) true).map Grid.toRows)
private def box17149_3_gram17_right : Option (Grid 12) := box17149_3_gram17_rightRows.map Grid.ofRows
private theorem box17149_3_gram17_right_eq : splitChild? row17149Orientation.signs box17149_3_gram3_right 0 0 5 6 (146341637829459) true = box17149_3_gram17_right := by decide +kernel

private def box17149_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram17_left.bind (run row17149Orientation.signs 3 0x509692657652))).map Grid.toRows)
private def box17149_3_gram18_run0 : Option (Grid 12) := box17149_3_gram18_run0Rows.map Grid.ofRows
private theorem box17149_3_gram18_run0_eq : (box17149_3_gram17_left.bind (run row17149Orientation.signs 3 0x509692657652)) = box17149_3_gram18_run0 := by decide +kernel

private theorem box17149_3_gram18_run : box17149_3_gram17_left.bind (run row17149Orientation.signs 3 0x509692657652) = box17149_3_gram18_run0 :=
  box17149_3_gram18_run0_eq

private def box17149_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram18_run0 0 0 4 5 (87492275760242) false).map Grid.toRows)
private def box17149_3_gram18_left : Option (Grid 12) := box17149_3_gram18_leftRows.map Grid.ofRows
private theorem box17149_3_gram18_left_eq : splitChild? row17149Orientation.signs box17149_3_gram18_run0 0 0 4 5 (87492275760242) false = box17149_3_gram18_left := by decide +kernel

private def box17149_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram18_run0 0 0 4 5 (87492275760242) true).map Grid.toRows)
private def box17149_3_gram18_right : Option (Grid 12) := box17149_3_gram18_rightRows.map Grid.ofRows
private theorem box17149_3_gram18_right_eq : splitChild? row17149Orientation.signs box17149_3_gram18_run0 0 0 4 5 (87492275760242) true = box17149_3_gram18_right := by decide +kernel

private def box17149_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram18_left.bind (run row17149Orientation.signs 6 0x76a474a676a474a676a474a6))).map Grid.toRows)
private def box17149_3_gram19_run0 : Option (Grid 12) := box17149_3_gram19_run0Rows.map Grid.ofRows
private theorem box17149_3_gram19_run0_eq : (box17149_3_gram18_left.bind (run row17149Orientation.signs 6 0x76a474a676a474a676a474a6)) = box17149_3_gram19_run0 := by decide +kernel

private theorem box17149_3_gram19_run : box17149_3_gram18_left.bind (run row17149Orientation.signs 6 0x76a474a676a474a676a474a6) = box17149_3_gram19_run0 :=
  box17149_3_gram19_run0_eq

private def box17149_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram19_run0 0 0 5 6 (130453299300787) false).map Grid.toRows)
private def box17149_3_gram19_left : Option (Grid 12) := box17149_3_gram19_leftRows.map Grid.ofRows
private theorem box17149_3_gram19_left_eq : splitChild? row17149Orientation.signs box17149_3_gram19_run0 0 0 5 6 (130453299300787) false = box17149_3_gram19_left := by decide +kernel

private def box17149_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_3_gram19_run0 0 0 5 6 (130453299300787) true).map Grid.toRows)
private def box17149_3_gram19_right : Option (Grid 12) := box17149_3_gram19_rightRows.map Grid.ofRows
private theorem box17149_3_gram19_right_eq : splitChild? row17149Orientation.signs box17149_3_gram19_run0 0 0 5 6 (130453299300787) true = box17149_3_gram19_right := by decide +kernel

private def box17149_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram19_left.bind (run row17149Orientation.signs 32 0x409774a69476976576a4974397427342704240317420431074a676a432744072734240319460431074a676a440724031431074a6706576a44072329074a6509694659265706550627652))).map Grid.toRows)
private def box17149_3_gram20_run0 : Option (Grid 12) := box17149_3_gram20_run0Rows.map Grid.ofRows
private theorem box17149_3_gram20_run0_eq : (box17149_3_gram19_left.bind (run row17149Orientation.signs 32 0x409774a69476976576a4974397427342704240317420431074a676a432744072734240319460431074a676a440724031431074a6706576a44072329074a6509694659265706550627652)) = box17149_3_gram20_run0 := by decide +kernel

private def box17149_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram20_run0.bind (run row17149Orientation.signs 5 0x409774a69476976576a4))).map Grid.toRows)
private def box17149_3_gram20_run32 : Option (Grid 12) := box17149_3_gram20_run32Rows.map Grid.ofRows
private theorem box17149_3_gram20_run32_eq : (box17149_3_gram20_run0.bind (run row17149Orientation.signs 5 0x409774a69476976576a4)) = box17149_3_gram20_run32 := by decide +kernel

private theorem box17149_3_gram20_run : box17149_3_gram19_left.bind (run row17149Orientation.signs 37 0x409774a69476976576a4974397427342704240317420431074a676a432744072734240319460431074a676a440724031431074a6706576a44072329074a6509694659265706550627652) = box17149_3_gram20_run32 :=
  run_from_eq row17149Orientation.signs 32 5 0x409774a69476976576a4974397427342704240317420431074a676a432744072734240319460431074a676a440724031431074a6706576a44072329074a6509694659265706550627652 box17149_3_gram20_run0_eq (box17149_3_gram20_run32_eq)

def box17149_3_gram20 : Tree 12 := .close 37 0x409774a69476976576a4974397427342704240317420431074a676a432744072734240319460431074a676a440724031431074a6706576a44072329074a6509694659265706550627652
private theorem box17149_3_gram20_checked : box17149_3_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box17149_3_gram20_run (by decide +kernel)

private def box17149_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram19_right.bind (run row17149Orientation.signs 32 0x7240743042307310431071a5327440725142704240312140431070544072734240314310321074a571a470544072a5624021214074a5a2947054a562946242965096a29594659265a564))).map Grid.toRows)
private def box17149_3_gram21_run0 : Option (Grid 12) := box17149_3_gram21_run0Rows.map Grid.ofRows
private theorem box17149_3_gram21_run0_eq : (box17149_3_gram19_right.bind (run row17149Orientation.signs 32 0x7240743042307310431071a5327440725142704240312140431070544072734240314310321074a571a470544072a5624021214074a5a2947054a562946242965096a29594659265a564)) = box17149_3_gram21_run0 := by decide +kernel

private def box17149_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram21_run0.bind (run row17149Orientation.signs 5 0x72407430423073104310))).map Grid.toRows)
private def box17149_3_gram21_run32 : Option (Grid 12) := box17149_3_gram21_run32Rows.map Grid.ofRows
private theorem box17149_3_gram21_run32_eq : (box17149_3_gram21_run0.bind (run row17149Orientation.signs 5 0x72407430423073104310)) = box17149_3_gram21_run32 := by decide +kernel

private theorem box17149_3_gram21_run : box17149_3_gram19_right.bind (run row17149Orientation.signs 37 0x7240743042307310431071a5327440725142704240312140431070544072734240314310321074a571a470544072a5624021214074a5a2947054a562946242965096a29594659265a564) = box17149_3_gram21_run32 :=
  run_from_eq row17149Orientation.signs 32 5 0x7240743042307310431071a5327440725142704240312140431070544072734240314310321074a571a470544072a5624021214074a5a2947054a562946242965096a29594659265a564 box17149_3_gram21_run0_eq (box17149_3_gram21_run32_eq)

def box17149_3_gram21 : Tree 12 := .close 37 0x7240743042307310431071a5327440725142704240312140431070544072734240314310321074a571a470544072a5624021214074a5a2947054a562946242965096a29594659265a564
private theorem box17149_3_gram21_checked : box17149_3_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box17149_3_gram21_run (by decide +kernel)

def box17149_3_gram19 : Tree 12 := .split 6 0x76a474a676a474a676a474a6 5 6 (130453299300787) box17149_3_gram20 box17149_3_gram21
private theorem box17149_3_gram19_checked : box17149_3_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box17149_3_gram19_run box17149_3_gram19_left_eq box17149_3_gram19_right_eq box17149_3_gram20_checked box17149_3_gram21_checked

private def box17149_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram18_right.bind (run row17149Orientation.signs 32 0x90767695976576a49743764273427042403194607420431073b83274b754b35470434072734240314310321074a570544072a562504240312140431074a5a29470544072a5625042403194604310706576a4a294407240219460214097a574a5706576a4a56274a5a294a562a2959465a5645342))).map Grid.toRows)
private def box17149_3_gram22_run0 : Option (Grid 12) := box17149_3_gram22_run0Rows.map Grid.ofRows
private theorem box17149_3_gram22_run0_eq : (box17149_3_gram18_right.bind (run row17149Orientation.signs 32 0x90767695976576a49743764273427042403194607420431073b83274b754b35470434072734240314310321074a570544072a562504240312140431074a5a29470544072a5625042403194604310706576a4a294407240219460214097a574a5706576a4a56274a5a294a562a2959465a5645342)) = box17149_3_gram22_run0 := by decide +kernel

private def box17149_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram22_run0.bind (run row17149Orientation.signs 26 0x90767695976576a49743764273427042403194607420431073b83274b754b35470434072734240314310321074a570544072a562))).map Grid.toRows)
private def box17149_3_gram22_run32 : Option (Grid 12) := box17149_3_gram22_run32Rows.map Grid.ofRows
private theorem box17149_3_gram22_run32_eq : (box17149_3_gram22_run0.bind (run row17149Orientation.signs 26 0x90767695976576a49743764273427042403194607420431073b83274b754b35470434072734240314310321074a570544072a562)) = box17149_3_gram22_run32 := by decide +kernel

private theorem box17149_3_gram22_run : box17149_3_gram18_right.bind (run row17149Orientation.signs 58 0x90767695976576a49743764273427042403194607420431073b83274b754b35470434072734240314310321074a570544072a562504240312140431074a5a29470544072a5625042403194604310706576a4a294407240219460214097a574a5706576a4a56274a5a294a562a2959465a5645342) = box17149_3_gram22_run32 :=
  run_from_eq row17149Orientation.signs 32 26 0x90767695976576a49743764273427042403194607420431073b83274b754b35470434072734240314310321074a570544072a562504240312140431074a5a29470544072a5625042403194604310706576a4a294407240219460214097a574a5706576a4a56274a5a294a562a2959465a5645342 box17149_3_gram22_run0_eq (box17149_3_gram22_run32_eq)

def box17149_3_gram22 : Tree 12 := .close 58 0x90767695976576a49743764273427042403194607420431073b83274b754b35470434072734240314310321074a570544072a562504240312140431074a5a29470544072a5625042403194604310706576a4a294407240219460214097a574a5706576a4a56274a5a294a562a2959465a5645342
private theorem box17149_3_gram22_checked : box17149_3_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box17149_3_gram22_run (by decide +kernel)

def box17149_3_gram18 : Tree 12 := .split 3 0x509692657652 4 5 (87492275760242) box17149_3_gram19 box17149_3_gram22
private theorem box17149_3_gram18_checked : box17149_3_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box17149_3_gram18_run box17149_3_gram18_left_eq box17149_3_gram18_right_eq box17149_3_gram19_checked box17149_3_gram22_checked

private def box17149_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram17_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_3_gram23_run0 : Option (Grid 12) := box17149_3_gram23_run0Rows.map Grid.ofRows
private theorem box17149_3_gram23_run0_eq : (box17149_3_gram17_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_3_gram23_run0 := by decide +kernel

private theorem box17149_3_gram23_run : box17149_3_gram17_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_3_gram23_run0 :=
  box17149_3_gram23_run0_eq

def box17149_3_gram23 : Tree 12 := .close 1 0x6054
private theorem box17149_3_gram23_checked : box17149_3_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_3_gram23_run (by decide +kernel)

def box17149_3_gram17 : Tree 12 := .split 0 0x0 5 6 (146341637829459) box17149_3_gram18 box17149_3_gram23
private theorem box17149_3_gram17_checked : box17149_3_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_3_gram17_run box17149_3_gram17_left_eq box17149_3_gram17_right_eq box17149_3_gram18_checked box17149_3_gram23_checked

def box17149_3_gram3 : Tree 12 := .split 0 0x0 4 5 (63937605559042) box17149_3_gram4 box17149_3_gram17
private theorem box17149_3_gram3_checked : box17149_3_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_3_gram3_run box17149_3_gram3_left_eq box17149_3_gram3_right_eq box17149_3_gram4_checked box17149_3_gram17_checked

def box17149_3_gram1 : Tree 12 := .split 12 0x74a676a474a676a474a676a474a676a474a676a474a676a4 5 6 (114564960772116) box17149_3_gram2 box17149_3_gram3
private theorem box17149_3_gram1_checked : box17149_3_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_3_gram1_run box17149_3_gram1_left_eq box17149_3_gram1_right_eq box17149_3_gram2_checked box17149_3_gram3_checked

private def box17149_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_3_gram0_right.bind (run row17149Orientation.signs 25 0x20a7a27676a4a0646072407270424031431074a6706576a4407274a6706576a4a2647642654274a6509642b576a476526542))).map Grid.toRows)
private def box17149_3_gram24_run0 : Option (Grid 12) := box17149_3_gram24_run0Rows.map Grid.ofRows
private theorem box17149_3_gram24_run0_eq : (box17149_3_gram0_right.bind (run row17149Orientation.signs 25 0x20a7a27676a4a0646072407270424031431074a6706576a4407274a6706576a4a2647642654274a6509642b576a476526542)) = box17149_3_gram24_run0 := by decide +kernel

private theorem box17149_3_gram24_run : box17149_3_gram0_right.bind (run row17149Orientation.signs 25 0x20a7a27676a4a0646072407270424031431074a6706576a4407274a6706576a4a2647642654274a6509642b576a476526542) = box17149_3_gram24_run0 :=
  box17149_3_gram24_run0_eq

def box17149_3_gram24 : Tree 12 := .close 25 0x20a7a27676a4a0646072407270424031431074a6706576a4407274a6706576a4a2647642654274a6509642b576a476526542
private theorem box17149_3_gram24_checked : box17149_3_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box17149_3_gram24_run (by decide +kernel)

def box17149_3_gram0 : Tree 12 := .split 7 0x74a676a44021214074a6a0967642 4 5 (111046945961443) box17149_3_gram1 box17149_3_gram24
private theorem box17149_3_gram0_checked : box17149_3_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_3_start = true :=
  Tree.checkToFrom_split_eq box17149_3_gram0_run box17149_3_gram0_left_eq box17149_3_gram0_right_eq box17149_3_gram1_checked box17149_3_gram24_checked

def box17149_3 : CoherenceTree 12 := .box box17149_3_gram0

theorem box17149_3_checked : box17149_3.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box17149_3_gram0)
    box17149_3_start_eq box17149_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
