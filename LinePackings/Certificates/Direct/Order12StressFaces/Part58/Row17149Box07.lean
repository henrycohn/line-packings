module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17149_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17149_7_start : Option (Grid 12) := box17149_7_startRows.map Grid.ofRows
private theorem box17149_7_start_eq : (some (angleStart row17149Pattern row17149Cuts (206373934487043, 206743370393976))) = box17149_7_start := by decide +kernel

private def box17149_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_start.bind (run row17149Orientation.signs 5 0x40212140402176426590))).map Grid.toRows)
private def box17149_7_gram0_run0 : Option (Grid 12) := box17149_7_gram0_run0Rows.map Grid.ofRows
private theorem box17149_7_gram0_run0_eq : (box17149_7_start.bind (run row17149Orientation.signs 5 0x40212140402176426590)) = box17149_7_gram0_run0 := by decide +kernel

private theorem box17149_7_gram0_run : box17149_7_start.bind (run row17149Orientation.signs 5 0x40212140402176426590) = box17149_7_gram0_run0 :=
  box17149_7_gram0_run0_eq

private def box17149_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram0_run0 0 0 4 5 (113944985933378) false).map Grid.toRows)
private def box17149_7_gram0_left : Option (Grid 12) := box17149_7_gram0_leftRows.map Grid.ofRows
private theorem box17149_7_gram0_left_eq : splitChild? row17149Orientation.signs box17149_7_gram0_run0 0 0 4 5 (113944985933378) false = box17149_7_gram0_left := by decide +kernel

private def box17149_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram0_run0 0 0 4 5 (113944985933378) true).map Grid.toRows)
private def box17149_7_gram0_right : Option (Grid 12) := box17149_7_gram0_rightRows.map Grid.ofRows
private theorem box17149_7_gram0_right_eq : splitChild? row17149Orientation.signs box17149_7_gram0_run0 0 0 4 5 (113944985933378) true = box17149_7_gram0_right := by decide +kernel

private def box17149_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram0_left.bind (run row17149Orientation.signs 19 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6))).map Grid.toRows)
private def box17149_7_gram1_run0 : Option (Grid 12) := box17149_7_gram1_run0Rows.map Grid.ofRows
private theorem box17149_7_gram1_run0_eq : (box17149_7_gram0_left.bind (run row17149Orientation.signs 19 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6)) = box17149_7_gram1_run0 := by decide +kernel

private theorem box17149_7_gram1_run : box17149_7_gram0_left.bind (run row17149Orientation.signs 19 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6) = box17149_7_gram1_run0 :=
  box17149_7_gram1_run0_eq

private def box17149_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram1_run0 0 0 5 6 (119337200496868) false).map Grid.toRows)
private def box17149_7_gram1_left : Option (Grid 12) := box17149_7_gram1_leftRows.map Grid.ofRows
private theorem box17149_7_gram1_left_eq : splitChild? row17149Orientation.signs box17149_7_gram1_run0 0 0 5 6 (119337200496868) false = box17149_7_gram1_left := by decide +kernel

private def box17149_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram1_run0 0 0 5 6 (119337200496868) true).map Grid.toRows)
private def box17149_7_gram1_right : Option (Grid 12) := box17149_7_gram1_rightRows.map Grid.ofRows
private theorem box17149_7_gram1_right_eq : splitChild? row17149Orientation.signs box17149_7_gram1_run0 0 0 5 6 (119337200496868) true = box17149_7_gram1_right := by decide +kernel

private def box17149_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram1_left.bind (run row17149Orientation.signs 32 0x43707340431074a676a44072704240317430431074a676a44072734270424031431074a6706576a4407240313290431074a69265706576a44072659074a65096706576a450627652))).map Grid.toRows)
private def box17149_7_gram2_run0 : Option (Grid 12) := box17149_7_gram2_run0Rows.map Grid.ofRows
private theorem box17149_7_gram2_run0_eq : (box17149_7_gram1_left.bind (run row17149Orientation.signs 32 0x43707340431074a676a44072704240317430431074a676a44072734270424031431074a6706576a4407240313290431074a69265706576a44072659074a65096706576a450627652)) = box17149_7_gram2_run0 := by decide +kernel

private def box17149_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram2_run0.bind (run row17149Orientation.signs 4 0x43707340431074a6))).map Grid.toRows)
private def box17149_7_gram2_run32 : Option (Grid 12) := box17149_7_gram2_run32Rows.map Grid.ofRows
private theorem box17149_7_gram2_run32_eq : (box17149_7_gram2_run0.bind (run row17149Orientation.signs 4 0x43707340431074a6)) = box17149_7_gram2_run32 := by decide +kernel

private theorem box17149_7_gram2_run : box17149_7_gram1_left.bind (run row17149Orientation.signs 36 0x43707340431074a676a44072704240317430431074a676a44072734270424031431074a6706576a4407240313290431074a69265706576a44072659074a65096706576a450627652) = box17149_7_gram2_run32 :=
  run_from_eq row17149Orientation.signs 32 4 0x43707340431074a676a44072704240317430431074a676a44072734270424031431074a6706576a4407240313290431074a69265706576a44072659074a65096706576a450627652 box17149_7_gram2_run0_eq (box17149_7_gram2_run32_eq)

def box17149_7_gram2 : Tree 12 := .close 36 0x43707340431074a676a44072704240317430431074a676a44072734270424031431074a6706576a4407240313290431074a69265706576a44072659074a65096706576a450627652
private theorem box17149_7_gram2_checked : box17149_7_gram2.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box17149_7_gram2_run (by decide +kernel)

private theorem box17149_7_gram3_run : box17149_7_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_7_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_7_gram1_right

private def box17149_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram1_right 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box17149_7_gram3_left : Option (Grid 12) := box17149_7_gram3_leftRows.map Grid.ofRows
private theorem box17149_7_gram3_left_eq : splitChild? row17149Orientation.signs box17149_7_gram1_right 0 0 4 5 (67545793703079) false = box17149_7_gram3_left := by decide +kernel

private def box17149_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram1_right 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box17149_7_gram3_right : Option (Grid 12) := box17149_7_gram3_rightRows.map Grid.ofRows
private theorem box17149_7_gram3_right_eq : splitChild? row17149Orientation.signs box17149_7_gram1_right 0 0 4 5 (67545793703079) true = box17149_7_gram3_right := by decide +kernel

private theorem box17149_7_gram4_run : box17149_7_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_7_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_7_gram3_left

private def box17149_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram3_left 0 0 5 6 (163040285445422) false).map Grid.toRows)
private def box17149_7_gram4_left : Option (Grid 12) := box17149_7_gram4_leftRows.map Grid.ofRows
private theorem box17149_7_gram4_left_eq : splitChild? row17149Orientation.signs box17149_7_gram3_left 0 0 5 6 (163040285445422) false = box17149_7_gram4_left := by decide +kernel

private def box17149_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram3_left 0 0 5 6 (163040285445422) true).map Grid.toRows)
private def box17149_7_gram4_right : Option (Grid 12) := box17149_7_gram4_rightRows.map Grid.ofRows
private theorem box17149_7_gram4_right_eq : splitChild? row17149Orientation.signs box17149_7_gram3_left 0 0 5 6 (163040285445422) true = box17149_7_gram4_right := by decide +kernel

private theorem box17149_7_gram5_run : box17149_7_gram4_left.bind (run row17149Orientation.signs 0 0x0) = box17149_7_gram4_left :=
  run_from_zero row17149Orientation.signs 0 box17149_7_gram4_left

private def box17149_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram4_left 0 0 4 5 (44346197587929) false).map Grid.toRows)
private def box17149_7_gram5_left : Option (Grid 12) := box17149_7_gram5_leftRows.map Grid.ofRows
private theorem box17149_7_gram5_left_eq : splitChild? row17149Orientation.signs box17149_7_gram4_left 0 0 4 5 (44346197587929) false = box17149_7_gram5_left := by decide +kernel

private def box17149_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram4_left 0 0 4 5 (44346197587929) true).map Grid.toRows)
private def box17149_7_gram5_right : Option (Grid 12) := box17149_7_gram5_rightRows.map Grid.ofRows
private theorem box17149_7_gram5_right_eq : splitChild? row17149Orientation.signs box17149_7_gram4_left 0 0 4 5 (44346197587929) true = box17149_7_gram5_right := by decide +kernel

private theorem box17149_7_gram6_run : box17149_7_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_7_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_7_gram5_left

private def box17149_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram5_left 0 0 5 6 (141188742971145) false).map Grid.toRows)
private def box17149_7_gram6_left : Option (Grid 12) := box17149_7_gram6_leftRows.map Grid.ofRows
private theorem box17149_7_gram6_left_eq : splitChild? row17149Orientation.signs box17149_7_gram5_left 0 0 5 6 (141188742971145) false = box17149_7_gram6_left := by decide +kernel

private def box17149_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram5_left 0 0 5 6 (141188742971145) true).map Grid.toRows)
private def box17149_7_gram6_right : Option (Grid 12) := box17149_7_gram6_rightRows.map Grid.ofRows
private theorem box17149_7_gram6_right_eq : splitChild? row17149Orientation.signs box17149_7_gram5_left 0 0 5 6 (141188742971145) true = box17149_7_gram6_right := by decide +kernel

private def box17149_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram6_left.bind (run row17149Orientation.signs 32 0x50646072507275627542704250424031431074a642a6a276507676a4765470544072756274a676a4765470544031431074a676a4407274a676a5706576a4a564a56274a6a2965096926550627652))).map Grid.toRows)
private def box17149_7_gram7_run0 : Option (Grid 12) := box17149_7_gram7_run0Rows.map Grid.ofRows
private theorem box17149_7_gram7_run0_eq : (box17149_7_gram6_left.bind (run row17149Orientation.signs 32 0x50646072507275627542704250424031431074a642a6a276507676a4765470544072756274a676a4765470544031431074a676a4407274a676a5706576a4a564a56274a6a2965096926550627652)) = box17149_7_gram7_run0 := by decide +kernel

private def box17149_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram7_run0.bind (run row17149Orientation.signs 7 0x5064607250727562754270425042))).map Grid.toRows)
private def box17149_7_gram7_run32 : Option (Grid 12) := box17149_7_gram7_run32Rows.map Grid.ofRows
private theorem box17149_7_gram7_run32_eq : (box17149_7_gram7_run0.bind (run row17149Orientation.signs 7 0x5064607250727562754270425042)) = box17149_7_gram7_run32 := by decide +kernel

private theorem box17149_7_gram7_run : box17149_7_gram6_left.bind (run row17149Orientation.signs 39 0x50646072507275627542704250424031431074a642a6a276507676a4765470544072756274a676a4765470544031431074a676a4407274a676a5706576a4a564a56274a6a2965096926550627652) = box17149_7_gram7_run32 :=
  run_from_eq row17149Orientation.signs 32 7 0x50646072507275627542704250424031431074a642a6a276507676a4765470544072756274a676a4765470544031431074a676a4407274a676a5706576a4a564a56274a6a2965096926550627652 box17149_7_gram7_run0_eq (box17149_7_gram7_run32_eq)

def box17149_7_gram7 : Tree 12 := .close 39 0x50646072507275627542704250424031431074a642a6a276507676a4765470544072756274a676a4765470544031431074a676a4407274a676a5706576a4a564a56274a6a2965096926550627652
private theorem box17149_7_gram7_checked : box17149_7_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box17149_7_gram7_run (by decide +kernel)

private def box17149_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram6_right.bind (run row17149Orientation.signs 32 0x76a476427420428774a5a5628432a28182714031214071304310327471544072734251427042403171304310321051a974a570549143407275425042403194602140431074a54072a56240314310a254705451425042403143104072a562754274a5a2547054a56274a5a254a562a29650969265a564))).map Grid.toRows)
private def box17149_7_gram8_run0 : Option (Grid 12) := box17149_7_gram8_run0Rows.map Grid.ofRows
private theorem box17149_7_gram8_run0_eq : (box17149_7_gram6_right.bind (run row17149Orientation.signs 32 0x76a476427420428774a5a5628432a28182714031214071304310327471544072734251427042403171304310321051a974a570549143407275425042403194602140431074a54072a56240314310a254705451425042403143104072a562754274a5a2547054a56274a5a254a562a29650969265a564)) = box17149_7_gram8_run0 := by decide +kernel

private def box17149_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram8_run0.bind (run row17149Orientation.signs 27 0x76a476427420428774a5a5628432a28182714031214071304310327471544072734251427042403171304310321051a974a570549143))).map Grid.toRows)
private def box17149_7_gram8_run32 : Option (Grid 12) := box17149_7_gram8_run32Rows.map Grid.ofRows
private theorem box17149_7_gram8_run32_eq : (box17149_7_gram8_run0.bind (run row17149Orientation.signs 27 0x76a476427420428774a5a5628432a28182714031214071304310327471544072734251427042403171304310321051a974a570549143)) = box17149_7_gram8_run32 := by decide +kernel

private theorem box17149_7_gram8_run : box17149_7_gram6_right.bind (run row17149Orientation.signs 59 0x76a476427420428774a5a5628432a28182714031214071304310327471544072734251427042403171304310321051a974a570549143407275425042403194602140431074a54072a56240314310a254705451425042403143104072a562754274a5a2547054a56274a5a254a562a29650969265a564) = box17149_7_gram8_run32 :=
  run_from_eq row17149Orientation.signs 32 27 0x76a476427420428774a5a5628432a28182714031214071304310327471544072734251427042403171304310321051a974a570549143407275425042403194602140431074a54072a56240314310a254705451425042403143104072a562754274a5a2547054a56274a5a254a562a29650969265a564 box17149_7_gram8_run0_eq (box17149_7_gram8_run32_eq)

def box17149_7_gram8 : Tree 12 := .close 59 0x76a476427420428774a5a5628432a28182714031214071304310327471544072734251427042403171304310321051a974a570549143407275425042403194602140431074a54072a56240314310a254705451425042403143104072a562754274a5a2547054a56274a5a254a562a29650969265a564
private theorem box17149_7_gram8_checked : box17149_7_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram8_run (by decide +kernel)

def box17149_7_gram6 : Tree 12 := .split 0 0x0 5 6 (141188742971145) box17149_7_gram7 box17149_7_gram8
private theorem box17149_7_gram6_checked : box17149_7_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_7_gram6_run box17149_7_gram6_left_eq box17149_7_gram6_right_eq box17149_7_gram7_checked box17149_7_gram8_checked

private theorem box17149_7_gram9_run : box17149_7_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_7_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_7_gram5_right

private def box17149_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram5_right 0 0 5 6 (141188742971145) false).map Grid.toRows)
private def box17149_7_gram9_left : Option (Grid 12) := box17149_7_gram9_leftRows.map Grid.ofRows
private theorem box17149_7_gram9_left_eq : splitChild? row17149Orientation.signs box17149_7_gram5_right 0 0 5 6 (141188742971145) false = box17149_7_gram9_left := by decide +kernel

private def box17149_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram5_right 0 0 5 6 (141188742971145) true).map Grid.toRows)
private def box17149_7_gram9_right : Option (Grid 12) := box17149_7_gram9_rightRows.map Grid.ofRows
private theorem box17149_7_gram9_right_eq : splitChild? row17149Orientation.signs box17149_7_gram5_right 0 0 5 6 (141188742971145) true = box17149_7_gram9_right := by decide +kernel

private def box17149_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram9_left.bind (run row17149Orientation.signs 5 0x74a671a4509650627652))).map Grid.toRows)
private def box17149_7_gram10_run0 : Option (Grid 12) := box17149_7_gram10_run0Rows.map Grid.ofRows
private theorem box17149_7_gram10_run0_eq : (box17149_7_gram9_left.bind (run row17149Orientation.signs 5 0x74a671a4509650627652)) = box17149_7_gram10_run0 := by decide +kernel

private theorem box17149_7_gram10_run : box17149_7_gram9_left.bind (run row17149Orientation.signs 5 0x74a671a4509650627652) = box17149_7_gram10_run0 :=
  box17149_7_gram10_run0_eq

private def box17149_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram10_run0 0 0 4 5 (55945995645504) false).map Grid.toRows)
private def box17149_7_gram10_left : Option (Grid 12) := box17149_7_gram10_leftRows.map Grid.ofRows
private theorem box17149_7_gram10_left_eq : splitChild? row17149Orientation.signs box17149_7_gram10_run0 0 0 4 5 (55945995645504) false = box17149_7_gram10_left := by decide +kernel

private def box17149_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram10_run0 0 0 4 5 (55945995645504) true).map Grid.toRows)
private def box17149_7_gram10_right : Option (Grid 12) := box17149_7_gram10_rightRows.map Grid.ofRows
private theorem box17149_7_gram10_right_eq : splitChild? row17149Orientation.signs box17149_7_gram10_run0 0 0 4 5 (55945995645504) true = box17149_7_gram10_right := by decide +kernel

private def box17149_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram10_left.bind (run row17149Orientation.signs 32 0x40724031431074a6a27676a440724031431074a676a44072705450424031431074a676a440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4))).map Grid.toRows)
private def box17149_7_gram11_run0 : Option (Grid 12) := box17149_7_gram11_run0Rows.map Grid.ofRows
private theorem box17149_7_gram11_run0_eq : (box17149_7_gram10_left.bind (run row17149Orientation.signs 32 0x40724031431074a6a27676a440724031431074a676a44072705450424031431074a676a440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4)) = box17149_7_gram11_run0 := by decide +kernel

private def box17149_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram11_run0.bind (run row17149Orientation.signs 18 0x40724031431074a6a27676a440724031431074a676a44072705450424031431074a676a4))).map Grid.toRows)
private def box17149_7_gram11_run32 : Option (Grid 12) := box17149_7_gram11_run32Rows.map Grid.ofRows
private theorem box17149_7_gram11_run32_eq : (box17149_7_gram11_run0.bind (run row17149Orientation.signs 18 0x40724031431074a6a27676a440724031431074a676a44072705450424031431074a676a4)) = box17149_7_gram11_run32 := by decide +kernel

private theorem box17149_7_gram11_run : box17149_7_gram10_left.bind (run row17149Orientation.signs 50 0x40724031431074a6a27676a440724031431074a676a44072705450424031431074a676a440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4) = box17149_7_gram11_run32 :=
  run_from_eq row17149Orientation.signs 32 18 0x40724031431074a6a27676a440724031431074a676a44072705450424031431074a676a440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4 box17149_7_gram11_run0_eq (box17149_7_gram11_run32_eq)

private def box17149_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram11_run32 0 0 5 6 (130262971734006) false).map Grid.toRows)
private def box17149_7_gram11_left : Option (Grid 12) := box17149_7_gram11_leftRows.map Grid.ofRows
private theorem box17149_7_gram11_left_eq : splitChild? row17149Orientation.signs box17149_7_gram11_run32 0 0 5 6 (130262971734006) false = box17149_7_gram11_left := by decide +kernel

private def box17149_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram11_run32 0 0 5 6 (130262971734006) true).map Grid.toRows)
private def box17149_7_gram11_right : Option (Grid 12) := box17149_7_gram11_rightRows.map Grid.ofRows
private theorem box17149_7_gram11_right_eq : splitChild? row17149Orientation.signs box17149_7_gram11_run32 0 0 5 6 (130262971734006) true = box17149_7_gram11_right := by decide +kernel

private def box17149_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram11_left.bind (run row17149Orientation.signs 11 0x746576a47654742074a676a54265a564a56240314310))).map Grid.toRows)
private def box17149_7_gram12_run0 : Option (Grid 12) := box17149_7_gram12_run0Rows.map Grid.ofRows
private theorem box17149_7_gram12_run0_eq : (box17149_7_gram11_left.bind (run row17149Orientation.signs 11 0x746576a47654742074a676a54265a564a56240314310)) = box17149_7_gram12_run0 := by decide +kernel

private theorem box17149_7_gram12_run : box17149_7_gram11_left.bind (run row17149Orientation.signs 11 0x746576a47654742074a676a54265a564a56240314310) = box17149_7_gram12_run0 :=
  box17149_7_gram12_run0_eq

def box17149_7_gram12 : Tree 12 := .close 11 0x746576a47654742074a676a54265a564a56240314310
private theorem box17149_7_gram12_checked : box17149_7_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box17149_7_gram12_run (by decide +kernel)

private def box17149_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram11_right.bind (run row17149Orientation.signs 29 0x42712140743071307310431074a571544072754273425142704240312140431074a5a56470544072a5625042329074a5a29592654265a564a562))).map Grid.toRows)
private def box17149_7_gram13_run0 : Option (Grid 12) := box17149_7_gram13_run0Rows.map Grid.ofRows
private theorem box17149_7_gram13_run0_eq : (box17149_7_gram11_right.bind (run row17149Orientation.signs 29 0x42712140743071307310431074a571544072754273425142704240312140431074a5a56470544072a5625042329074a5a29592654265a564a562)) = box17149_7_gram13_run0 := by decide +kernel

private theorem box17149_7_gram13_run : box17149_7_gram11_right.bind (run row17149Orientation.signs 29 0x42712140743071307310431074a571544072754273425142704240312140431074a5a56470544072a5625042329074a5a29592654265a564a562) = box17149_7_gram13_run0 :=
  box17149_7_gram13_run0_eq

def box17149_7_gram13 : Tree 12 := .close 29 0x42712140743071307310431074a571544072754273425142704240312140431074a5a56470544072a5625042329074a5a29592654265a564a562
private theorem box17149_7_gram13_checked : box17149_7_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram13_run (by decide +kernel)

def box17149_7_gram11 : Tree 12 := .split 50 0x40724031431074a6a27676a440724031431074a676a44072705450424031431074a676a440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4 5 6 (130262971734006) box17149_7_gram12 box17149_7_gram13
private theorem box17149_7_gram11_checked : box17149_7_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box17149_7_gram11_run box17149_7_gram11_left_eq box17149_7_gram11_right_eq box17149_7_gram12_checked box17149_7_gram13_checked

private def box17149_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram10_right.bind (run row17149Orientation.signs 32 0xa276705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4a564))).map Grid.toRows)
private def box17149_7_gram14_run0 : Option (Grid 12) := box17149_7_gram14_run0Rows.map Grid.ofRows
private theorem box17149_7_gram14_run0_eq : (box17149_7_gram10_right.bind (run row17149Orientation.signs 32 0xa276705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4a564)) = box17149_7_gram14_run0 := by decide +kernel

private def box17149_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram14_run0.bind (run row17149Orientation.signs 1 0xa276))).map Grid.toRows)
private def box17149_7_gram14_run32 : Option (Grid 12) := box17149_7_gram14_run32Rows.map Grid.ofRows
private theorem box17149_7_gram14_run32_eq : (box17149_7_gram14_run0.bind (run row17149Orientation.signs 1 0xa276)) = box17149_7_gram14_run32 := by decide +kernel

private theorem box17149_7_gram14_run : box17149_7_gram10_right.bind (run row17149Orientation.signs 33 0xa276705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4a564) = box17149_7_gram14_run32 :=
  run_from_eq row17149Orientation.signs 32 1 0xa276705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4a564 box17149_7_gram14_run0_eq (box17149_7_gram14_run32_eq)

private def box17149_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram14_run32 0 0 5 6 (130262971734006) false).map Grid.toRows)
private def box17149_7_gram14_left : Option (Grid 12) := box17149_7_gram14_leftRows.map Grid.ofRows
private theorem box17149_7_gram14_left_eq : splitChild? row17149Orientation.signs box17149_7_gram14_run32 0 0 5 6 (130262971734006) false = box17149_7_gram14_left := by decide +kernel

private def box17149_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram14_run32 0 0 5 6 (130262971734006) true).map Grid.toRows)
private def box17149_7_gram14_right : Option (Grid 12) := box17149_7_gram14_rightRows.map Grid.ofRows
private theorem box17149_7_gram14_right_eq : splitChild? row17149Orientation.signs box17149_7_gram14_run32 0 0 5 6 (130262971734006) true = box17149_7_gram14_right := by decide +kernel

private def box17149_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram14_left.bind (run row17149Orientation.signs 32 0x437073407310431074a5a5b471544072ba62734270424031ba212140431074a5a2957065a564b254a254b1544072a56251425042403121404310321074a6a29592654265706576a44072765240314310))).map Grid.toRows)
private def box17149_7_gram15_run0 : Option (Grid 12) := box17149_7_gram15_run0Rows.map Grid.ofRows
private theorem box17149_7_gram15_run0_eq : (box17149_7_gram14_left.bind (run row17149Orientation.signs 32 0x437073407310431074a5a5b471544072ba62734270424031ba212140431074a5a2957065a564b254a254b1544072a56251425042403121404310321074a6a29592654265706576a44072765240314310)) = box17149_7_gram15_run0 := by decide +kernel

private def box17149_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram15_run0.bind (run row17149Orientation.signs 8 0x437073407310431074a5a5b471544072))).map Grid.toRows)
private def box17149_7_gram15_run32 : Option (Grid 12) := box17149_7_gram15_run32Rows.map Grid.ofRows
private theorem box17149_7_gram15_run32_eq : (box17149_7_gram15_run0.bind (run row17149Orientation.signs 8 0x437073407310431074a5a5b471544072)) = box17149_7_gram15_run32 := by decide +kernel

private theorem box17149_7_gram15_run : box17149_7_gram14_left.bind (run row17149Orientation.signs 40 0x437073407310431074a5a5b471544072ba62734270424031ba212140431074a5a2957065a564b254a254b1544072a56251425042403121404310321074a6a29592654265706576a44072765240314310) = box17149_7_gram15_run32 :=
  run_from_eq row17149Orientation.signs 32 8 0x437073407310431074a5a5b471544072ba62734270424031ba212140431074a5a2957065a564b254a254b1544072a56251425042403121404310321074a6a29592654265706576a44072765240314310 box17149_7_gram15_run0_eq (box17149_7_gram15_run32_eq)

def box17149_7_gram15 : Tree 12 := .close 40 0x437073407310431074a5a5b471544072ba62734270424031ba212140431074a5a2957065a564b254a254b1544072a56251425042403121404310321074a6a29592654265706576a44072765240314310
private theorem box17149_7_gram15_checked : box17149_7_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box17149_7_gram15_run (by decide +kernel)

private def box17149_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram14_right.bind (run row17149Orientation.signs 32 0xa310a097a387976576a4a874a064a0549743605297427342843282714031946021407120431082a7507674a576a4a87432747154a0724072a5627342514240312140431074a5a254705484b24072a562403132904310429674a5a29594659265a5644072a562))).map Grid.toRows)
private def box17149_7_gram16_run0 : Option (Grid 12) := box17149_7_gram16_run0Rows.map Grid.ofRows
private theorem box17149_7_gram16_run0_eq : (box17149_7_gram14_right.bind (run row17149Orientation.signs 32 0xa310a097a387976576a4a874a064a0549743605297427342843282714031946021407120431082a7507674a576a4a87432747154a0724072a5627342514240312140431074a5a254705484b24072a562403132904310429674a5a29594659265a5644072a562)) = box17149_7_gram16_run0 := by decide +kernel

private def box17149_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram16_run0.bind (run row17149Orientation.signs 19 0xa310a097a387976576a4a874a064a05497436052974273428432827140319460214071204310))).map Grid.toRows)
private def box17149_7_gram16_run32 : Option (Grid 12) := box17149_7_gram16_run32Rows.map Grid.ofRows
private theorem box17149_7_gram16_run32_eq : (box17149_7_gram16_run0.bind (run row17149Orientation.signs 19 0xa310a097a387976576a4a874a064a05497436052974273428432827140319460214071204310)) = box17149_7_gram16_run32 := by decide +kernel

private theorem box17149_7_gram16_run : box17149_7_gram14_right.bind (run row17149Orientation.signs 51 0xa310a097a387976576a4a874a064a0549743605297427342843282714031946021407120431082a7507674a576a4a87432747154a0724072a5627342514240312140431074a5a254705484b24072a562403132904310429674a5a29594659265a5644072a562) = box17149_7_gram16_run32 :=
  run_from_eq row17149Orientation.signs 32 19 0xa310a097a387976576a4a874a064a0549743605297427342843282714031946021407120431082a7507674a576a4a87432747154a0724072a5627342514240312140431074a5a254705484b24072a562403132904310429674a5a29594659265a5644072a562 box17149_7_gram16_run0_eq (box17149_7_gram16_run32_eq)

def box17149_7_gram16 : Tree 12 := .close 51 0xa310a097a387976576a4a874a064a0549743605297427342843282714031946021407120431082a7507674a576a4a87432747154a0724072a5627342514240312140431074a5a254705484b24072a562403132904310429674a5a29594659265a5644072a562
private theorem box17149_7_gram16_checked : box17149_7_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram16_run (by decide +kernel)

def box17149_7_gram14 : Tree 12 := .split 33 0xa276705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407274a676a4705474a676a474a676a4a564 5 6 (130262971734006) box17149_7_gram15 box17149_7_gram16
private theorem box17149_7_gram14_checked : box17149_7_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box17149_7_gram14_run box17149_7_gram14_left_eq box17149_7_gram14_right_eq box17149_7_gram15_checked box17149_7_gram16_checked

def box17149_7_gram10 : Tree 12 := .split 5 0x74a671a4509650627652 4 5 (55945995645504) box17149_7_gram11 box17149_7_gram14
private theorem box17149_7_gram10_checked : box17149_7_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box17149_7_gram10_run box17149_7_gram10_left_eq box17149_7_gram10_right_eq box17149_7_gram11_checked box17149_7_gram14_checked

private def box17149_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram9_right.bind (run row17149Orientation.signs 32 0x70544072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054402121404072705474a5a562a29650969265a564))).map Grid.toRows)
private def box17149_7_gram17_run0 : Option (Grid 12) := box17149_7_gram17_run0Rows.map Grid.ofRows
private theorem box17149_7_gram17_run0_eq : (box17149_7_gram9_right.bind (run row17149Orientation.signs 32 0x70544072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054402121404072705474a5a562a29650969265a564)) = box17149_7_gram17_run0 := by decide +kernel

private def box17149_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram17_run0.bind (run row17149Orientation.signs 7 0x7054407240314310705440724031))).map Grid.toRows)
private def box17149_7_gram17_run32 : Option (Grid 12) := box17149_7_gram17_run32Rows.map Grid.ofRows
private theorem box17149_7_gram17_run32_eq : (box17149_7_gram17_run0.bind (run row17149Orientation.signs 7 0x7054407240314310705440724031)) = box17149_7_gram17_run32 := by decide +kernel

private theorem box17149_7_gram17_run : box17149_7_gram9_right.bind (run row17149Orientation.signs 39 0x70544072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054402121404072705474a5a562a29650969265a564) = box17149_7_gram17_run32 :=
  run_from_eq row17149Orientation.signs 32 7 0x70544072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054402121404072705474a5a562a29650969265a564 box17149_7_gram17_run0_eq (box17149_7_gram17_run32_eq)

private def box17149_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram17_run32 0 0 4 5 (55945995645504) false).map Grid.toRows)
private def box17149_7_gram17_left : Option (Grid 12) := box17149_7_gram17_leftRows.map Grid.ofRows
private theorem box17149_7_gram17_left_eq : splitChild? row17149Orientation.signs box17149_7_gram17_run32 0 0 4 5 (55945995645504) false = box17149_7_gram17_left := by decide +kernel

private def box17149_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram17_run32 0 0 4 5 (55945995645504) true).map Grid.toRows)
private def box17149_7_gram17_right : Option (Grid 12) := box17149_7_gram17_rightRows.map Grid.ofRows
private theorem box17149_7_gram17_right_eq : splitChild? row17149Orientation.signs box17149_7_gram17_run32 0 0 4 5 (55945995645504) true = box17149_7_gram17_right := by decide +kernel

private def box17149_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram17_left.bind (run row17149Orientation.signs 32 0x40314370734074307310431074a571544072a5627542734251427042403121404310321051a974a5a25470544072a562514250424031431074a571a4a25470544072a5624031431074a5a295a5647054407240314310))).map Grid.toRows)
private def box17149_7_gram18_run0 : Option (Grid 12) := box17149_7_gram18_run0Rows.map Grid.ofRows
private theorem box17149_7_gram18_run0_eq : (box17149_7_gram17_left.bind (run row17149Orientation.signs 32 0x40314370734074307310431074a571544072a5627542734251427042403121404310321051a974a5a25470544072a562514250424031431074a571a4a25470544072a5624031431074a5a295a5647054407240314310)) = box17149_7_gram18_run0 := by decide +kernel

private def box17149_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram18_run0.bind (run row17149Orientation.signs 11 0x40314370734074307310431074a571544072a5627542))).map Grid.toRows)
private def box17149_7_gram18_run32 : Option (Grid 12) := box17149_7_gram18_run32Rows.map Grid.ofRows
private theorem box17149_7_gram18_run32_eq : (box17149_7_gram18_run0.bind (run row17149Orientation.signs 11 0x40314370734074307310431074a571544072a5627542)) = box17149_7_gram18_run32 := by decide +kernel

private theorem box17149_7_gram18_run : box17149_7_gram17_left.bind (run row17149Orientation.signs 43 0x40314370734074307310431074a571544072a5627542734251427042403121404310321051a974a5a25470544072a562514250424031431074a571a4a25470544072a5624031431074a5a295a5647054407240314310) = box17149_7_gram18_run32 :=
  run_from_eq row17149Orientation.signs 32 11 0x40314370734074307310431074a571544072a5627542734251427042403121404310321051a974a5a25470544072a562514250424031431074a571a4a25470544072a5624031431074a5a295a5647054407240314310 box17149_7_gram18_run0_eq (box17149_7_gram18_run32_eq)

def box17149_7_gram18 : Tree 12 := .close 43 0x40314370734074307310431074a571544072a5627542734251427042403121404310321051a974a5a25470544072a562514250424031431074a571a4a25470544072a5624031431074a5a295a5647054407240314310
private theorem box17149_7_gram18_checked : box17149_7_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box17149_7_gram18_run (by decide +kernel)

private def box17149_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram17_right.bind (run row17149Orientation.signs 32 0x428774a5a562843282713240214071307310431082a73274a254715470544072734251425042403121407120431074a571b470544072a56240314310429674a5a2959465a564b7547054403143103210))).map Grid.toRows)
private def box17149_7_gram19_run0 : Option (Grid 12) := box17149_7_gram19_run0Rows.map Grid.ofRows
private theorem box17149_7_gram19_run0_eq : (box17149_7_gram17_right.bind (run row17149Orientation.signs 32 0x428774a5a562843282713240214071307310431082a73274a254715470544072734251425042403121407120431074a571b470544072a56240314310429674a5a2959465a564b7547054403143103210)) = box17149_7_gram19_run0 := by decide +kernel

private def box17149_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram19_run0.bind (run row17149Orientation.signs 8 0x428774a5a56284328271324021407130))).map Grid.toRows)
private def box17149_7_gram19_run32 : Option (Grid 12) := box17149_7_gram19_run32Rows.map Grid.ofRows
private theorem box17149_7_gram19_run32_eq : (box17149_7_gram19_run0.bind (run row17149Orientation.signs 8 0x428774a5a56284328271324021407130)) = box17149_7_gram19_run32 := by decide +kernel

private theorem box17149_7_gram19_run : box17149_7_gram17_right.bind (run row17149Orientation.signs 40 0x428774a5a562843282713240214071307310431082a73274a254715470544072734251425042403121407120431074a571b470544072a56240314310429674a5a2959465a564b7547054403143103210) = box17149_7_gram19_run32 :=
  run_from_eq row17149Orientation.signs 32 8 0x428774a5a562843282713240214071307310431082a73274a254715470544072734251425042403121407120431074a571b470544072a56240314310429674a5a2959465a564b7547054403143103210 box17149_7_gram19_run0_eq (box17149_7_gram19_run32_eq)

def box17149_7_gram19 : Tree 12 := .close 40 0x428774a5a562843282713240214071307310431082a73274a254715470544072734251425042403121407120431074a571b470544072a56240314310429674a5a2959465a564b7547054403143103210
private theorem box17149_7_gram19_checked : box17149_7_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram19_run (by decide +kernel)

def box17149_7_gram17 : Tree 12 := .split 39 0x70544072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054402121404072705474a5a562a29650969265a564 4 5 (55945995645504) box17149_7_gram18 box17149_7_gram19
private theorem box17149_7_gram17_checked : box17149_7_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box17149_7_gram17_run box17149_7_gram17_left_eq box17149_7_gram17_right_eq box17149_7_gram18_checked box17149_7_gram19_checked

def box17149_7_gram9 : Tree 12 := .split 0 0x0 5 6 (141188742971145) box17149_7_gram10 box17149_7_gram17
private theorem box17149_7_gram9_checked : box17149_7_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_7_gram9_run box17149_7_gram9_left_eq box17149_7_gram9_right_eq box17149_7_gram10_checked box17149_7_gram17_checked

def box17149_7_gram5 : Tree 12 := .split 0 0x0 4 5 (44346197587929) box17149_7_gram6 box17149_7_gram9
private theorem box17149_7_gram5_checked : box17149_7_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_7_gram5_run box17149_7_gram5_left_eq box17149_7_gram5_right_eq box17149_7_gram6_checked box17149_7_gram9_checked

private theorem box17149_7_gram20_run : box17149_7_gram4_right.bind (run row17149Orientation.signs 0 0x0) = box17149_7_gram4_right :=
  run_from_zero row17149Orientation.signs 0 box17149_7_gram4_right

private def box17149_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram4_right 0 0 4 5 (44346197587929) false).map Grid.toRows)
private def box17149_7_gram20_left : Option (Grid 12) := box17149_7_gram20_leftRows.map Grid.ofRows
private theorem box17149_7_gram20_left_eq : splitChild? row17149Orientation.signs box17149_7_gram4_right 0 0 4 5 (44346197587929) false = box17149_7_gram20_left := by decide +kernel

private def box17149_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram4_right 0 0 4 5 (44346197587929) true).map Grid.toRows)
private def box17149_7_gram20_right : Option (Grid 12) := box17149_7_gram20_rightRows.map Grid.ofRows
private theorem box17149_7_gram20_right_eq : splitChild? row17149Orientation.signs box17149_7_gram4_right 0 0 4 5 (44346197587929) true = box17149_7_gram20_right := by decide +kernel

private def box17149_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram20_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_7_gram21_run0 : Option (Grid 12) := box17149_7_gram21_run0Rows.map Grid.ofRows
private theorem box17149_7_gram21_run0_eq : (box17149_7_gram20_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_7_gram21_run0 := by decide +kernel

private theorem box17149_7_gram21_run : box17149_7_gram20_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_7_gram21_run0 :=
  box17149_7_gram21_run0_eq

private def box17149_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram21_run0 0 0 5 6 (184891827919699) false).map Grid.toRows)
private def box17149_7_gram21_left : Option (Grid 12) := box17149_7_gram21_leftRows.map Grid.ofRows
private theorem box17149_7_gram21_left_eq : splitChild? row17149Orientation.signs box17149_7_gram21_run0 0 0 5 6 (184891827919699) false = box17149_7_gram21_left := by decide +kernel

private def box17149_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram21_run0 0 0 5 6 (184891827919699) true).map Grid.toRows)
private def box17149_7_gram21_right : Option (Grid 12) := box17149_7_gram21_rightRows.map Grid.ofRows
private theorem box17149_7_gram21_right_eq : splitChild? row17149Orientation.signs box17149_7_gram21_run0 0 0 5 6 (184891827919699) true = box17149_7_gram21_right := by decide +kernel

private def box17149_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram21_left.bind (run row17149Orientation.signs 32 0x307171307310735471547542514270424031534021407130431051a974a5705491434072a5627542514250424031431074a5a25470544072a562754274a5a2547054a562754274a5a254a5629462a29650969265))).map Grid.toRows)
private def box17149_7_gram22_run0 : Option (Grid 12) := box17149_7_gram22_run0Rows.map Grid.ofRows
private theorem box17149_7_gram22_run0_eq : (box17149_7_gram21_left.bind (run row17149Orientation.signs 32 0x307171307310735471547542514270424031534021407130431051a974a5705491434072a5627542514250424031431074a5a25470544072a562754274a5a2547054a562754274a5a254a5629462a29650969265)) = box17149_7_gram22_run0 := by decide +kernel

private def box17149_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram22_run0.bind (run row17149Orientation.signs 10 0x3071713073107354715475425142704240315340))).map Grid.toRows)
private def box17149_7_gram22_run32 : Option (Grid 12) := box17149_7_gram22_run32Rows.map Grid.ofRows
private theorem box17149_7_gram22_run32_eq : (box17149_7_gram22_run0.bind (run row17149Orientation.signs 10 0x3071713073107354715475425142704240315340)) = box17149_7_gram22_run32 := by decide +kernel

private theorem box17149_7_gram22_run : box17149_7_gram21_left.bind (run row17149Orientation.signs 42 0x307171307310735471547542514270424031534021407130431051a974a5705491434072a5627542514250424031431074a5a25470544072a562754274a5a2547054a562754274a5a254a5629462a29650969265) = box17149_7_gram22_run32 :=
  run_from_eq row17149Orientation.signs 32 10 0x307171307310735471547542514270424031534021407130431051a974a5705491434072a5627542514250424031431074a5a25470544072a562754274a5a2547054a562754274a5a254a5629462a29650969265 box17149_7_gram22_run0_eq (box17149_7_gram22_run32_eq)

def box17149_7_gram22 : Tree 12 := .close 42 0x307171307310735471547542514270424031534021407130431051a974a5705491434072a5627542514250424031431074a5a25470544072a562754274a5a2547054a562754274a5a254a5629462a29650969265
private theorem box17149_7_gram22_checked : box17149_7_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box17149_7_gram22_run (by decide +kernel)

private def box17149_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram21_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_7_gram23_run0 : Option (Grid 12) := box17149_7_gram23_run0Rows.map Grid.ofRows
private theorem box17149_7_gram23_run0_eq : (box17149_7_gram21_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_7_gram23_run0 := by decide +kernel

private theorem box17149_7_gram23_run : box17149_7_gram21_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_7_gram23_run0 :=
  box17149_7_gram23_run0_eq

def box17149_7_gram23 : Tree 12 := .close 1 0x6054
private theorem box17149_7_gram23_checked : box17149_7_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram23_run (by decide +kernel)

def box17149_7_gram21 : Tree 12 := .split 1 0xa564 5 6 (184891827919699) box17149_7_gram22 box17149_7_gram23
private theorem box17149_7_gram21_checked : box17149_7_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box17149_7_gram21_run box17149_7_gram21_left_eq box17149_7_gram21_right_eq box17149_7_gram22_checked box17149_7_gram23_checked

private def box17149_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram20_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_7_gram24_run0 : Option (Grid 12) := box17149_7_gram24_run0Rows.map Grid.ofRows
private theorem box17149_7_gram24_run0_eq : (box17149_7_gram20_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_7_gram24_run0 := by decide +kernel

private theorem box17149_7_gram24_run : box17149_7_gram20_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_7_gram24_run0 :=
  box17149_7_gram24_run0_eq

def box17149_7_gram24 : Tree 12 := .close 1 0x6054
private theorem box17149_7_gram24_checked : box17149_7_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram24_run (by decide +kernel)

def box17149_7_gram20 : Tree 12 := .split 0 0x0 4 5 (44346197587929) box17149_7_gram21 box17149_7_gram24
private theorem box17149_7_gram20_checked : box17149_7_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_7_gram20_run box17149_7_gram20_left_eq box17149_7_gram20_right_eq box17149_7_gram21_checked box17149_7_gram24_checked

def box17149_7_gram4 : Tree 12 := .split 0 0x0 5 6 (163040285445422) box17149_7_gram5 box17149_7_gram20
private theorem box17149_7_gram4_checked : box17149_7_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_7_gram4_run box17149_7_gram4_left_eq box17149_7_gram4_right_eq box17149_7_gram5_checked box17149_7_gram20_checked

private theorem box17149_7_gram25_run : box17149_7_gram3_right.bind (run row17149Orientation.signs 0 0x0) = box17149_7_gram3_right :=
  run_from_zero row17149Orientation.signs 0 box17149_7_gram3_right

private def box17149_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram3_right 0 0 5 6 (146885593337699) false).map Grid.toRows)
private def box17149_7_gram25_left : Option (Grid 12) := box17149_7_gram25_leftRows.map Grid.ofRows
private theorem box17149_7_gram25_left_eq : splitChild? row17149Orientation.signs box17149_7_gram3_right 0 0 5 6 (146885593337699) false = box17149_7_gram25_left := by decide +kernel

private def box17149_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram3_right 0 0 5 6 (146885593337699) true).map Grid.toRows)
private def box17149_7_gram25_right : Option (Grid 12) := box17149_7_gram25_rightRows.map Grid.ofRows
private theorem box17149_7_gram25_right_eq : splitChild? row17149Orientation.signs box17149_7_gram3_right 0 0 5 6 (146885593337699) true = box17149_7_gram25_right := by decide +kernel

private def box17149_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram25_left.bind (run row17149Orientation.signs 2 0x50967652))).map Grid.toRows)
private def box17149_7_gram26_run0 : Option (Grid 12) := box17149_7_gram26_run0Rows.map Grid.ofRows
private theorem box17149_7_gram26_run0_eq : (box17149_7_gram25_left.bind (run row17149Orientation.signs 2 0x50967652)) = box17149_7_gram26_run0 := by decide +kernel

private theorem box17149_7_gram26_run : box17149_7_gram25_left.bind (run row17149Orientation.signs 2 0x50967652) = box17149_7_gram26_run0 :=
  box17149_7_gram26_run0_eq

private def box17149_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram26_run0 0 0 4 5 (90745389818228) false).map Grid.toRows)
private def box17149_7_gram26_left : Option (Grid 12) := box17149_7_gram26_leftRows.map Grid.ofRows
private theorem box17149_7_gram26_left_eq : splitChild? row17149Orientation.signs box17149_7_gram26_run0 0 0 4 5 (90745389818228) false = box17149_7_gram26_left := by decide +kernel

private def box17149_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram26_run0 0 0 4 5 (90745389818228) true).map Grid.toRows)
private def box17149_7_gram26_right : Option (Grid 12) := box17149_7_gram26_rightRows.map Grid.ofRows
private theorem box17149_7_gram26_right_eq : splitChild? row17149Orientation.signs box17149_7_gram26_run0 0 0 4 5 (90745389818228) true = box17149_7_gram26_right := by decide +kernel

private def box17149_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram26_left.bind (run row17149Orientation.signs 8 0x76a474a676a474a676a474a676a474a6))).map Grid.toRows)
private def box17149_7_gram27_run0 : Option (Grid 12) := box17149_7_gram27_run0Rows.map Grid.ofRows
private theorem box17149_7_gram27_run0_eq : (box17149_7_gram26_left.bind (run row17149Orientation.signs 8 0x76a474a676a474a676a474a676a474a6)) = box17149_7_gram27_run0 := by decide +kernel

private theorem box17149_7_gram27_run : box17149_7_gram26_left.bind (run row17149Orientation.signs 8 0x76a474a676a474a676a474a676a474a6) = box17149_7_gram27_run0 :=
  box17149_7_gram27_run0_eq

private def box17149_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram27_run0 0 0 5 6 (133111396917283) false).map Grid.toRows)
private def box17149_7_gram27_left : Option (Grid 12) := box17149_7_gram27_leftRows.map Grid.ofRows
private theorem box17149_7_gram27_left_eq : splitChild? row17149Orientation.signs box17149_7_gram27_run0 0 0 5 6 (133111396917283) false = box17149_7_gram27_left := by decide +kernel

private def box17149_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_7_gram27_run0 0 0 5 6 (133111396917283) true).map Grid.toRows)
private def box17149_7_gram27_right : Option (Grid 12) := box17149_7_gram27_rightRows.map Grid.ofRows
private theorem box17149_7_gram27_right_eq : splitChild? row17149Orientation.signs box17149_7_gram27_run0 0 0 5 6 (133111396917283) true = box17149_7_gram27_right := by decide +kernel

private def box17149_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram27_left.bind (run row17149Orientation.signs 32 0x421021a742a6a27671a576a44072a562514221407130742074a6a27676a44072704240317420431074a676a470434072734240317420431074a676a43274407273424031431074a676a440724031431074a676a440724031431074a676a440724031431074a6706576a44072329074a650969265706550627652))).map Grid.toRows)
private def box17149_7_gram28_run0 : Option (Grid 12) := box17149_7_gram28_run0Rows.map Grid.ofRows
private theorem box17149_7_gram28_run0_eq : (box17149_7_gram27_left.bind (run row17149Orientation.signs 32 0x421021a742a6a27671a576a44072a562514221407130742074a6a27676a44072704240317420431074a676a470434072734240317420431074a676a43274407273424031431074a676a440724031431074a676a440724031431074a676a440724031431074a6706576a44072329074a650969265706550627652)) = box17149_7_gram28_run0 := by decide +kernel

private def box17149_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram28_run0.bind (run row17149Orientation.signs 29 0x421021a742a6a27671a576a44072a562514221407130742074a6a27676a44072704240317420431074a676a470434072734240317420431074a6))).map Grid.toRows)
private def box17149_7_gram28_run32 : Option (Grid 12) := box17149_7_gram28_run32Rows.map Grid.ofRows
private theorem box17149_7_gram28_run32_eq : (box17149_7_gram28_run0.bind (run row17149Orientation.signs 29 0x421021a742a6a27671a576a44072a562514221407130742074a6a27676a44072704240317420431074a676a470434072734240317420431074a6)) = box17149_7_gram28_run32 := by decide +kernel

private theorem box17149_7_gram28_run : box17149_7_gram27_left.bind (run row17149Orientation.signs 61 0x421021a742a6a27671a576a44072a562514221407130742074a6a27676a44072704240317420431074a676a470434072734240317420431074a676a43274407273424031431074a676a440724031431074a676a440724031431074a676a440724031431074a6706576a44072329074a650969265706550627652) = box17149_7_gram28_run32 :=
  run_from_eq row17149Orientation.signs 32 29 0x421021a742a6a27671a576a44072a562514221407130742074a6a27676a44072704240317420431074a676a470434072734240317420431074a676a43274407273424031431074a676a440724031431074a676a440724031431074a676a440724031431074a6706576a44072329074a650969265706550627652 box17149_7_gram28_run0_eq (box17149_7_gram28_run32_eq)

def box17149_7_gram28 : Tree 12 := .close 61 0x421021a742a6a27671a576a44072a562514221407130742074a6a27676a44072704240317420431074a676a470434072734240317420431074a676a43274407273424031431074a676a440724031431074a676a440724031431074a676a440724031431074a6706576a44072329074a650969265706550627652
private theorem box17149_7_gram28_checked : box17149_7_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box17149_7_gram28_run (by decide +kernel)

private def box17149_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram27_right.bind (run row17149Orientation.signs 27 0xa0979074a06497436052974273424031946043105064407274a570a5a094a072a56294624021329021404296a295946592657065a564))).map Grid.toRows)
private def box17149_7_gram29_run0 : Option (Grid 12) := box17149_7_gram29_run0Rows.map Grid.ofRows
private theorem box17149_7_gram29_run0_eq : (box17149_7_gram27_right.bind (run row17149Orientation.signs 27 0xa0979074a06497436052974273424031946043105064407274a570a5a094a072a56294624021329021404296a295946592657065a564)) = box17149_7_gram29_run0 := by decide +kernel

private theorem box17149_7_gram29_run : box17149_7_gram27_right.bind (run row17149Orientation.signs 27 0xa0979074a06497436052974273424031946043105064407274a570a5a094a072a56294624021329021404296a295946592657065a564) = box17149_7_gram29_run0 :=
  box17149_7_gram29_run0_eq

def box17149_7_gram29 : Tree 12 := .close 27 0xa0979074a06497436052974273424031946043105064407274a570a5a094a072a56294624021329021404296a295946592657065a564
private theorem box17149_7_gram29_checked : box17149_7_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram29_run (by decide +kernel)

def box17149_7_gram27 : Tree 12 := .split 8 0x76a474a676a474a676a474a676a474a6 5 6 (133111396917283) box17149_7_gram28 box17149_7_gram29
private theorem box17149_7_gram27_checked : box17149_7_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box17149_7_gram27_run box17149_7_gram27_left_eq box17149_7_gram27_right_eq box17149_7_gram28_checked box17149_7_gram29_checked

private def box17149_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram26_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_7_gram30_run0 : Option (Grid 12) := box17149_7_gram30_run0Rows.map Grid.ofRows
private theorem box17149_7_gram30_run0_eq : (box17149_7_gram26_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_7_gram30_run0 := by decide +kernel

private theorem box17149_7_gram30_run : box17149_7_gram26_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_7_gram30_run0 :=
  box17149_7_gram30_run0_eq

def box17149_7_gram30 : Tree 12 := .close 1 0x6054
private theorem box17149_7_gram30_checked : box17149_7_gram30.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram30_run (by decide +kernel)

def box17149_7_gram26 : Tree 12 := .split 2 0x50967652 4 5 (90745389818228) box17149_7_gram27 box17149_7_gram30
private theorem box17149_7_gram26_checked : box17149_7_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box17149_7_gram26_run box17149_7_gram26_left_eq box17149_7_gram26_right_eq box17149_7_gram27_checked box17149_7_gram30_checked

private def box17149_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram25_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_7_gram31_run0 : Option (Grid 12) := box17149_7_gram31_run0Rows.map Grid.ofRows
private theorem box17149_7_gram31_run0_eq : (box17149_7_gram25_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_7_gram31_run0 := by decide +kernel

private theorem box17149_7_gram31_run : box17149_7_gram25_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_7_gram31_run0 :=
  box17149_7_gram31_run0_eq

def box17149_7_gram31 : Tree 12 := .close 1 0x6054
private theorem box17149_7_gram31_checked : box17149_7_gram31.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram31_run (by decide +kernel)

def box17149_7_gram25 : Tree 12 := .split 0 0x0 5 6 (146885593337699) box17149_7_gram26 box17149_7_gram31
private theorem box17149_7_gram25_checked : box17149_7_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_7_gram25_run box17149_7_gram25_left_eq box17149_7_gram25_right_eq box17149_7_gram26_checked box17149_7_gram31_checked

def box17149_7_gram3 : Tree 12 := .split 0 0x0 4 5 (67545793703079) box17149_7_gram4 box17149_7_gram25
private theorem box17149_7_gram3_checked : box17149_7_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_7_gram3_run box17149_7_gram3_left_eq box17149_7_gram3_right_eq box17149_7_gram4_checked box17149_7_gram25_checked

def box17149_7_gram1 : Tree 12 := .split 19 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6 5 6 (119337200496868) box17149_7_gram2 box17149_7_gram3
private theorem box17149_7_gram1_checked : box17149_7_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_7_gram1_run box17149_7_gram1_left_eq box17149_7_gram1_right_eq box17149_7_gram2_checked box17149_7_gram3_checked

private def box17149_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_7_gram0_right.bind (run row17149Orientation.signs 3 0x42b5b26442b5))).map Grid.toRows)
private def box17149_7_gram32_run0 : Option (Grid 12) := box17149_7_gram32_run0Rows.map Grid.ofRows
private theorem box17149_7_gram32_run0_eq : (box17149_7_gram0_right.bind (run row17149Orientation.signs 3 0x42b5b26442b5)) = box17149_7_gram32_run0 := by decide +kernel

private theorem box17149_7_gram32_run : box17149_7_gram0_right.bind (run row17149Orientation.signs 3 0x42b5b26442b5) = box17149_7_gram32_run0 :=
  box17149_7_gram32_run0_eq

def box17149_7_gram32 : Tree 12 := .close 3 0x42b5b26442b5
private theorem box17149_7_gram32_checked : box17149_7_gram32.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box17149_7_gram32_run (by decide +kernel)

def box17149_7_gram0 : Tree 12 := .split 5 0x40212140402176426590 4 5 (113944985933378) box17149_7_gram1 box17149_7_gram32
private theorem box17149_7_gram0_checked : box17149_7_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_7_start = true :=
  Tree.checkToFrom_split_eq box17149_7_gram0_run box17149_7_gram0_left_eq box17149_7_gram0_right_eq box17149_7_gram1_checked box17149_7_gram32_checked

def box17149_7 : CoherenceTree 12 := .box box17149_7_gram0

theorem box17149_7_checked : box17149_7.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17149_7_gram0)
    box17149_7_start_eq box17149_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
