module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30314_1_start : Option (Grid 12) := box30314_1_startRows.map Grid.ofRows
private theorem box30314_1_start_eq : (some (angleStart row30314Pattern row30314Cuts (204157319045446, 204526754952379))) = box30314_1_start := by decide +kernel

private theorem box30314_1_gram0_run : box30314_1_start.bind (run row30314Orientation.signs 0 0x0) = box30314_1_start :=
  run_from_zero row30314Orientation.signs 0 box30314_1_start

private def box30314_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_start 0 0 8 9 (109603744591009) false).map Grid.toRows)
private def box30314_1_gram0_left : Option (Grid 12) := box30314_1_gram0_leftRows.map Grid.ofRows
private theorem box30314_1_gram0_left_eq : splitChild? row30314Orientation.signs box30314_1_start 0 0 8 9 (109603744591009) false = box30314_1_gram0_left := by decide +kernel

private def box30314_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_start 0 0 8 9 (109603744591009) true).map Grid.toRows)
private def box30314_1_gram0_right : Option (Grid 12) := box30314_1_gram0_rightRows.map Grid.ofRows
private theorem box30314_1_gram0_right_eq : splitChild? row30314Orientation.signs box30314_1_start 0 0 8 9 (109603744591009) true = box30314_1_gram0_right := by decide +kernel

private def box30314_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_1_gram1_run0 : Option (Grid 12) := box30314_1_gram1_run0Rows.map Grid.ofRows
private theorem box30314_1_gram1_run0_eq : (box30314_1_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_1_gram1_run0 := by decide +kernel

private theorem box30314_1_gram1_run : box30314_1_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_1_gram1_run0 :=
  box30314_1_gram1_run0_eq

private def box30314_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram1_run0 0 0 9 10 (112005162850217) false).map Grid.toRows)
private def box30314_1_gram1_left : Option (Grid 12) := box30314_1_gram1_leftRows.map Grid.ofRows
private theorem box30314_1_gram1_left_eq : splitChild? row30314Orientation.signs box30314_1_gram1_run0 0 0 9 10 (112005162850217) false = box30314_1_gram1_left := by decide +kernel

private def box30314_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram1_run0 0 0 9 10 (112005162850217) true).map Grid.toRows)
private def box30314_1_gram1_right : Option (Grid 12) := box30314_1_gram1_rightRows.map Grid.ofRows
private theorem box30314_1_gram1_right_eq : splitChild? row30314Orientation.signs box30314_1_gram1_run0 0 0 9 10 (112005162850217) true = box30314_1_gram1_right := by decide +kernel

private def box30314_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram1_left.bind (run row30314Orientation.signs 5 0x75a921a991a5a29591a4))).map Grid.toRows)
private def box30314_1_gram2_run0 : Option (Grid 12) := box30314_1_gram2_run0Rows.map Grid.ofRows
private theorem box30314_1_gram2_run0_eq : (box30314_1_gram1_left.bind (run row30314Orientation.signs 5 0x75a921a991a5a29591a4)) = box30314_1_gram2_run0 := by decide +kernel

private theorem box30314_1_gram2_run : box30314_1_gram1_left.bind (run row30314Orientation.signs 5 0x75a921a991a5a29591a4) = box30314_1_gram2_run0 :=
  box30314_1_gram2_run0_eq

private def box30314_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram2_run0 0 0 8 9 (62142239410324) false).map Grid.toRows)
private def box30314_1_gram2_left : Option (Grid 12) := box30314_1_gram2_leftRows.map Grid.ofRows
private theorem box30314_1_gram2_left_eq : splitChild? row30314Orientation.signs box30314_1_gram2_run0 0 0 8 9 (62142239410324) false = box30314_1_gram2_left := by decide +kernel

private def box30314_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram2_run0 0 0 8 9 (62142239410324) true).map Grid.toRows)
private def box30314_1_gram2_right : Option (Grid 12) := box30314_1_gram2_rightRows.map Grid.ofRows
private theorem box30314_1_gram2_right_eq : splitChild? row30314Orientation.signs box30314_1_gram2_run0 0 0 8 9 (62142239410324) true = box30314_1_gram2_right := by decide +kernel

private def box30314_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram2_left.bind (run row30314Orientation.signs 32 0x92a8a2b6b2948294425142a942b854982198a2b682b698b4ba9481948291b2514251b498219882b6b29682b598b4b1948194b251b49898b4b19454b8b49886b78795))).map Grid.toRows)
private def box30314_1_gram3_run0 : Option (Grid 12) := box30314_1_gram3_run0Rows.map Grid.ofRows
private theorem box30314_1_gram3_run0_eq : (box30314_1_gram2_left.bind (run row30314Orientation.signs 32 0x92a8a2b6b2948294425142a942b854982198a2b682b698b4ba9481948291b2514251b498219882b6b29682b598b4b1948194b251b49898b4b19454b8b49886b78795)) = box30314_1_gram3_run0 := by decide +kernel

private def box30314_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram3_run0.bind (run row30314Orientation.signs 1 0x92a8))).map Grid.toRows)
private def box30314_1_gram3_run32 : Option (Grid 12) := box30314_1_gram3_run32Rows.map Grid.ofRows
private theorem box30314_1_gram3_run32_eq : (box30314_1_gram3_run0.bind (run row30314Orientation.signs 1 0x92a8)) = box30314_1_gram3_run32 := by decide +kernel

private theorem box30314_1_gram3_run : box30314_1_gram2_left.bind (run row30314Orientation.signs 33 0x92a8a2b6b2948294425142a942b854982198a2b682b698b4ba9481948291b2514251b498219882b6b29682b598b4b1948194b251b49898b4b19454b8b49886b78795) = box30314_1_gram3_run32 :=
  run_from_eq row30314Orientation.signs 32 1 0x92a8a2b6b2948294425142a942b854982198a2b682b698b4ba9481948291b2514251b498219882b6b29682b598b4b1948194b251b49898b4b19454b8b49886b78795 box30314_1_gram3_run0_eq (box30314_1_gram3_run32_eq)

def box30314_1_gram3 : Tree 12 := .close 33 0x92a8a2b6b2948294425142a942b854982198a2b682b698b4ba9481948291b2514251b498219882b6b29682b598b4b1948194b251b49898b4b19454b8b49886b78795
private theorem box30314_1_gram3_checked : box30314_1_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_1_gram3_run (by decide +kernel)

private def box30314_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram2_right.bind (run row30314Orientation.signs 1 0x8295))).map Grid.toRows)
private def box30314_1_gram4_run0 : Option (Grid 12) := box30314_1_gram4_run0Rows.map Grid.ofRows
private theorem box30314_1_gram4_run0_eq : (box30314_1_gram2_right.bind (run row30314Orientation.signs 1 0x8295)) = box30314_1_gram4_run0 := by decide +kernel

private theorem box30314_1_gram4_run : box30314_1_gram2_right.bind (run row30314Orientation.signs 1 0x8295) = box30314_1_gram4_run0 :=
  box30314_1_gram4_run0_eq

private def box30314_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram4_run0 0 0 9 10 (65744366799136) false).map Grid.toRows)
private def box30314_1_gram4_left : Option (Grid 12) := box30314_1_gram4_leftRows.map Grid.ofRows
private theorem box30314_1_gram4_left_eq : splitChild? row30314Orientation.signs box30314_1_gram4_run0 0 0 9 10 (65744366799136) false = box30314_1_gram4_left := by decide +kernel

private def box30314_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram4_run0 0 0 9 10 (65744366799136) true).map Grid.toRows)
private def box30314_1_gram4_right : Option (Grid 12) := box30314_1_gram4_rightRows.map Grid.ofRows
private theorem box30314_1_gram4_right_eq : splitChild? row30314Orientation.signs box30314_1_gram4_run0 0 0 9 10 (65744366799136) true = box30314_1_gram4_right := by decide +kernel

private def box30314_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4))).map Grid.toRows)
private def box30314_1_gram5_run0 : Option (Grid 12) := box30314_1_gram5_run0Rows.map Grid.ofRows
private theorem box30314_1_gram5_run0_eq : (box30314_1_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4)) = box30314_1_gram5_run0 := by decide +kernel

private theorem box30314_1_gram5_run : box30314_1_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4) = box30314_1_gram5_run0 :=
  box30314_1_gram5_run0_eq

def box30314_1_gram5 : Tree 12 := .close 2 0xa19591a4
private theorem box30314_1_gram5_checked : box30314_1_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_1_gram5_run (by decide +kernel)

private def box30314_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29696a464b882a686a9))).map Grid.toRows)
private def box30314_1_gram6_run0 : Option (Grid 12) := box30314_1_gram6_run0Rows.map Grid.ofRows
private theorem box30314_1_gram6_run0_eq : (box30314_1_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29696a464b882a686a9)) = box30314_1_gram6_run0 := by decide +kernel

private theorem box30314_1_gram6_run : box30314_1_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29696a464b882a686a9) = box30314_1_gram6_run0 :=
  box30314_1_gram6_run0_eq

private def box30314_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram6_run0 0 0 8 9 (85872992000666) false).map Grid.toRows)
private def box30314_1_gram6_left : Option (Grid 12) := box30314_1_gram6_leftRows.map Grid.ofRows
private theorem box30314_1_gram6_left_eq : splitChild? row30314Orientation.signs box30314_1_gram6_run0 0 0 8 9 (85872992000666) false = box30314_1_gram6_left := by decide +kernel

private def box30314_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram6_run0 0 0 8 9 (85872992000666) true).map Grid.toRows)
private def box30314_1_gram6_right : Option (Grid 12) := box30314_1_gram6_rightRows.map Grid.ofRows
private theorem box30314_1_gram6_right_eq : splitChild? row30314Orientation.signs box30314_1_gram6_run0 0 0 8 9 (85872992000666) true = box30314_1_gram6_right := by decide +kernel

private def box30314_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram6_left.bind (run row30314Orientation.signs 26 0x918281529142928142514298219882b6b294425142b8b29882b6b2852185829482914251219882b6b294425154b8b49821988194))).map Grid.toRows)
private def box30314_1_gram7_run0 : Option (Grid 12) := box30314_1_gram7_run0Rows.map Grid.ofRows
private theorem box30314_1_gram7_run0_eq : (box30314_1_gram6_left.bind (run row30314Orientation.signs 26 0x918281529142928142514298219882b6b294425142b8b29882b6b2852185829482914251219882b6b294425154b8b49821988194)) = box30314_1_gram7_run0 := by decide +kernel

private theorem box30314_1_gram7_run : box30314_1_gram6_left.bind (run row30314Orientation.signs 26 0x918281529142928142514298219882b6b294425142b8b29882b6b2852185829482914251219882b6b294425154b8b49821988194) = box30314_1_gram7_run0 :=
  box30314_1_gram7_run0_eq

def box30314_1_gram7 : Tree 12 := .close 26 0x918281529142928142514298219882b6b294425142b8b29882b6b2852185829482914251219882b6b294425154b8b49821988194
private theorem box30314_1_gram7_checked : box30314_1_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box30314_1_gram7_run (by decide +kernel)

private def box30314_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram6_right.bind (run row30314Orientation.signs 22 0x324143213120321043b942b8219893a782b6b29482944251312042b986a954b831a8b498a398219882958194))).map Grid.toRows)
private def box30314_1_gram8_run0 : Option (Grid 12) := box30314_1_gram8_run0Rows.map Grid.ofRows
private theorem box30314_1_gram8_run0_eq : (box30314_1_gram6_right.bind (run row30314Orientation.signs 22 0x324143213120321043b942b8219893a782b6b29482944251312042b986a954b831a8b498a398219882958194)) = box30314_1_gram8_run0 := by decide +kernel

private theorem box30314_1_gram8_run : box30314_1_gram6_right.bind (run row30314Orientation.signs 22 0x324143213120321043b942b8219893a782b6b29482944251312042b986a954b831a8b498a398219882958194) = box30314_1_gram8_run0 :=
  box30314_1_gram8_run0_eq

def box30314_1_gram8 : Tree 12 := .close 22 0x324143213120321043b942b8219893a782b6b29482944251312042b986a954b831a8b498a398219882958194
private theorem box30314_1_gram8_checked : box30314_1_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_1_gram8_run (by decide +kernel)

def box30314_1_gram6 : Tree 12 := .split 6 0x42b9b29696a464b882a686a9 8 9 (85872992000666) box30314_1_gram7 box30314_1_gram8
private theorem box30314_1_gram6_checked : box30314_1_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_1_gram6_run box30314_1_gram6_left_eq box30314_1_gram6_right_eq box30314_1_gram7_checked box30314_1_gram8_checked

def box30314_1_gram4 : Tree 12 := .split 1 0x8295 9 10 (65744366799136) box30314_1_gram5 box30314_1_gram6
private theorem box30314_1_gram4_checked : box30314_1_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_1_gram4_run box30314_1_gram4_left_eq box30314_1_gram4_right_eq box30314_1_gram5_checked box30314_1_gram6_checked

def box30314_1_gram2 : Tree 12 := .split 5 0x75a921a991a5a29591a4 8 9 (62142239410324) box30314_1_gram3 box30314_1_gram4
private theorem box30314_1_gram2_checked : box30314_1_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_1_gram2_run box30314_1_gram2_left_eq box30314_1_gram2_right_eq box30314_1_gram3_checked box30314_1_gram4_checked

private def box30314_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram1_right.bind (run row30314Orientation.signs 10 0x82a6a29696a442b964b8b29686a996a7a39791a4))).map Grid.toRows)
private def box30314_1_gram9_run0 : Option (Grid 12) := box30314_1_gram9_run0Rows.map Grid.ofRows
private theorem box30314_1_gram9_run0_eq : (box30314_1_gram1_right.bind (run row30314Orientation.signs 10 0x82a6a29696a442b964b8b29686a996a7a39791a4)) = box30314_1_gram9_run0 := by decide +kernel

private theorem box30314_1_gram9_run : box30314_1_gram1_right.bind (run row30314Orientation.signs 10 0x82a6a29696a442b964b8b29686a996a7a39791a4) = box30314_1_gram9_run0 :=
  box30314_1_gram9_run0_eq

private def box30314_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram9_run0 0 0 8 9 (62142239410324) false).map Grid.toRows)
private def box30314_1_gram9_left : Option (Grid 12) := box30314_1_gram9_leftRows.map Grid.ofRows
private theorem box30314_1_gram9_left_eq : splitChild? row30314Orientation.signs box30314_1_gram9_run0 0 0 8 9 (62142239410324) false = box30314_1_gram9_left := by decide +kernel

private def box30314_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram9_run0 0 0 8 9 (62142239410324) true).map Grid.toRows)
private def box30314_1_gram9_right : Option (Grid 12) := box30314_1_gram9_rightRows.map Grid.ofRows
private theorem box30314_1_gram9_right_eq : splitChild? row30314Orientation.signs box30314_1_gram9_run0 0 0 8 9 (62142239410324) true = box30314_1_gram9_right := by decide +kernel

private def box30314_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram9_left.bind (run row30314Orientation.signs 29 0x4321423021303120321031baba984398329893a78296a98598b4b1a421b3321043ba31ba21ba86a9ba98b498a398829598b4b1a4ba94b194b498))).map Grid.toRows)
private def box30314_1_gram10_run0 : Option (Grid 12) := box30314_1_gram10_run0Rows.map Grid.ofRows
private theorem box30314_1_gram10_run0_eq : (box30314_1_gram9_left.bind (run row30314Orientation.signs 29 0x4321423021303120321031baba984398329893a78296a98598b4b1a421b3321043ba31ba21ba86a9ba98b498a398829598b4b1a4ba94b194b498)) = box30314_1_gram10_run0 := by decide +kernel

private theorem box30314_1_gram10_run : box30314_1_gram9_left.bind (run row30314Orientation.signs 29 0x4321423021303120321031baba984398329893a78296a98598b4b1a421b3321043ba31ba21ba86a9ba98b498a398829598b4b1a4ba94b194b498) = box30314_1_gram10_run0 :=
  box30314_1_gram10_run0_eq

def box30314_1_gram10 : Tree 12 := .close 29 0x4321423021303120321031baba984398329893a78296a98598b4b1a421b3321043ba31ba21ba86a9ba98b498a398829598b4b1a4ba94b194b498
private theorem box30314_1_gram10_checked : box30314_1_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box30314_1_gram10_run (by decide +kernel)

private def box30314_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram9_right.bind (run row30314Orientation.signs 28 0x7064706363926052405150212130321021988296329696a431ba65b864b863a893a782a6b1a4b19486a954b8ba98b498a3988295a9858194))).map Grid.toRows)
private def box30314_1_gram11_run0 : Option (Grid 12) := box30314_1_gram11_run0Rows.map Grid.ofRows
private theorem box30314_1_gram11_run0_eq : (box30314_1_gram9_right.bind (run row30314Orientation.signs 28 0x7064706363926052405150212130321021988296329696a431ba65b864b863a893a782a6b1a4b19486a954b8ba98b498a3988295a9858194)) = box30314_1_gram11_run0 := by decide +kernel

private theorem box30314_1_gram11_run : box30314_1_gram9_right.bind (run row30314Orientation.signs 28 0x7064706363926052405150212130321021988296329696a431ba65b864b863a893a782a6b1a4b19486a954b8ba98b498a3988295a9858194) = box30314_1_gram11_run0 :=
  box30314_1_gram11_run0_eq

def box30314_1_gram11 : Tree 12 := .close 28 0x7064706363926052405150212130321021988296329696a431ba65b864b863a893a782a6b1a4b19486a954b8ba98b498a3988295a9858194
private theorem box30314_1_gram11_checked : box30314_1_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box30314_1_gram11_run (by decide +kernel)

def box30314_1_gram9 : Tree 12 := .split 10 0x82a6a29696a442b964b8b29686a996a7a39791a4 8 9 (62142239410324) box30314_1_gram10 box30314_1_gram11
private theorem box30314_1_gram9_checked : box30314_1_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_1_gram9_run box30314_1_gram9_left_eq box30314_1_gram9_right_eq box30314_1_gram10_checked box30314_1_gram11_checked

def box30314_1_gram1 : Tree 12 := .split 1 0xb498 9 10 (112005162850217) box30314_1_gram2 box30314_1_gram9
private theorem box30314_1_gram1_checked : box30314_1_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_1_gram1_run box30314_1_gram1_left_eq box30314_1_gram1_right_eq box30314_1_gram2_checked box30314_1_gram9_checked

private def box30314_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram0_right.bind (run row30314Orientation.signs 10 0x71a47195819486a97598a2958295a98591859184))).map Grid.toRows)
private def box30314_1_gram12_run0 : Option (Grid 12) := box30314_1_gram12_run0Rows.map Grid.ofRows
private theorem box30314_1_gram12_run0_eq : (box30314_1_gram0_right.bind (run row30314Orientation.signs 10 0x71a47195819486a97598a2958295a98591859184)) = box30314_1_gram12_run0 := by decide +kernel

private theorem box30314_1_gram12_run : box30314_1_gram0_right.bind (run row30314Orientation.signs 10 0x71a47195819486a97598a2958295a98591859184) = box30314_1_gram12_run0 :=
  box30314_1_gram12_run0_eq

private def box30314_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram12_run0 0 0 9 10 (80068305231115) false).map Grid.toRows)
private def box30314_1_gram12_left : Option (Grid 12) := box30314_1_gram12_leftRows.map Grid.ofRows
private theorem box30314_1_gram12_left_eq : splitChild? row30314Orientation.signs box30314_1_gram12_run0 0 0 9 10 (80068305231115) false = box30314_1_gram12_left := by decide +kernel

private def box30314_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_1_gram12_run0 0 0 9 10 (80068305231115) true).map Grid.toRows)
private def box30314_1_gram12_right : Option (Grid 12) := box30314_1_gram12_rightRows.map Grid.ofRows
private theorem box30314_1_gram12_right_eq : splitChild? row30314Orientation.signs box30314_1_gram12_run0 0 0 9 10 (80068305231115) true = box30314_1_gram12_right := by decide +kernel

private def box30314_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram12_left.bind (run row30314Orientation.signs 26 0x82b6b2a6b2858675ba94829465a298a187a1a49142914271a25192514251a94175a972a971a921a982a672a591a5a295a19591a4))).map Grid.toRows)
private def box30314_1_gram13_run0 : Option (Grid 12) := box30314_1_gram13_run0Rows.map Grid.ofRows
private theorem box30314_1_gram13_run0_eq : (box30314_1_gram12_left.bind (run row30314Orientation.signs 26 0x82b6b2a6b2858675ba94829465a298a187a1a49142914271a25192514251a94175a972a971a921a982a672a591a5a295a19591a4)) = box30314_1_gram13_run0 := by decide +kernel

private theorem box30314_1_gram13_run : box30314_1_gram12_left.bind (run row30314Orientation.signs 26 0x82b6b2a6b2858675ba94829465a298a187a1a49142914271a25192514251a94175a972a971a921a982a672a591a5a295a19591a4) = box30314_1_gram13_run0 :=
  box30314_1_gram13_run0_eq

def box30314_1_gram13 : Tree 12 := .close 26 0x82b6b2a6b2858675ba94829465a298a187a1a49142914271a25192514251a94175a972a971a921a982a672a591a5a295a19591a4
private theorem box30314_1_gram13_checked : box30314_1_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box30314_1_gram13_run (by decide +kernel)

private def box30314_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_1_gram12_right.bind (run row30314Orientation.signs 21 0x932121303120218782b6b2967296329696b38793b293321063a831a8219893a782a6819486a9a39898a4))).map Grid.toRows)
private def box30314_1_gram14_run0 : Option (Grid 12) := box30314_1_gram14_run0Rows.map Grid.ofRows
private theorem box30314_1_gram14_run0_eq : (box30314_1_gram12_right.bind (run row30314Orientation.signs 21 0x932121303120218782b6b2967296329696b38793b293321063a831a8219893a782a6819486a9a39898a4)) = box30314_1_gram14_run0 := by decide +kernel

private theorem box30314_1_gram14_run : box30314_1_gram12_right.bind (run row30314Orientation.signs 21 0x932121303120218782b6b2967296329696b38793b293321063a831a8219893a782a6819486a9a39898a4) = box30314_1_gram14_run0 :=
  box30314_1_gram14_run0_eq

def box30314_1_gram14 : Tree 12 := .close 21 0x932121303120218782b6b2967296329696b38793b293321063a831a8219893a782a6819486a9a39898a4
private theorem box30314_1_gram14_checked : box30314_1_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box30314_1_gram14_run (by decide +kernel)

def box30314_1_gram12 : Tree 12 := .split 10 0x71a47195819486a97598a2958295a98591859184 9 10 (80068305231115) box30314_1_gram13 box30314_1_gram14
private theorem box30314_1_gram12_checked : box30314_1_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_1_gram12_run box30314_1_gram12_left_eq box30314_1_gram12_right_eq box30314_1_gram13_checked box30314_1_gram14_checked

def box30314_1_gram0 : Tree 12 := .split 0 0x0 8 9 (109603744591009) box30314_1_gram1 box30314_1_gram12
private theorem box30314_1_gram0_checked : box30314_1_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_1_start = true :=
  Tree.checkToFrom_split_eq box30314_1_gram0_run box30314_1_gram0_left_eq box30314_1_gram0_right_eq box30314_1_gram1_checked box30314_1_gram12_checked

def box30314_1 : CoherenceTree 12 := .box box30314_1_gram0

theorem box30314_1_checked : box30314_1.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30314_1_gram0)
    box30314_1_start_eq box30314_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
