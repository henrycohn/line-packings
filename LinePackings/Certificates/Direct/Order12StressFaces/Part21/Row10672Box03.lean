module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box10672_3_start : Option (Grid 12) := box10672_3_startRows.map Grid.ofRows
private theorem box10672_3_start_eq : (some (angleStart row10672Pattern row10672Cuts (204896190859312, 205265626766245))) = box10672_3_start := by decide +kernel

private def box10672_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_start.bind (run row10672Orientation.signs 12 0x403121304310321040312130431032104031213090834391))).map Grid.toRows)
private def box10672_3_gram0_run0 : Option (Grid 12) := box10672_3_gram0_run0Rows.map Grid.ofRows
private theorem box10672_3_gram0_run0_eq : (box10672_3_start.bind (run row10672Orientation.signs 12 0x403121304310321040312130431032104031213090834391)) = box10672_3_gram0_run0 := by decide +kernel

private theorem box10672_3_gram0_run : box10672_3_start.bind (run row10672Orientation.signs 12 0x403121304310321040312130431032104031213090834391) = box10672_3_gram0_run0 :=
  box10672_3_gram0_run0_eq

private def box10672_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram0_run0 0 0 1 10 (113378073571005) false).map Grid.toRows)
private def box10672_3_gram0_left : Option (Grid 12) := box10672_3_gram0_leftRows.map Grid.ofRows
private theorem box10672_3_gram0_left_eq : splitChild? row10672Orientation.signs box10672_3_gram0_run0 0 0 1 10 (113378073571005) false = box10672_3_gram0_left := by decide +kernel

private def box10672_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram0_run0 0 0 1 10 (113378073571005) true).map Grid.toRows)
private def box10672_3_gram0_right : Option (Grid 12) := box10672_3_gram0_rightRows.map Grid.ofRows
private theorem box10672_3_gram0_right_eq : splitChild? row10672Orientation.signs box10672_3_gram0_run0 0 0 1 10 (113378073571005) true = box10672_3_gram0_right := by decide +kernel

private def box10672_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram0_left.bind (run row10672Orientation.signs 13 0x81434310a041403143104031431064a8403143104031a7214310))).map Grid.toRows)
private def box10672_3_gram1_run0 : Option (Grid 12) := box10672_3_gram1_run0Rows.map Grid.ofRows
private theorem box10672_3_gram1_run0_eq : (box10672_3_gram0_left.bind (run row10672Orientation.signs 13 0x81434310a041403143104031431064a8403143104031a7214310)) = box10672_3_gram1_run0 := by decide +kernel

private theorem box10672_3_gram1_run : box10672_3_gram0_left.bind (run row10672Orientation.signs 13 0x81434310a041403143104031431064a8403143104031a7214310) = box10672_3_gram1_run0 :=
  box10672_3_gram1_run0_eq

private def box10672_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram1_run0 0 0 1 8 (148818808883647) false).map Grid.toRows)
private def box10672_3_gram1_left : Option (Grid 12) := box10672_3_gram1_leftRows.map Grid.ofRows
private theorem box10672_3_gram1_left_eq : splitChild? row10672Orientation.signs box10672_3_gram1_run0 0 0 1 8 (148818808883647) false = box10672_3_gram1_left := by decide +kernel

private def box10672_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram1_run0 0 0 1 8 (148818808883647) true).map Grid.toRows)
private def box10672_3_gram1_right : Option (Grid 12) := box10672_3_gram1_rightRows.map Grid.ofRows
private theorem box10672_3_gram1_right_eq : splitChild? row10672Orientation.signs box10672_3_gram1_run0 0 0 1 8 (148818808883647) true = box10672_3_gram1_right := by decide +kernel

private def box10672_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram1_left.bind (run row10672Orientation.signs 13 0x40988094906292a1a97180414031a1849184814360a24381a081))).map Grid.toRows)
private def box10672_3_gram2_run0 : Option (Grid 12) := box10672_3_gram2_run0Rows.map Grid.ofRows
private theorem box10672_3_gram2_run0_eq : (box10672_3_gram1_left.bind (run row10672Orientation.signs 13 0x40988094906292a1a97180414031a1849184814360a24381a081)) = box10672_3_gram2_run0 := by decide +kernel

private theorem box10672_3_gram2_run : box10672_3_gram1_left.bind (run row10672Orientation.signs 13 0x40988094906292a1a97180414031a1849184814360a24381a081) = box10672_3_gram2_run0 :=
  box10672_3_gram2_run0_eq

def box10672_3_gram2 : Tree 12 := .close 13 0x40988094906292a1a97180414031a1849184814360a24381a081
private theorem box10672_3_gram2_checked : box10672_3_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_3_gram2_run (by decide +kernel)

private def box10672_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram1_right.bind (run row10672Orientation.signs 3 0x719343919184))).map Grid.toRows)
private def box10672_3_gram3_run0 : Option (Grid 12) := box10672_3_gram3_run0Rows.map Grid.ofRows
private theorem box10672_3_gram3_run0_eq : (box10672_3_gram1_right.bind (run row10672Orientation.signs 3 0x719343919184)) = box10672_3_gram3_run0 := by decide +kernel

private theorem box10672_3_gram3_run : box10672_3_gram1_right.bind (run row10672Orientation.signs 3 0x719343919184) = box10672_3_gram3_run0 :=
  box10672_3_gram3_run0_eq

private def box10672_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram3_run0 0 0 1 10 (67434296973385) false).map Grid.toRows)
private def box10672_3_gram3_left : Option (Grid 12) := box10672_3_gram3_leftRows.map Grid.ofRows
private theorem box10672_3_gram3_left_eq : splitChild? row10672Orientation.signs box10672_3_gram3_run0 0 0 1 10 (67434296973385) false = box10672_3_gram3_left := by decide +kernel

private def box10672_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram3_run0 0 0 1 10 (67434296973385) true).map Grid.toRows)
private def box10672_3_gram3_right : Option (Grid 12) := box10672_3_gram3_rightRows.map Grid.ofRows
private theorem box10672_3_gram3_right_eq : splitChild? row10672Orientation.signs box10672_3_gram3_run0 0 0 1 10 (67434296973385) true = box10672_3_gram3_right := by decide +kernel

private def box10672_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram3_left.bind (run row10672Orientation.signs 12 0x32103276217672a1637161a9619761a4a97164a9a791a971))).map Grid.toRows)
private def box10672_3_gram4_run0 : Option (Grid 12) := box10672_3_gram4_run0Rows.map Grid.ofRows
private theorem box10672_3_gram4_run0_eq : (box10672_3_gram3_left.bind (run row10672Orientation.signs 12 0x32103276217672a1637161a9619761a4a97164a9a791a971)) = box10672_3_gram4_run0 := by decide +kernel

private theorem box10672_3_gram4_run : box10672_3_gram3_left.bind (run row10672Orientation.signs 12 0x32103276217672a1637161a9619761a4a97164a9a791a971) = box10672_3_gram4_run0 :=
  box10672_3_gram4_run0_eq

def box10672_3_gram4 : Tree 12 := .close 12 0x32103276217672a1637161a9619761a4a97164a9a791a971
private theorem box10672_3_gram4_checked : box10672_3_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box10672_3_gram4_run (by decide +kernel)

private def box10672_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram3_right.bind (run row10672Orientation.signs 4 0xa7914310a0414031))).map Grid.toRows)
private def box10672_3_gram5_run0 : Option (Grid 12) := box10672_3_gram5_run0Rows.map Grid.ofRows
private theorem box10672_3_gram5_run0_eq : (box10672_3_gram3_right.bind (run row10672Orientation.signs 4 0xa7914310a0414031)) = box10672_3_gram5_run0 := by decide +kernel

private theorem box10672_3_gram5_run : box10672_3_gram3_right.bind (run row10672Orientation.signs 4 0xa7914310a0414031) = box10672_3_gram5_run0 :=
  box10672_3_gram5_run0_eq

private def box10672_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram5_run0 0 0 1 8 (177042217824946) false).map Grid.toRows)
private def box10672_3_gram5_left : Option (Grid 12) := box10672_3_gram5_leftRows.map Grid.ofRows
private theorem box10672_3_gram5_left_eq : splitChild? row10672Orientation.signs box10672_3_gram5_run0 0 0 1 8 (177042217824946) false = box10672_3_gram5_left := by decide +kernel

private def box10672_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram5_run0 0 0 1 8 (177042217824946) true).map Grid.toRows)
private def box10672_3_gram5_right : Option (Grid 12) := box10672_3_gram5_rightRows.map Grid.ofRows
private theorem box10672_3_gram5_right_eq : splitChild? row10672Orientation.signs box10672_3_gram5_run0 0 0 1 8 (177042217824946) true = box10672_3_gram5_right := by decide +kernel

private def box10672_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram5_left.bind (run row10672Orientation.signs 32 0x43104098809490629231403132a02140431060a886949384a391a971a341403142a04310649774937193a7917491a9714031431093847193748387914391403191844381a0818031))).map Grid.toRows)
private def box10672_3_gram6_run0 : Option (Grid 12) := box10672_3_gram6_run0Rows.map Grid.ofRows
private theorem box10672_3_gram6_run0_eq : (box10672_3_gram5_left.bind (run row10672Orientation.signs 32 0x43104098809490629231403132a02140431060a886949384a391a971a341403142a04310649774937193a7917491a9714031431093847193748387914391403191844381a0818031)) = box10672_3_gram6_run0 := by decide +kernel

private def box10672_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram6_run0.bind (run row10672Orientation.signs 4 0x4310409880949062))).map Grid.toRows)
private def box10672_3_gram6_run32 : Option (Grid 12) := box10672_3_gram6_run32Rows.map Grid.ofRows
private theorem box10672_3_gram6_run32_eq : (box10672_3_gram6_run0.bind (run row10672Orientation.signs 4 0x4310409880949062)) = box10672_3_gram6_run32 := by decide +kernel

private theorem box10672_3_gram6_run : box10672_3_gram5_left.bind (run row10672Orientation.signs 36 0x43104098809490629231403132a02140431060a886949384a391a971a341403142a04310649774937193a7917491a9714031431093847193748387914391403191844381a0818031) = box10672_3_gram6_run32 :=
  run_from_eq row10672Orientation.signs 32 4 0x43104098809490629231403132a02140431060a886949384a391a971a341403142a04310649774937193a7917491a9714031431093847193748387914391403191844381a0818031 box10672_3_gram6_run0_eq (box10672_3_gram6_run32_eq)

def box10672_3_gram6 : Tree 12 := .close 36 0x43104098809490629231403132a02140431060a886949384a391a971a341403142a04310649774937193a7917491a9714031431093847193748387914391403191844381a0818031
private theorem box10672_3_gram6_checked : box10672_3_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box10672_3_gram6_run (by decide +kernel)

private def box10672_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram5_right.bind (run row10672Orientation.signs 32 0x21767254749342937193748387a172a187917591749192319580213051204210321061a921a9619797a6a29661a4a194719392a1a7914391a971a94190315198918443818031))).map Grid.toRows)
private def box10672_3_gram7_run0 : Option (Grid 12) := box10672_3_gram7_run0Rows.map Grid.ofRows
private theorem box10672_3_gram7_run0_eq : (box10672_3_gram5_right.bind (run row10672Orientation.signs 32 0x21767254749342937193748387a172a187917591749192319580213051204210321061a921a9619797a6a29661a4a194719392a1a7914391a971a94190315198918443818031)) = box10672_3_gram7_run0 := by decide +kernel

private def box10672_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram7_run0.bind (run row10672Orientation.signs 3 0x217672547493))).map Grid.toRows)
private def box10672_3_gram7_run32 : Option (Grid 12) := box10672_3_gram7_run32Rows.map Grid.ofRows
private theorem box10672_3_gram7_run32_eq : (box10672_3_gram7_run0.bind (run row10672Orientation.signs 3 0x217672547493)) = box10672_3_gram7_run32 := by decide +kernel

private theorem box10672_3_gram7_run : box10672_3_gram5_right.bind (run row10672Orientation.signs 35 0x21767254749342937193748387a172a187917591749192319580213051204210321061a921a9619797a6a29661a4a194719392a1a7914391a971a94190315198918443818031) = box10672_3_gram7_run32 :=
  run_from_eq row10672Orientation.signs 32 3 0x21767254749342937193748387a172a187917591749192319580213051204210321061a921a9619797a6a29661a4a194719392a1a7914391a971a94190315198918443818031 box10672_3_gram7_run0_eq (box10672_3_gram7_run32_eq)

def box10672_3_gram7 : Tree 12 := .close 35 0x21767254749342937193748387a172a187917591749192319580213051204210321061a921a9619797a6a29661a4a194719392a1a7914391a971a94190315198918443818031
private theorem box10672_3_gram7_checked : box10672_3_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box10672_3_gram7_run (by decide +kernel)

def box10672_3_gram5 : Tree 12 := .split 4 0xa7914310a0414031 1 8 (177042217824946) box10672_3_gram6 box10672_3_gram7
private theorem box10672_3_gram5_checked : box10672_3_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_3_gram5_run box10672_3_gram5_left_eq box10672_3_gram5_right_eq box10672_3_gram6_checked box10672_3_gram7_checked

def box10672_3_gram3 : Tree 12 := .split 3 0x719343919184 1 10 (67434296973385) box10672_3_gram4 box10672_3_gram5
private theorem box10672_3_gram3_checked : box10672_3_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_3_gram3_run box10672_3_gram3_left_eq box10672_3_gram3_right_eq box10672_3_gram4_checked box10672_3_gram5_checked

def box10672_3_gram1 : Tree 12 := .split 13 0x81434310a041403143104031431064a8403143104031a7214310 1 8 (148818808883647) box10672_3_gram2 box10672_3_gram3
private theorem box10672_3_gram1_checked : box10672_3_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_3_gram1_run box10672_3_gram1_left_eq box10672_3_gram1_right_eq box10672_3_gram2_checked box10672_3_gram3_checked

private def box10672_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram0_right.bind (run row10672Orientation.signs 2 0x81434310))).map Grid.toRows)
private def box10672_3_gram8_run0 : Option (Grid 12) := box10672_3_gram8_run0Rows.map Grid.ofRows
private theorem box10672_3_gram8_run0_eq : (box10672_3_gram0_right.bind (run row10672Orientation.signs 2 0x81434310)) = box10672_3_gram8_run0 := by decide +kernel

private theorem box10672_3_gram8_run : box10672_3_gram0_right.bind (run row10672Orientation.signs 2 0x81434310) = box10672_3_gram8_run0 :=
  box10672_3_gram8_run0_eq

private def box10672_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram8_run0 0 0 1 8 (148818808883647) false).map Grid.toRows)
private def box10672_3_gram8_left : Option (Grid 12) := box10672_3_gram8_leftRows.map Grid.ofRows
private theorem box10672_3_gram8_left_eq : splitChild? row10672Orientation.signs box10672_3_gram8_run0 0 0 1 8 (148818808883647) false = box10672_3_gram8_left := by decide +kernel

private def box10672_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram8_run0 0 0 1 8 (148818808883647) true).map Grid.toRows)
private def box10672_3_gram8_right : Option (Grid 12) := box10672_3_gram8_rightRows.map Grid.ofRows
private theorem box10672_3_gram8_right_eq : splitChild? row10672Orientation.signs box10672_3_gram8_run0 0 0 1 8 (148818808883647) true = box10672_3_gram8_right := by decide +kernel

private def box10672_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_3_gram9_run0 : Option (Grid 12) := box10672_3_gram9_run0Rows.map Grid.ofRows
private theorem box10672_3_gram9_run0_eq : (box10672_3_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_3_gram9_run0 := by decide +kernel

private theorem box10672_3_gram9_run : box10672_3_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_3_gram9_run0 :=
  box10672_3_gram9_run0_eq

def box10672_3_gram9 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_3_gram9_checked : box10672_3_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_3_gram9_run (by decide +kernel)

private theorem box10672_3_gram10_run : box10672_3_gram8_right.bind (run row10672Orientation.signs 0 0x0) = box10672_3_gram8_right :=
  run_from_zero row10672Orientation.signs 0 box10672_3_gram8_right

private def box10672_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram8_right 0 0 1 10 (159321850168625) false).map Grid.toRows)
private def box10672_3_gram10_left : Option (Grid 12) := box10672_3_gram10_leftRows.map Grid.ofRows
private theorem box10672_3_gram10_left_eq : splitChild? row10672Orientation.signs box10672_3_gram8_right 0 0 1 10 (159321850168625) false = box10672_3_gram10_left := by decide +kernel

private def box10672_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram8_right 0 0 1 10 (159321850168625) true).map Grid.toRows)
private def box10672_3_gram10_right : Option (Grid 12) := box10672_3_gram10_rightRows.map Grid.ofRows
private theorem box10672_3_gram10_right_eq : splitChild? row10672Orientation.signs box10672_3_gram8_right 0 0 1 10 (159321850168625) true = box10672_3_gram10_right := by decide +kernel

private theorem box10672_3_gram11_run : box10672_3_gram10_left.bind (run row10672Orientation.signs 0 0x0) = box10672_3_gram10_left :=
  run_from_zero row10672Orientation.signs 0 box10672_3_gram10_left

private def box10672_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram10_left 0 0 1 8 (177042217824946) false).map Grid.toRows)
private def box10672_3_gram11_left : Option (Grid 12) := box10672_3_gram11_leftRows.map Grid.ofRows
private theorem box10672_3_gram11_left_eq : splitChild? row10672Orientation.signs box10672_3_gram10_left 0 0 1 8 (177042217824946) false = box10672_3_gram11_left := by decide +kernel

private def box10672_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram10_left 0 0 1 8 (177042217824946) true).map Grid.toRows)
private def box10672_3_gram11_right : Option (Grid 12) := box10672_3_gram11_rightRows.map Grid.ofRows
private theorem box10672_3_gram11_right_eq : splitChild? row10672Orientation.signs box10672_3_gram10_left 0 0 1 8 (177042217824946) true = box10672_3_gram11_right := by decide +kernel

private def box10672_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram11_left.bind (run row10672Orientation.signs 28 0x932121303210217661a432949384719364a27291927142a02140431061a8429664a29271403142a043104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_3_gram12_run0 : Option (Grid 12) := box10672_3_gram12_run0Rows.map Grid.ofRows
private theorem box10672_3_gram12_run0_eq : (box10672_3_gram11_left.bind (run row10672Orientation.signs 28 0x932121303210217661a432949384719364a27291927142a02140431061a8429664a29271403142a043104391a081a0414031918443818031)) = box10672_3_gram12_run0 := by decide +kernel

private theorem box10672_3_gram12_run : box10672_3_gram11_left.bind (run row10672Orientation.signs 28 0x932121303210217661a432949384719364a27291927142a02140431061a8429664a29271403142a043104391a081a0414031918443818031) = box10672_3_gram12_run0 :=
  box10672_3_gram12_run0_eq

def box10672_3_gram12 : Tree 12 := .close 28 0x932121303210217661a432949384719364a27291927142a02140431061a8429664a29271403142a043104391a081a0414031918443818031
private theorem box10672_3_gram12_checked : box10672_3_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box10672_3_gram12_run (by decide +kernel)

private def box10672_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram11_right.bind (run row10672Orientation.signs 2 0x71939184))).map Grid.toRows)
private def box10672_3_gram13_run0 : Option (Grid 12) := box10672_3_gram13_run0Rows.map Grid.ofRows
private theorem box10672_3_gram13_run0_eq : (box10672_3_gram11_right.bind (run row10672Orientation.signs 2 0x71939184)) = box10672_3_gram13_run0 := by decide +kernel

private theorem box10672_3_gram13_run : box10672_3_gram11_right.bind (run row10672Orientation.signs 2 0x71939184) = box10672_3_gram13_run0 :=
  box10672_3_gram13_run0_eq

private def box10672_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram13_run0 0 0 1 10 (136349961869815) false).map Grid.toRows)
private def box10672_3_gram13_left : Option (Grid 12) := box10672_3_gram13_leftRows.map Grid.ofRows
private theorem box10672_3_gram13_left_eq : splitChild? row10672Orientation.signs box10672_3_gram13_run0 0 0 1 10 (136349961869815) false = box10672_3_gram13_left := by decide +kernel

private def box10672_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram13_run0 0 0 1 10 (136349961869815) true).map Grid.toRows)
private def box10672_3_gram13_right : Option (Grid 12) := box10672_3_gram13_rightRows.map Grid.ofRows
private theorem box10672_3_gram13_right_eq : splitChild? row10672Orientation.signs box10672_3_gram13_run0 0 0 1 10 (136349961869815) true = box10672_3_gram13_right := by decide +kernel

private def box10672_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram13_left.bind (run row10672Orientation.signs 6 0x91a7719397a1a791a971a941))).map Grid.toRows)
private def box10672_3_gram14_run0 : Option (Grid 12) := box10672_3_gram14_run0Rows.map Grid.ofRows
private theorem box10672_3_gram14_run0_eq : (box10672_3_gram13_left.bind (run row10672Orientation.signs 6 0x91a7719397a1a791a971a941)) = box10672_3_gram14_run0 := by decide +kernel

private theorem box10672_3_gram14_run : box10672_3_gram13_left.bind (run row10672Orientation.signs 6 0x91a7719397a1a791a971a941) = box10672_3_gram14_run0 :=
  box10672_3_gram14_run0_eq

def box10672_3_gram14 : Tree 12 := .close 6 0x91a7719397a1a791a971a941
private theorem box10672_3_gram14_checked : box10672_3_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box10672_3_gram14_run (by decide +kernel)

private def box10672_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram13_right.bind (run row10672Orientation.signs 8 0x321032a921a992a3a391a941a981a841))).map Grid.toRows)
private def box10672_3_gram15_run0 : Option (Grid 12) := box10672_3_gram15_run0Rows.map Grid.ofRows
private theorem box10672_3_gram15_run0_eq : (box10672_3_gram13_right.bind (run row10672Orientation.signs 8 0x321032a921a992a3a391a941a981a841)) = box10672_3_gram15_run0 := by decide +kernel

private theorem box10672_3_gram15_run : box10672_3_gram13_right.bind (run row10672Orientation.signs 8 0x321032a921a992a3a391a941a981a841) = box10672_3_gram15_run0 :=
  box10672_3_gram15_run0_eq

def box10672_3_gram15 : Tree 12 := .close 8 0x321032a921a992a3a391a941a981a841
private theorem box10672_3_gram15_checked : box10672_3_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box10672_3_gram15_run (by decide +kernel)

def box10672_3_gram13 : Tree 12 := .split 2 0x71939184 1 10 (136349961869815) box10672_3_gram14 box10672_3_gram15
private theorem box10672_3_gram13_checked : box10672_3_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box10672_3_gram13_run box10672_3_gram13_left_eq box10672_3_gram13_right_eq box10672_3_gram14_checked box10672_3_gram15_checked

def box10672_3_gram11 : Tree 12 := .split 0 0x0 1 8 (177042217824946) box10672_3_gram12 box10672_3_gram13
private theorem box10672_3_gram11_checked : box10672_3_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box10672_3_gram11_run box10672_3_gram11_left_eq box10672_3_gram11_right_eq box10672_3_gram12_checked box10672_3_gram13_checked

private def box10672_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram10_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_3_gram16_run0 : Option (Grid 12) := box10672_3_gram16_run0Rows.map Grid.ofRows
private theorem box10672_3_gram16_run0_eq : (box10672_3_gram10_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_3_gram16_run0 := by decide +kernel

private theorem box10672_3_gram16_run : box10672_3_gram10_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_3_gram16_run0 :=
  box10672_3_gram16_run0_eq

private def box10672_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram16_run0 0 0 1 8 (177042217824946) false).map Grid.toRows)
private def box10672_3_gram16_left : Option (Grid 12) := box10672_3_gram16_leftRows.map Grid.ofRows
private theorem box10672_3_gram16_left_eq : splitChild? row10672Orientation.signs box10672_3_gram16_run0 0 0 1 8 (177042217824946) false = box10672_3_gram16_left := by decide +kernel

private def box10672_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_3_gram16_run0 0 0 1 8 (177042217824946) true).map Grid.toRows)
private def box10672_3_gram16_right : Option (Grid 12) := box10672_3_gram16_rightRows.map Grid.ofRows
private theorem box10672_3_gram16_right_eq : splitChild? row10672Orientation.signs box10672_3_gram16_run0 0 0 1 8 (177042217824946) true = box10672_3_gram16_right := by decide +kernel

private def box10672_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram16_left.bind (run row10672Orientation.signs 18 0x312032a921a9938492a3a943a391a341a980431090844031431043914031918443818031))).map Grid.toRows)
private def box10672_3_gram17_run0 : Option (Grid 12) := box10672_3_gram17_run0Rows.map Grid.ofRows
private theorem box10672_3_gram17_run0_eq : (box10672_3_gram16_left.bind (run row10672Orientation.signs 18 0x312032a921a9938492a3a943a391a341a980431090844031431043914031918443818031)) = box10672_3_gram17_run0 := by decide +kernel

private theorem box10672_3_gram17_run : box10672_3_gram16_left.bind (run row10672Orientation.signs 18 0x312032a921a9938492a3a943a391a341a980431090844031431043914031918443818031) = box10672_3_gram17_run0 :=
  box10672_3_gram17_run0_eq

def box10672_3_gram17 : Tree 12 := .close 18 0x312032a921a9938492a3a943a391a341a980431090844031431043914031918443818031
private theorem box10672_3_gram17_checked : box10672_3_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box10672_3_gram17_run (by decide +kernel)

private def box10672_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram16_right.bind (run row10672Orientation.signs 32 0xa390a940a340a92093104310409880949062a0429271725142a021a060a842966054a04265716498429661a451a4869492717251a54142a061a864988694649751a45084759174917451a541a3414031743051a4719370934391743190315198918443818031))).map Grid.toRows)
private def box10672_3_gram18_run0 : Option (Grid 12) := box10672_3_gram18_run0Rows.map Grid.ofRows
private theorem box10672_3_gram18_run0_eq : (box10672_3_gram16_right.bind (run row10672Orientation.signs 32 0xa390a940a340a92093104310409880949062a0429271725142a021a060a842966054a04265716498429661a451a4869492717251a54142a061a864988694649751a45084759174917451a541a3414031743051a4719370934391743190315198918443818031)) = box10672_3_gram18_run0 := by decide +kernel

private def box10672_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_3_gram18_run0.bind (run row10672Orientation.signs 19 0xa390a940a340a92093104310409880949062a0429271725142a021a060a842966054a0426571))).map Grid.toRows)
private def box10672_3_gram18_run32 : Option (Grid 12) := box10672_3_gram18_run32Rows.map Grid.ofRows
private theorem box10672_3_gram18_run32_eq : (box10672_3_gram18_run0.bind (run row10672Orientation.signs 19 0xa390a940a340a92093104310409880949062a0429271725142a021a060a842966054a0426571)) = box10672_3_gram18_run32 := by decide +kernel

private theorem box10672_3_gram18_run : box10672_3_gram16_right.bind (run row10672Orientation.signs 51 0xa390a940a340a92093104310409880949062a0429271725142a021a060a842966054a04265716498429661a451a4869492717251a54142a061a864988694649751a45084759174917451a541a3414031743051a4719370934391743190315198918443818031) = box10672_3_gram18_run32 :=
  run_from_eq row10672Orientation.signs 32 19 0xa390a940a340a92093104310409880949062a0429271725142a021a060a842966054a04265716498429661a451a4869492717251a54142a061a864988694649751a45084759174917451a541a3414031743051a4719370934391743190315198918443818031 box10672_3_gram18_run0_eq (box10672_3_gram18_run32_eq)

def box10672_3_gram18 : Tree 12 := .close 51 0xa390a940a340a92093104310409880949062a0429271725142a021a060a842966054a04265716498429661a451a4869492717251a54142a061a864988694649751a45084759174917451a541a3414031743051a4719370934391743190315198918443818031
private theorem box10672_3_gram18_checked : box10672_3_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box10672_3_gram18_run (by decide +kernel)

def box10672_3_gram16 : Tree 12 := .split 1 0xa041 1 8 (177042217824946) box10672_3_gram17 box10672_3_gram18
private theorem box10672_3_gram16_checked : box10672_3_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_3_gram16_run box10672_3_gram16_left_eq box10672_3_gram16_right_eq box10672_3_gram17_checked box10672_3_gram18_checked

def box10672_3_gram10 : Tree 12 := .split 0 0x0 1 10 (159321850168625) box10672_3_gram11 box10672_3_gram16
private theorem box10672_3_gram10_checked : box10672_3_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box10672_3_gram10_run box10672_3_gram10_left_eq box10672_3_gram10_right_eq box10672_3_gram11_checked box10672_3_gram16_checked

def box10672_3_gram8 : Tree 12 := .split 2 0x81434310 1 8 (148818808883647) box10672_3_gram9 box10672_3_gram10
private theorem box10672_3_gram8_checked : box10672_3_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_3_gram8_run box10672_3_gram8_left_eq box10672_3_gram8_right_eq box10672_3_gram9_checked box10672_3_gram10_checked

def box10672_3_gram0 : Tree 12 := .split 12 0x403121304310321040312130431032104031213090834391 1 10 (113378073571005) box10672_3_gram1 box10672_3_gram8
private theorem box10672_3_gram0_checked : box10672_3_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_3_start = true :=
  Tree.checkToFrom_split_eq box10672_3_gram0_run box10672_3_gram0_left_eq box10672_3_gram0_right_eq box10672_3_gram1_checked box10672_3_gram8_checked

def box10672_3 : CoherenceTree 12 := .box box10672_3_gram0

theorem box10672_3_checked : box10672_3.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box10672_3_gram0)
    box10672_3_start_eq box10672_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
