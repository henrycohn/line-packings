module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11302_14_start : Option (Grid 12) := box11302_14_startRows.map Grid.ofRows
private theorem box11302_14_start_eq : (some (angleStart row11302Pattern row11302Cuts (208959985835573, 209329421742506))) = box11302_14_start := by decide +kernel

private def box11302_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_start.bind (run row11302Orientation.signs 6 0x321084a985b4654272612140))).map Grid.toRows)
private def box11302_14_gram0_run0 : Option (Grid 12) := box11302_14_gram0_run0Rows.map Grid.ofRows
private theorem box11302_14_gram0_run0_eq : (box11302_14_start.bind (run row11302Orientation.signs 6 0x321084a985b4654272612140)) = box11302_14_gram0_run0 := by decide +kernel

private theorem box11302_14_gram0_run : box11302_14_start.bind (run row11302Orientation.signs 6 0x321084a985b4654272612140) = box11302_14_gram0_run0 :=
  box11302_14_gram0_run0_eq

private def box11302_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram0_run0 0 0 3 6 (112143496955442) false).map Grid.toRows)
private def box11302_14_gram0_left : Option (Grid 12) := box11302_14_gram0_leftRows.map Grid.ofRows
private theorem box11302_14_gram0_left_eq : splitChild? row11302Orientation.signs box11302_14_gram0_run0 0 0 3 6 (112143496955442) false = box11302_14_gram0_left := by decide +kernel

private def box11302_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram0_run0 0 0 3 6 (112143496955442) true).map Grid.toRows)
private def box11302_14_gram0_right : Option (Grid 12) := box11302_14_gram0_rightRows.map Grid.ofRows
private theorem box11302_14_gram0_right_eq : splitChild? row11302Orientation.signs box11302_14_gram0_run0 0 0 3 6 (112143496955442) true = box11302_14_gram0_right := by decide +kernel

private def box11302_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_14_gram1_run0 : Option (Grid 12) := box11302_14_gram1_run0Rows.map Grid.ofRows
private theorem box11302_14_gram1_run0_eq : (box11302_14_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_14_gram1_run0 := by decide +kernel

private theorem box11302_14_gram1_run : box11302_14_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_14_gram1_run0 :=
  box11302_14_gram1_run0_eq

private def box11302_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram1_run0 0 0 3 4 (105567968823889) false).map Grid.toRows)
private def box11302_14_gram1_left : Option (Grid 12) := box11302_14_gram1_leftRows.map Grid.ofRows
private theorem box11302_14_gram1_left_eq : splitChild? row11302Orientation.signs box11302_14_gram1_run0 0 0 3 4 (105567968823889) false = box11302_14_gram1_left := by decide +kernel

private def box11302_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram1_run0 0 0 3 4 (105567968823889) true).map Grid.toRows)
private def box11302_14_gram1_right : Option (Grid 12) := box11302_14_gram1_rightRows.map Grid.ofRows
private theorem box11302_14_gram1_right_eq : splitChild? row11302Orientation.signs box11302_14_gram1_run0 0 0 3 4 (105567968823889) true = box11302_14_gram1_right := by decide +kernel

private theorem box11302_14_gram2_run : box11302_14_gram1_left.bind (run row11302Orientation.signs 0 0x0) = box11302_14_gram1_left :=
  run_from_zero row11302Orientation.signs 0 box11302_14_gram1_left

private def box11302_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram1_left 0 0 3 6 (70460929607076) false).map Grid.toRows)
private def box11302_14_gram2_left : Option (Grid 12) := box11302_14_gram2_leftRows.map Grid.ofRows
private theorem box11302_14_gram2_left_eq : splitChild? row11302Orientation.signs box11302_14_gram1_left 0 0 3 6 (70460929607076) false = box11302_14_gram2_left := by decide +kernel

private def box11302_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram1_left 0 0 3 6 (70460929607076) true).map Grid.toRows)
private def box11302_14_gram2_right : Option (Grid 12) := box11302_14_gram2_rightRows.map Grid.ofRows
private theorem box11302_14_gram2_right_eq : splitChild? row11302Orientation.signs box11302_14_gram1_left 0 0 3 6 (70460929607076) true = box11302_14_gram2_right := by decide +kernel

private def box11302_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram2_left.bind (run row11302Orientation.signs 2 0x84318163))).map Grid.toRows)
private def box11302_14_gram3_run0 : Option (Grid 12) := box11302_14_gram3_run0Rows.map Grid.ofRows
private theorem box11302_14_gram3_run0_eq : (box11302_14_gram2_left.bind (run row11302Orientation.signs 2 0x84318163)) = box11302_14_gram3_run0 := by decide +kernel

private theorem box11302_14_gram3_run : box11302_14_gram2_left.bind (run row11302Orientation.signs 2 0x84318163) = box11302_14_gram3_run0 :=
  box11302_14_gram3_run0_eq

private def box11302_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram3_run0 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11302_14_gram3_left : Option (Grid 12) := box11302_14_gram3_leftRows.map Grid.ofRows
private theorem box11302_14_gram3_left_eq : splitChild? row11302Orientation.signs box11302_14_gram3_run0 0 0 3 4 (67173165541299) false = box11302_14_gram3_left := by decide +kernel

private def box11302_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram3_run0 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11302_14_gram3_right : Option (Grid 12) := box11302_14_gram3_rightRows.map Grid.ofRows
private theorem box11302_14_gram3_right_eq : splitChild? row11302Orientation.signs box11302_14_gram3_run0 0 0 3 4 (67173165541299) true = box11302_14_gram3_right := by decide +kernel

private def box11302_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram3_left.bind (run row11302Orientation.signs 19 0x5432326121303210325421305398325485435342321053988543214053989364534284314031))).map Grid.toRows)
private def box11302_14_gram4_run0 : Option (Grid 12) := box11302_14_gram4_run0Rows.map Grid.ofRows
private theorem box11302_14_gram4_run0_eq : (box11302_14_gram3_left.bind (run row11302Orientation.signs 19 0x5432326121303210325421305398325485435342321053988543214053989364534284314031)) = box11302_14_gram4_run0 := by decide +kernel

private theorem box11302_14_gram4_run : box11302_14_gram3_left.bind (run row11302Orientation.signs 19 0x5432326121303210325421305398325485435342321053988543214053989364534284314031) = box11302_14_gram4_run0 :=
  box11302_14_gram4_run0_eq

def box11302_14_gram4 : Tree 12 := .close 19 0x5432326121303210325421305398325485435342321053988543214053989364534284314031
private theorem box11302_14_gram4_checked : box11302_14_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_14_gram4_run (by decide +kernel)

private def box11302_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram3_right.bind (run row11302Orientation.signs 8 0x53989384845085405340936450424031))).map Grid.toRows)
private def box11302_14_gram5_run0 : Option (Grid 12) := box11302_14_gram5_run0Rows.map Grid.ofRows
private theorem box11302_14_gram5_run0_eq : (box11302_14_gram3_right.bind (run row11302Orientation.signs 8 0x53989384845085405340936450424031)) = box11302_14_gram5_run0 := by decide +kernel

private theorem box11302_14_gram5_run : box11302_14_gram3_right.bind (run row11302Orientation.signs 8 0x53989384845085405340936450424031) = box11302_14_gram5_run0 :=
  box11302_14_gram5_run0_eq

def box11302_14_gram5 : Tree 12 := .close 8 0x53989384845085405340936450424031
private theorem box11302_14_gram5_checked : box11302_14_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_14_gram5_run (by decide +kernel)

def box11302_14_gram3 : Tree 12 := .split 2 0x84318163 3 4 (67173165541299) box11302_14_gram4 box11302_14_gram5
private theorem box11302_14_gram3_checked : box11302_14_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_14_gram3_run box11302_14_gram3_left_eq box11302_14_gram3_right_eq box11302_14_gram4_checked box11302_14_gram5_checked

private theorem box11302_14_gram6_run : box11302_14_gram2_right.bind (run row11302Orientation.signs 0 0x0) = box11302_14_gram2_right :=
  run_from_zero row11302Orientation.signs 0 box11302_14_gram2_right

private def box11302_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram2_right 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11302_14_gram6_left : Option (Grid 12) := box11302_14_gram6_leftRows.map Grid.ofRows
private theorem box11302_14_gram6_left_eq : splitChild? row11302Orientation.signs box11302_14_gram2_right 0 0 3 4 (67173165541299) false = box11302_14_gram6_left := by decide +kernel

private def box11302_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram2_right 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11302_14_gram6_right : Option (Grid 12) := box11302_14_gram6_rightRows.map Grid.ofRows
private theorem box11302_14_gram6_right_eq : splitChild? row11302Orientation.signs box11302_14_gram2_right 0 0 3 4 (67173165541299) true = box11302_14_gram6_right := by decide +kernel

private def box11302_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031))).map Grid.toRows)
private def box11302_14_gram7_run0 : Option (Grid 12) := box11302_14_gram7_run0Rows.map Grid.ofRows
private theorem box11302_14_gram7_run0_eq : (box11302_14_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031)) = box11302_14_gram7_run0 := by decide +kernel

private theorem box11302_14_gram7_run : box11302_14_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031) = box11302_14_gram7_run0 :=
  box11302_14_gram7_run0_eq

private def box11302_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram7_run0 0 0 3 6 (91302213281259) false).map Grid.toRows)
private def box11302_14_gram7_left : Option (Grid 12) := box11302_14_gram7_leftRows.map Grid.ofRows
private theorem box11302_14_gram7_left_eq : splitChild? row11302Orientation.signs box11302_14_gram7_run0 0 0 3 6 (91302213281259) false = box11302_14_gram7_left := by decide +kernel

private def box11302_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram7_run0 0 0 3 6 (91302213281259) true).map Grid.toRows)
private def box11302_14_gram7_right : Option (Grid 12) := box11302_14_gram7_rightRows.map Grid.ofRows
private theorem box11302_14_gram7_right_eq : splitChild? row11302Orientation.signs box11302_14_gram7_run0 0 0 3 6 (91302213281259) true = box11302_14_gram7_right := by decide +kernel

private def box11302_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram7_left.bind (run row11302Orientation.signs 32 0x516365435143435253425142543232614321213053983254856253428261326121303210539882953254856282618231213032105398829532548543654353429241823021303210539832548540213053983254854391438431539893648163))).map Grid.toRows)
private def box11302_14_gram8_run0 : Option (Grid 12) := box11302_14_gram8_run0Rows.map Grid.ofRows
private theorem box11302_14_gram8_run0_eq : (box11302_14_gram7_left.bind (run row11302Orientation.signs 32 0x516365435143435253425142543232614321213053983254856253428261326121303210539882953254856282618231213032105398829532548543654353429241823021303210539832548540213053983254854391438431539893648163)) = box11302_14_gram8_run0 := by decide +kernel

private def box11302_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram8_run0.bind (run row11302Orientation.signs 16 0x5163654351434352534251425432326143212130539832548562534282613261))).map Grid.toRows)
private def box11302_14_gram8_run32 : Option (Grid 12) := box11302_14_gram8_run32Rows.map Grid.ofRows
private theorem box11302_14_gram8_run32_eq : (box11302_14_gram8_run0.bind (run row11302Orientation.signs 16 0x5163654351434352534251425432326143212130539832548562534282613261)) = box11302_14_gram8_run32 := by decide +kernel

private theorem box11302_14_gram8_run : box11302_14_gram7_left.bind (run row11302Orientation.signs 48 0x516365435143435253425142543232614321213053983254856253428261326121303210539882953254856282618231213032105398829532548543654353429241823021303210539832548540213053983254854391438431539893648163) = box11302_14_gram8_run32 :=
  run_from_eq row11302Orientation.signs 32 16 0x516365435143435253425142543232614321213053983254856253428261326121303210539882953254856282618231213032105398829532548543654353429241823021303210539832548540213053983254854391438431539893648163 box11302_14_gram8_run0_eq (box11302_14_gram8_run32_eq)

def box11302_14_gram8 : Tree 12 := .close 48 0x516365435143435253425142543232614321213053983254856253428261326121303210539882953254856282618231213032105398829532548543654353429241823021303210539832548540213053983254854391438431539893648163
private theorem box11302_14_gram8_checked : box11302_14_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11302_14_gram8_run (by decide +kernel)

private theorem box11302_14_gram9_run : box11302_14_gram7_right.bind (run row11302Orientation.signs 0 0x0) = box11302_14_gram7_right :=
  run_from_zero row11302Orientation.signs 0 box11302_14_gram7_right

private def box11302_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram7_right 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11302_14_gram9_left : Option (Grid 12) := box11302_14_gram9_leftRows.map Grid.ofRows
private theorem box11302_14_gram9_left_eq : splitChild? row11302Orientation.signs box11302_14_gram7_right 0 0 3 4 (47975763900004) false = box11302_14_gram9_left := by decide +kernel

private def box11302_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram7_right 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11302_14_gram9_right : Option (Grid 12) := box11302_14_gram9_rightRows.map Grid.ofRows
private theorem box11302_14_gram9_right_eq : splitChild? row11302Orientation.signs box11302_14_gram7_right 0 0 3 4 (47975763900004) true = box11302_14_gram9_right := by decide +kernel

private def box11302_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram9_left.bind (run row11302Orientation.signs 32 0x216561545183516365438162435253425142653254328231652142302130512032108295325485435043514292412130539832548493854332405398936491438143534284314031))).map Grid.toRows)
private def box11302_14_gram10_run0 : Option (Grid 12) := box11302_14_gram10_run0Rows.map Grid.ofRows
private theorem box11302_14_gram10_run0_eq : (box11302_14_gram9_left.bind (run row11302Orientation.signs 32 0x216561545183516365438162435253425142653254328231652142302130512032108295325485435043514292412130539832548493854332405398936491438143534284314031)) = box11302_14_gram10_run0 := by decide +kernel

private def box11302_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram10_run0.bind (run row11302Orientation.signs 4 0x2165615451835163))).map Grid.toRows)
private def box11302_14_gram10_run32 : Option (Grid 12) := box11302_14_gram10_run32Rows.map Grid.ofRows
private theorem box11302_14_gram10_run32_eq : (box11302_14_gram10_run0.bind (run row11302Orientation.signs 4 0x2165615451835163)) = box11302_14_gram10_run32 := by decide +kernel

private theorem box11302_14_gram10_run : box11302_14_gram9_left.bind (run row11302Orientation.signs 36 0x216561545183516365438162435253425142653254328231652142302130512032108295325485435043514292412130539832548493854332405398936491438143534284314031) = box11302_14_gram10_run32 :=
  run_from_eq row11302Orientation.signs 32 4 0x216561545183516365438162435253425142653254328231652142302130512032108295325485435043514292412130539832548493854332405398936491438143534284314031 box11302_14_gram10_run0_eq (box11302_14_gram10_run32_eq)

def box11302_14_gram10 : Tree 12 := .close 36 0x216561545183516365438162435253425142653254328231652142302130512032108295325485435043514292412130539832548493854332405398936491438143534284314031
private theorem box11302_14_gram10_checked : box11302_14_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box11302_14_gram10_run (by decide +kernel)

private def box11302_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031))).map Grid.toRows)
private def box11302_14_gram11_run0 : Option (Grid 12) := box11302_14_gram11_run0Rows.map Grid.ofRows
private theorem box11302_14_gram11_run0_eq : (box11302_14_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031)) = box11302_14_gram11_run0 := by decide +kernel

private theorem box11302_14_gram11_run : box11302_14_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031) = box11302_14_gram11_run0 :=
  box11302_14_gram11_run0_eq

def box11302_14_gram11 : Tree 12 := .close 5 0x54305398936450424031
private theorem box11302_14_gram11_checked : box11302_14_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box11302_14_gram11_run (by decide +kernel)

def box11302_14_gram9 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11302_14_gram10 box11302_14_gram11
private theorem box11302_14_gram9_checked : box11302_14_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box11302_14_gram9_run box11302_14_gram9_left_eq box11302_14_gram9_right_eq box11302_14_gram10_checked box11302_14_gram11_checked

def box11302_14_gram7 : Tree 12 := .split 6 0x534232108540214050424031 3 6 (91302213281259) box11302_14_gram8 box11302_14_gram9
private theorem box11302_14_gram7_checked : box11302_14_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box11302_14_gram7_run box11302_14_gram7_left_eq box11302_14_gram7_right_eq box11302_14_gram8_checked box11302_14_gram9_checked

private def box11302_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram6_right.bind (run row11302Orientation.signs 15 0x806260424280824082308295426392436032845085403240936450424031))).map Grid.toRows)
private def box11302_14_gram12_run0 : Option (Grid 12) := box11302_14_gram12_run0Rows.map Grid.ofRows
private theorem box11302_14_gram12_run0_eq : (box11302_14_gram6_right.bind (run row11302Orientation.signs 15 0x806260424280824082308295426392436032845085403240936450424031)) = box11302_14_gram12_run0 := by decide +kernel

private theorem box11302_14_gram12_run : box11302_14_gram6_right.bind (run row11302Orientation.signs 15 0x806260424280824082308295426392436032845085403240936450424031) = box11302_14_gram12_run0 :=
  box11302_14_gram12_run0_eq

def box11302_14_gram12 : Tree 12 := .close 15 0x806260424280824082308295426392436032845085403240936450424031
private theorem box11302_14_gram12_checked : box11302_14_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_14_gram12_run (by decide +kernel)

def box11302_14_gram6 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11302_14_gram7 box11302_14_gram12
private theorem box11302_14_gram6_checked : box11302_14_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_14_gram6_run box11302_14_gram6_left_eq box11302_14_gram6_right_eq box11302_14_gram7_checked box11302_14_gram12_checked

def box11302_14_gram2 : Tree 12 := .split 0 0x0 3 6 (70460929607076) box11302_14_gram3 box11302_14_gram6
private theorem box11302_14_gram2_checked : box11302_14_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_14_gram2_run box11302_14_gram2_left_eq box11302_14_gram2_right_eq box11302_14_gram3_checked box11302_14_gram6_checked

private def box11302_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_14_gram13_run0 : Option (Grid 12) := box11302_14_gram13_run0Rows.map Grid.ofRows
private theorem box11302_14_gram13_run0_eq : (box11302_14_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_14_gram13_run0 := by decide +kernel

private theorem box11302_14_gram13_run : box11302_14_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_14_gram13_run0 :=
  box11302_14_gram13_run0_eq

def box11302_14_gram13 : Tree 12 := .close 1 0x3041
private theorem box11302_14_gram13_checked : box11302_14_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_14_gram13_run (by decide +kernel)

def box11302_14_gram1 : Tree 12 := .split 1 0x5362 3 4 (105567968823889) box11302_14_gram2 box11302_14_gram13
private theorem box11302_14_gram1_checked : box11302_14_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_14_gram1_run box11302_14_gram1_left_eq box11302_14_gram1_right_eq box11302_14_gram2_checked box11302_14_gram13_checked

private def box11302_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram0_right.bind (run row11302Orientation.signs 4 0x5362321021303261))).map Grid.toRows)
private def box11302_14_gram14_run0 : Option (Grid 12) := box11302_14_gram14_run0Rows.map Grid.ofRows
private theorem box11302_14_gram14_run0_eq : (box11302_14_gram0_right.bind (run row11302Orientation.signs 4 0x5362321021303261)) = box11302_14_gram14_run0 := by decide +kernel

private theorem box11302_14_gram14_run : box11302_14_gram0_right.bind (run row11302Orientation.signs 4 0x5362321021303261) = box11302_14_gram14_run0 :=
  box11302_14_gram14_run0_eq

private def box11302_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram14_run0 0 0 3 4 (73466208390839) false).map Grid.toRows)
private def box11302_14_gram14_left : Option (Grid 12) := box11302_14_gram14_leftRows.map Grid.ofRows
private theorem box11302_14_gram14_left_eq : splitChild? row11302Orientation.signs box11302_14_gram14_run0 0 0 3 4 (73466208390839) false = box11302_14_gram14_left := by decide +kernel

private def box11302_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram14_run0 0 0 3 4 (73466208390839) true).map Grid.toRows)
private def box11302_14_gram14_right : Option (Grid 12) := box11302_14_gram14_rightRows.map Grid.ofRows
private theorem box11302_14_gram14_right_eq : splitChild? row11302Orientation.signs box11302_14_gram14_run0 0 0 3 4 (73466208390839) true = box11302_14_gram14_right := by decide +kernel

private def box11302_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram14_left.bind (run row11302Orientation.signs 3 0x908363949364))).map Grid.toRows)
private def box11302_14_gram15_run0 : Option (Grid 12) := box11302_14_gram15_run0Rows.map Grid.ofRows
private theorem box11302_14_gram15_run0_eq : (box11302_14_gram14_left.bind (run row11302Orientation.signs 3 0x908363949364)) = box11302_14_gram15_run0 := by decide +kernel

private theorem box11302_14_gram15_run : box11302_14_gram14_left.bind (run row11302Orientation.signs 3 0x908363949364) = box11302_14_gram15_run0 :=
  box11302_14_gram15_run0_eq

private def box11302_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram15_run0 0 0 3 6 (136380016240259) false).map Grid.toRows)
private def box11302_14_gram15_left : Option (Grid 12) := box11302_14_gram15_leftRows.map Grid.ofRows
private theorem box11302_14_gram15_left_eq : splitChild? row11302Orientation.signs box11302_14_gram15_run0 0 0 3 6 (136380016240259) false = box11302_14_gram15_left := by decide +kernel

private def box11302_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram15_run0 0 0 3 6 (136380016240259) true).map Grid.toRows)
private def box11302_14_gram15_right : Option (Grid 12) := box11302_14_gram15_rightRows.map Grid.ofRows
private theorem box11302_14_gram15_right_eq : splitChild? row11302Orientation.signs box11302_14_gram15_run0 0 0 3 6 (136380016240259) true = box11302_14_gram15_right := by decide +kernel

private def box11302_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram15_left.bind (run row11302Orientation.signs 3 0xa07370636031))).map Grid.toRows)
private def box11302_14_gram16_run0 : Option (Grid 12) := box11302_14_gram16_run0Rows.map Grid.ofRows
private theorem box11302_14_gram16_run0_eq : (box11302_14_gram15_left.bind (run row11302Orientation.signs 3 0xa07370636031)) = box11302_14_gram16_run0 := by decide +kernel

private theorem box11302_14_gram16_run : box11302_14_gram15_left.bind (run row11302Orientation.signs 3 0xa07370636031) = box11302_14_gram16_run0 :=
  box11302_14_gram16_run0_eq

private def box11302_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram16_run0 0 0 3 4 (51122285324774) false).map Grid.toRows)
private def box11302_14_gram16_left : Option (Grid 12) := box11302_14_gram16_leftRows.map Grid.ofRows
private theorem box11302_14_gram16_left_eq : splitChild? row11302Orientation.signs box11302_14_gram16_run0 0 0 3 4 (51122285324774) false = box11302_14_gram16_left := by decide +kernel

private def box11302_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram16_run0 0 0 3 4 (51122285324774) true).map Grid.toRows)
private def box11302_14_gram16_right : Option (Grid 12) := box11302_14_gram16_rightRows.map Grid.ofRows
private theorem box11302_14_gram16_right_eq : splitChild? row11302Orientation.signs box11302_14_gram16_run0 0 0 3 4 (51122285324774) true = box11302_14_gram16_right := by decide +kernel

private def box11302_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram16_left.bind (run row11302Orientation.signs 8 0x32108295924385402130326450424031))).map Grid.toRows)
private def box11302_14_gram17_run0 : Option (Grid 12) := box11302_14_gram17_run0Rows.map Grid.ofRows
private theorem box11302_14_gram17_run0_eq : (box11302_14_gram16_left.bind (run row11302Orientation.signs 8 0x32108295924385402130326450424031)) = box11302_14_gram17_run0 := by decide +kernel

private theorem box11302_14_gram17_run : box11302_14_gram16_left.bind (run row11302Orientation.signs 8 0x32108295924385402130326450424031) = box11302_14_gram17_run0 :=
  box11302_14_gram17_run0_eq

private def box11302_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram17_run0 0 0 3 6 (124261756597850) false).map Grid.toRows)
private def box11302_14_gram17_left : Option (Grid 12) := box11302_14_gram17_leftRows.map Grid.ofRows
private theorem box11302_14_gram17_left_eq : splitChild? row11302Orientation.signs box11302_14_gram17_run0 0 0 3 6 (124261756597850) false = box11302_14_gram17_left := by decide +kernel

private def box11302_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram17_run0 0 0 3 6 (124261756597850) true).map Grid.toRows)
private def box11302_14_gram17_right : Option (Grid 12) := box11302_14_gram17_rightRows.map Grid.ofRows
private theorem box11302_14_gram17_right_eq : splitChild? row11302Orientation.signs box11302_14_gram17_run0 0 0 3 6 (124261756597850) true = box11302_14_gram17_right := by decide +kernel

private def box11302_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram17_left.bind (run row11302Orientation.signs 5 0x21303254534253989364))).map Grid.toRows)
private def box11302_14_gram18_run0 : Option (Grid 12) := box11302_14_gram18_run0Rows.map Grid.ofRows
private theorem box11302_14_gram18_run0_eq : (box11302_14_gram17_left.bind (run row11302Orientation.signs 5 0x21303254534253989364)) = box11302_14_gram18_run0 := by decide +kernel

private theorem box11302_14_gram18_run : box11302_14_gram17_left.bind (run row11302Orientation.signs 5 0x21303254534253989364) = box11302_14_gram18_run0 :=
  box11302_14_gram18_run0_eq

private def box11302_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram18_run0 0 0 3 4 (39950323791742) false).map Grid.toRows)
private def box11302_14_gram18_left : Option (Grid 12) := box11302_14_gram18_leftRows.map Grid.ofRows
private theorem box11302_14_gram18_left_eq : splitChild? row11302Orientation.signs box11302_14_gram18_run0 0 0 3 4 (39950323791742) false = box11302_14_gram18_left := by decide +kernel

private def box11302_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_14_gram18_run0 0 0 3 4 (39950323791742) true).map Grid.toRows)
private def box11302_14_gram18_right : Option (Grid 12) := box11302_14_gram18_rightRows.map Grid.ofRows
private theorem box11302_14_gram18_right_eq : splitChild? row11302Orientation.signs box11302_14_gram18_run0 0 0 3 4 (39950323791742) true = box11302_14_gram18_right := by decide +kernel

private def box11302_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram18_left.bind (run row11302Orientation.signs 11 0x31203254543253989364325442638543534284313210))).map Grid.toRows)
private def box11302_14_gram19_run0 : Option (Grid 12) := box11302_14_gram19_run0Rows.map Grid.ofRows
private theorem box11302_14_gram19_run0_eq : (box11302_14_gram18_left.bind (run row11302Orientation.signs 11 0x31203254543253989364325442638543534284313210)) = box11302_14_gram19_run0 := by decide +kernel

private theorem box11302_14_gram19_run : box11302_14_gram18_left.bind (run row11302Orientation.signs 11 0x31203254543253989364325442638543534284313210) = box11302_14_gram19_run0 :=
  box11302_14_gram19_run0_eq

def box11302_14_gram19 : Tree 12 := .close 11 0x31203254543253989364325442638543534284313210
private theorem box11302_14_gram19_checked : box11302_14_gram19.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11302_14_gram19_run (by decide +kernel)

private def box11302_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram18_right.bind (run row11302Orientation.signs 5 0x54305398936450424031))).map Grid.toRows)
private def box11302_14_gram20_run0 : Option (Grid 12) := box11302_14_gram20_run0Rows.map Grid.ofRows
private theorem box11302_14_gram20_run0_eq : (box11302_14_gram18_right.bind (run row11302Orientation.signs 5 0x54305398936450424031)) = box11302_14_gram20_run0 := by decide +kernel

private theorem box11302_14_gram20_run : box11302_14_gram18_right.bind (run row11302Orientation.signs 5 0x54305398936450424031) = box11302_14_gram20_run0 :=
  box11302_14_gram20_run0_eq

def box11302_14_gram20 : Tree 12 := .close 5 0x54305398936450424031
private theorem box11302_14_gram20_checked : box11302_14_gram20.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box11302_14_gram20_run (by decide +kernel)

def box11302_14_gram18 : Tree 12 := .split 5 0x21303254534253989364 3 4 (39950323791742) box11302_14_gram19 box11302_14_gram20
private theorem box11302_14_gram18_checked : box11302_14_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box11302_14_gram18_run box11302_14_gram18_left_eq box11302_14_gram18_right_eq box11302_14_gram19_checked box11302_14_gram20_checked

private def box11302_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram17_right.bind (run row11302Orientation.signs 32 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b98553848273426380637063854360826032842121703260873086308295538471837083827372638063706385436082534251428231842187302130512032105098829553847083426380637063854360829062534282318421213032108295426385436082534284212130321082954263854260328231213032108295924390438542826184318231213053989364326460838763846342638163))).map Grid.toRows)
private def box11302_14_gram21_run0 : Option (Grid 12) := box11302_14_gram21_run0Rows.map Grid.ofRows
private theorem box11302_14_gram21_run0_eq : (box11302_14_gram17_right.bind (run row11302Orientation.signs 32 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b98553848273426380637063854360826032842121703260873086308295538471837083827372638063706385436082534251428231842187302130512032105098829553847083426380637063854360829062534282318421213032108295426385436082534284212130321082954263854260328231213032108295924390438542826184318231213053989364326460838763846342638163)) = box11302_14_gram21_run0 := by decide +kernel

private def box11302_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram21_run0.bind (run row11302Orientation.signs 32 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b985538482734263806370638543608260328421217032608730863082955384718370838273726380637063854360825342514282318421873021305120321050988295538470834263806370638543608290625342823184212130))).map Grid.toRows)
private def box11302_14_gram21_run32 : Option (Grid 12) := box11302_14_gram21_run32Rows.map Grid.ofRows
private theorem box11302_14_gram21_run32_eq : (box11302_14_gram21_run0.bind (run row11302Orientation.signs 32 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b985538482734263806370638543608260328421217032608730863082955384718370838273726380637063854360825342514282318421873021305120321050988295538470834263806370638543608290625342823184212130)) = box11302_14_gram21_run32 := by decide +kernel

private def box11302_14_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram21_run32.bind (run row11302Orientation.signs 32 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b9855384827342638063706385436082603284212170326087308630))).map Grid.toRows)
private def box11302_14_gram21_run64 : Option (Grid 12) := box11302_14_gram21_run64Rows.map Grid.ofRows
private theorem box11302_14_gram21_run64_eq : (box11302_14_gram21_run32.bind (run row11302Orientation.signs 32 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b9855384827342638063706385436082603284212170326087308630)) = box11302_14_gram21_run64 := by decide +kernel

private def box11302_14_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram21_run64.bind (run row11302Orientation.signs 32 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b183))).map Grid.toRows)
private def box11302_14_gram21_run96 : Option (Grid 12) := box11302_14_gram21_run96Rows.map Grid.ofRows
private theorem box11302_14_gram21_run96_eq : (box11302_14_gram21_run64.bind (run row11302Orientation.signs 32 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b183)) = box11302_14_gram21_run96 := by decide +kernel

private def box11302_14_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram21_run96.bind (run row11302Orientation.signs 7 0xb182b172b1528132b271b7213260))).map Grid.toRows)
private def box11302_14_gram21_run128 : Option (Grid 12) := box11302_14_gram21_run128Rows.map Grid.ofRows
private theorem box11302_14_gram21_run128_eq : (box11302_14_gram21_run96.bind (run row11302Orientation.signs 7 0xb182b172b1528132b271b7213260)) = box11302_14_gram21_run128 := by decide +kernel

private theorem box11302_14_gram21_run : box11302_14_gram17_right.bind (run row11302Orientation.signs 135 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b98553848273426380637063854360826032842121703260873086308295538471837083827372638063706385436082534251428231842187302130512032105098829553847083426380637063854360829062534282318421213032108295426385436082534284212130321082954263854260328231213032108295924390438542826184318231213053989364326460838763846342638163) = box11302_14_gram21_run128 :=
  run_from_eq row11302Orientation.signs 32 103 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b98553848273426380637063854360826032842121703260873086308295538471837083827372638063706385436082534251428231842187302130512032105098829553847083426380637063854360829062534282318421213032108295426385436082534284212130321082954263854260328231213032108295924390438542826184318231213053989364326460838763846342638163 box11302_14_gram21_run0_eq (run_from_eq row11302Orientation.signs 32 71 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b985538482734263806370638543608260328421217032608730863082955384718370838273726380637063854360825342514282318421873021305120321050988295538470834263806370638543608290625342823184212130 box11302_14_gram21_run32_eq (run_from_eq row11302Orientation.signs 32 39 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b9855384827342638063706385436082603284212170326087308630 box11302_14_gram21_run64_eq (run_from_eq row11302Orientation.signs 32 7 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b183 box11302_14_gram21_run96_eq (box11302_14_gram21_run128_eq))))

def box11302_14_gram21 : Tree 12 := .close 135 0xb182b172b1528132b271b72132602130b12032108295b285b0a4718351838273726381538543b182608284525342514260327261b25184215421326087308130613021303210a09782955384b1835183708382734263806370638543608253426032842132608730863021303210b3988295b98553848273426380637063854360826032842121703260873086308295538471837083827372638063706385436082534251428231842187302130512032105098829553847083426380637063854360829062534282318421213032108295426385436082534284212130321082954263854260328231213032108295924390438542826184318231213053989364326460838763846342638163
private theorem box11302_14_gram21_checked : box11302_14_gram21.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box11302_14_gram21_run (by decide +kernel)

def box11302_14_gram17 : Tree 12 := .split 8 0x32108295924385402130326450424031 3 6 (124261756597850) box11302_14_gram18 box11302_14_gram21
private theorem box11302_14_gram17_checked : box11302_14_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box11302_14_gram17_run box11302_14_gram17_left_eq box11302_14_gram17_right_eq box11302_14_gram18_checked box11302_14_gram21_checked

private def box11302_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_14_gram22_run0 : Option (Grid 12) := box11302_14_gram22_run0Rows.map Grid.ofRows
private theorem box11302_14_gram22_run0_eq : (box11302_14_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_14_gram22_run0 := by decide +kernel

private theorem box11302_14_gram22_run : box11302_14_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_14_gram22_run0 :=
  box11302_14_gram22_run0_eq

def box11302_14_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11302_14_gram22_checked : box11302_14_gram22.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box11302_14_gram22_run (by decide +kernel)

def box11302_14_gram16 : Tree 12 := .split 3 0xa07370636031 3 4 (51122285324774) box11302_14_gram17 box11302_14_gram22
private theorem box11302_14_gram16_checked : box11302_14_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box11302_14_gram16_run box11302_14_gram16_left_eq box11302_14_gram16_right_eq box11302_14_gram17_checked box11302_14_gram22_checked

private def box11302_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram15_right.bind (run row11302Orientation.signs 30 0x813282412130321082953264854242618241842143216130213032108295326485426032924182418231432121303210326460838463916381632163))).map Grid.toRows)
private def box11302_14_gram23_run0 : Option (Grid 12) := box11302_14_gram23_run0Rows.map Grid.ofRows
private theorem box11302_14_gram23_run0_eq : (box11302_14_gram15_right.bind (run row11302Orientation.signs 30 0x813282412130321082953264854242618241842143216130213032108295326485426032924182418231432121303210326460838463916381632163)) = box11302_14_gram23_run0 := by decide +kernel

private theorem box11302_14_gram23_run : box11302_14_gram15_right.bind (run row11302Orientation.signs 30 0x813282412130321082953264854242618241842143216130213032108295326485426032924182418231432121303210326460838463916381632163) = box11302_14_gram23_run0 :=
  box11302_14_gram23_run0_eq

def box11302_14_gram23 : Tree 12 := .close 30 0x813282412130321082953264854242618241842143216130213032108295326485426032924182418231432121303210326460838463916381632163
private theorem box11302_14_gram23_checked : box11302_14_gram23.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11302_14_gram23_run (by decide +kernel)

def box11302_14_gram15 : Tree 12 := .split 3 0x908363949364 3 6 (136380016240259) box11302_14_gram16 box11302_14_gram23
private theorem box11302_14_gram15_checked : box11302_14_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box11302_14_gram15_run box11302_14_gram15_left_eq box11302_14_gram15_right_eq box11302_14_gram16_checked box11302_14_gram23_checked

private def box11302_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_14_gram14_right.bind (run row11302Orientation.signs 3 0x312032644362))).map Grid.toRows)
private def box11302_14_gram24_run0 : Option (Grid 12) := box11302_14_gram24_run0Rows.map Grid.ofRows
private theorem box11302_14_gram24_run0_eq : (box11302_14_gram14_right.bind (run row11302Orientation.signs 3 0x312032644362)) = box11302_14_gram24_run0 := by decide +kernel

private theorem box11302_14_gram24_run : box11302_14_gram14_right.bind (run row11302Orientation.signs 3 0x312032644362) = box11302_14_gram24_run0 :=
  box11302_14_gram24_run0_eq

def box11302_14_gram24 : Tree 12 := .close 3 0x312032644362
private theorem box11302_14_gram24_checked : box11302_14_gram24.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box11302_14_gram24_run (by decide +kernel)

def box11302_14_gram14 : Tree 12 := .split 4 0x5362321021303261 3 4 (73466208390839) box11302_14_gram15 box11302_14_gram24
private theorem box11302_14_gram14_checked : box11302_14_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_14_gram14_run box11302_14_gram14_left_eq box11302_14_gram14_right_eq box11302_14_gram15_checked box11302_14_gram24_checked

def box11302_14_gram0 : Tree 12 := .split 6 0x321084a985b4654272612140 3 6 (112143496955442) box11302_14_gram1 box11302_14_gram14
private theorem box11302_14_gram0_checked : box11302_14_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_14_start = true :=
  Tree.checkToFrom_split_eq box11302_14_gram0_run box11302_14_gram0_left_eq box11302_14_gram0_right_eq box11302_14_gram1_checked box11302_14_gram14_checked

def box11302_14 : CoherenceTree 12 := .box box11302_14_gram0

theorem box11302_14_checked : box11302_14.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11302_14_gram0)
    box11302_14_start_eq box11302_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
