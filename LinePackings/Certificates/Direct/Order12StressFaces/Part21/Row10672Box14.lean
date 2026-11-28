module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box10672_14_start : Option (Grid 12) := box10672_14_startRows.map Grid.ofRows
private theorem box10672_14_start_eq : (some (angleStart row10672Pattern row10672Cuts (208959985835573, 209329421742506))) = box10672_14_start := by decide +kernel

private def box10672_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_start.bind (run row10672Orientation.signs 8 0x2130321064a543919041403121303210))).map Grid.toRows)
private def box10672_14_gram0_run0 : Option (Grid 12) := box10672_14_gram0_run0Rows.map Grid.ofRows
private theorem box10672_14_gram0_run0_eq : (box10672_14_start.bind (run row10672Orientation.signs 8 0x2130321064a543919041403121303210)) = box10672_14_gram0_run0 := by decide +kernel

private theorem box10672_14_gram0_run : box10672_14_start.bind (run row10672Orientation.signs 8 0x2130321064a543919041403121303210) = box10672_14_gram0_run0 :=
  box10672_14_gram0_run0_eq

private def box10672_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram0_run0 0 0 1 10 (121023470286590) false).map Grid.toRows)
private def box10672_14_gram0_left : Option (Grid 12) := box10672_14_gram0_leftRows.map Grid.ofRows
private theorem box10672_14_gram0_left_eq : splitChild? row10672Orientation.signs box10672_14_gram0_run0 0 0 1 10 (121023470286590) false = box10672_14_gram0_left := by decide +kernel

private def box10672_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram0_run0 0 0 1 10 (121023470286590) true).map Grid.toRows)
private def box10672_14_gram0_right : Option (Grid 12) := box10672_14_gram0_rightRows.map Grid.ofRows
private theorem box10672_14_gram0_right_eq : splitChild? row10672Orientation.signs box10672_14_gram0_run0 0 0 1 10 (121023470286590) true = box10672_14_gram0_right := by decide +kernel

private def box10672_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031))).map Grid.toRows)
private def box10672_14_gram1_run0 : Option (Grid 12) := box10672_14_gram1_run0Rows.map Grid.ofRows
private theorem box10672_14_gram1_run0_eq : (box10672_14_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031)) = box10672_14_gram1_run0 := by decide +kernel

private theorem box10672_14_gram1_run : box10672_14_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031) = box10672_14_gram1_run0 :=
  box10672_14_gram1_run0_eq

private def box10672_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram1_run0 0 0 1 8 (153861990869123) false).map Grid.toRows)
private def box10672_14_gram1_left : Option (Grid 12) := box10672_14_gram1_leftRows.map Grid.ofRows
private theorem box10672_14_gram1_left_eq : splitChild? row10672Orientation.signs box10672_14_gram1_run0 0 0 1 8 (153861990869123) false = box10672_14_gram1_left := by decide +kernel

private def box10672_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram1_run0 0 0 1 8 (153861990869123) true).map Grid.toRows)
private def box10672_14_gram1_right : Option (Grid 12) := box10672_14_gram1_rightRows.map Grid.ofRows
private theorem box10672_14_gram1_right_eq : splitChild? row10672Orientation.signs box10672_14_gram1_run0 0 0 1 8 (153861990869123) true = box10672_14_gram1_right := by decide +kernel

private def box10672_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_14_gram2_run0 : Option (Grid 12) := box10672_14_gram2_run0Rows.map Grid.ofRows
private theorem box10672_14_gram2_run0_eq : (box10672_14_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_14_gram2_run0 := by decide +kernel

private theorem box10672_14_gram2_run : box10672_14_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_14_gram2_run0 :=
  box10672_14_gram2_run0_eq

def box10672_14_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_14_gram2_checked : box10672_14_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram2_run (by decide +kernel)

private def box10672_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram1_right.bind (run row10672Orientation.signs 3 0x403143919184))).map Grid.toRows)
private def box10672_14_gram3_run0 : Option (Grid 12) := box10672_14_gram3_run0Rows.map Grid.ofRows
private theorem box10672_14_gram3_run0_eq : (box10672_14_gram1_right.bind (run row10672Orientation.signs 3 0x403143919184)) = box10672_14_gram3_run0 := by decide +kernel

private theorem box10672_14_gram3_run : box10672_14_gram1_right.bind (run row10672Orientation.signs 3 0x403143919184) = box10672_14_gram3_run0 :=
  box10672_14_gram3_run0_eq

private def box10672_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram3_run0 0 0 1 10 (76870494558632) false).map Grid.toRows)
private def box10672_14_gram3_left : Option (Grid 12) := box10672_14_gram3_leftRows.map Grid.ofRows
private theorem box10672_14_gram3_left_eq : splitChild? row10672Orientation.signs box10672_14_gram3_run0 0 0 1 10 (76870494558632) false = box10672_14_gram3_left := by decide +kernel

private def box10672_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram3_run0 0 0 1 10 (76870494558632) true).map Grid.toRows)
private def box10672_14_gram3_right : Option (Grid 12) := box10672_14_gram3_rightRows.map Grid.ofRows
private theorem box10672_14_gram3_right_eq : splitChild? row10672Orientation.signs box10672_14_gram3_run0 0 0 1 10 (76870494558632) true = box10672_14_gram3_right := by decide +kernel

private def box10672_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram3_left.bind (run row10672Orientation.signs 7 0x431040314310a341a04140314310))).map Grid.toRows)
private def box10672_14_gram4_run0 : Option (Grid 12) := box10672_14_gram4_run0Rows.map Grid.ofRows
private theorem box10672_14_gram4_run0_eq : (box10672_14_gram3_left.bind (run row10672Orientation.signs 7 0x431040314310a341a04140314310)) = box10672_14_gram4_run0 := by decide +kernel

private theorem box10672_14_gram4_run : box10672_14_gram3_left.bind (run row10672Orientation.signs 7 0x431040314310a341a04140314310) = box10672_14_gram4_run0 :=
  box10672_14_gram4_run0_eq

private def box10672_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram4_run0 0 0 1 8 (181595706305814) false).map Grid.toRows)
private def box10672_14_gram4_left : Option (Grid 12) := box10672_14_gram4_leftRows.map Grid.ofRows
private theorem box10672_14_gram4_left_eq : splitChild? row10672Orientation.signs box10672_14_gram4_run0 0 0 1 8 (181595706305814) false = box10672_14_gram4_left := by decide +kernel

private def box10672_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram4_run0 0 0 1 8 (181595706305814) true).map Grid.toRows)
private def box10672_14_gram4_right : Option (Grid 12) := box10672_14_gram4_rightRows.map Grid.ofRows
private theorem box10672_14_gram4_right_eq : splitChild? row10672Orientation.signs box10672_14_gram4_run0 0 0 1 8 (181595706305814) true = box10672_14_gram4_right := by decide +kernel

private def box10672_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram4_left.bind (run row10672Orientation.signs 32 0xa810a096a076809470936072906270919231903132a07290213060a8a894a394a094809493847093906272a1a97192319031403132a021304310a39493847193a791403132a04310a394938471934031431060a886949384a0814031431064a9a8944391a9414031918460a24381a0818031))).map Grid.toRows)
private def box10672_14_gram5_run0 : Option (Grid 12) := box10672_14_gram5_run0Rows.map Grid.ofRows
private theorem box10672_14_gram5_run0_eq : (box10672_14_gram4_left.bind (run row10672Orientation.signs 32 0xa810a096a076809470936072906270919231903132a07290213060a8a894a394a094809493847093906272a1a97192319031403132a021304310a39493847193a791403132a04310a394938471934031431060a886949384a0814031431064a9a8944391a9414031918460a24381a0818031)) = box10672_14_gram5_run0 := by decide +kernel

private def box10672_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram5_run0.bind (run row10672Orientation.signs 25 0xa810a096a076809470936072906270919231903132a07290213060a8a894a394a094809493847093906272a1a97192319031))).map Grid.toRows)
private def box10672_14_gram5_run32 : Option (Grid 12) := box10672_14_gram5_run32Rows.map Grid.ofRows
private theorem box10672_14_gram5_run32_eq : (box10672_14_gram5_run0.bind (run row10672Orientation.signs 25 0xa810a096a076809470936072906270919231903132a07290213060a8a894a394a094809493847093906272a1a97192319031)) = box10672_14_gram5_run32 := by decide +kernel

private theorem box10672_14_gram5_run : box10672_14_gram4_left.bind (run row10672Orientation.signs 57 0xa810a096a076809470936072906270919231903132a07290213060a8a894a394a094809493847093906272a1a97192319031403132a021304310a39493847193a791403132a04310a394938471934031431060a886949384a0814031431064a9a8944391a9414031918460a24381a0818031) = box10672_14_gram5_run32 :=
  run_from_eq row10672Orientation.signs 32 25 0xa810a096a076809470936072906270919231903132a07290213060a8a894a394a094809493847093906272a1a97192319031403132a021304310a39493847193a791403132a04310a394938471934031431060a886949384a0814031431064a9a8944391a9414031918460a24381a0818031 box10672_14_gram5_run0_eq (box10672_14_gram5_run32_eq)

def box10672_14_gram5 : Tree 12 := .close 57 0xa810a096a076809470936072906270919231903132a07290213060a8a894a394a094809493847093906272a1a97192319031403132a021304310a39493847193a791403132a04310a394938471934031431060a886949384a0814031431064a9a8944391a9414031918460a24381a0818031
private theorem box10672_14_gram5_checked : box10672_14_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram5_run (by decide +kernel)

private def box10672_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram4_right.bind (run row10672Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10672_14_gram6_run0 : Option (Grid 12) := box10672_14_gram6_run0Rows.map Grid.ofRows
private theorem box10672_14_gram6_run0_eq : (box10672_14_gram4_right.bind (run row10672Orientation.signs 1 0x9184)) = box10672_14_gram6_run0 := by decide +kernel

private theorem box10672_14_gram6_run : box10672_14_gram4_right.bind (run row10672Orientation.signs 1 0x9184) = box10672_14_gram6_run0 :=
  box10672_14_gram6_run0_eq

private def box10672_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram6_run0 0 0 1 10 (54794006694653) false).map Grid.toRows)
private def box10672_14_gram6_left : Option (Grid 12) := box10672_14_gram6_leftRows.map Grid.ofRows
private theorem box10672_14_gram6_left_eq : splitChild? row10672Orientation.signs box10672_14_gram6_run0 0 0 1 10 (54794006694653) false = box10672_14_gram6_left := by decide +kernel

private def box10672_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram6_run0 0 0 1 10 (54794006694653) true).map Grid.toRows)
private def box10672_14_gram6_right : Option (Grid 12) := box10672_14_gram6_rightRows.map Grid.ofRows
private theorem box10672_14_gram6_right_eq : splitChild? row10672Orientation.signs box10672_14_gram6_run0 0 0 1 10 (54794006694653) true = box10672_14_gram6_right := by decide +kernel

private def box10672_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram6_left.bind (run row10672Orientation.signs 9 0x3120217672a161a9a971619761a4a791a941))).map Grid.toRows)
private def box10672_14_gram7_run0 : Option (Grid 12) := box10672_14_gram7_run0Rows.map Grid.ofRows
private theorem box10672_14_gram7_run0_eq : (box10672_14_gram6_left.bind (run row10672Orientation.signs 9 0x3120217672a161a9a971619761a4a791a941)) = box10672_14_gram7_run0 := by decide +kernel

private theorem box10672_14_gram7_run : box10672_14_gram6_left.bind (run row10672Orientation.signs 9 0x3120217672a161a9a971619761a4a791a941) = box10672_14_gram7_run0 :=
  box10672_14_gram7_run0_eq

def box10672_14_gram7 : Tree 12 := .close 9 0x3120217672a161a9a971619761a4a791a941
private theorem box10672_14_gram7_checked : box10672_14_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram7_run (by decide +kernel)

private def box10672_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram6_right.bind (run row10672Orientation.signs 16 0x61a9a894a971a29687a192a1a791a391a971619797a661a4a894a791a941a041))).map Grid.toRows)
private def box10672_14_gram8_run0 : Option (Grid 12) := box10672_14_gram8_run0Rows.map Grid.ofRows
private theorem box10672_14_gram8_run0_eq : (box10672_14_gram6_right.bind (run row10672Orientation.signs 16 0x61a9a894a971a29687a192a1a791a391a971619797a661a4a894a791a941a041)) = box10672_14_gram8_run0 := by decide +kernel

private theorem box10672_14_gram8_run : box10672_14_gram6_right.bind (run row10672Orientation.signs 16 0x61a9a894a971a29687a192a1a791a391a971619797a661a4a894a791a941a041) = box10672_14_gram8_run0 :=
  box10672_14_gram8_run0_eq

private def box10672_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram8_run0 0 0 1 8 (195462564024160) false).map Grid.toRows)
private def box10672_14_gram8_left : Option (Grid 12) := box10672_14_gram8_leftRows.map Grid.ofRows
private theorem box10672_14_gram8_left_eq : splitChild? row10672Orientation.signs box10672_14_gram8_run0 0 0 1 8 (195462564024160) false = box10672_14_gram8_left := by decide +kernel

private def box10672_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram8_run0 0 0 1 8 (195462564024160) true).map Grid.toRows)
private def box10672_14_gram8_right : Option (Grid 12) := box10672_14_gram8_rightRows.map Grid.ofRows
private theorem box10672_14_gram8_right_eq : splitChild? row10672Orientation.signs box10672_14_gram8_run0 0 0 1 8 (195462564024160) true = box10672_14_gram8_right := by decide +kernel

private def box10672_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram8_left.bind (run row10672Orientation.signs 14 0x43104098906243919231403132a060a8918493814381a08186718031))).map Grid.toRows)
private def box10672_14_gram9_run0 : Option (Grid 12) := box10672_14_gram9_run0Rows.map Grid.ofRows
private theorem box10672_14_gram9_run0_eq : (box10672_14_gram8_left.bind (run row10672Orientation.signs 14 0x43104098906243919231403132a060a8918493814381a08186718031)) = box10672_14_gram9_run0 := by decide +kernel

private theorem box10672_14_gram9_run : box10672_14_gram8_left.bind (run row10672Orientation.signs 14 0x43104098906243919231403132a060a8918493814381a08186718031) = box10672_14_gram9_run0 :=
  box10672_14_gram9_run0_eq

def box10672_14_gram9 : Tree 12 := .close 14 0x43104098906243919231403132a060a8918493814381a08186718031
private theorem box10672_14_gram9_checked : box10672_14_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram9_run (by decide +kernel)

private def box10672_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram8_right.bind (run row10672Orientation.signs 24 0x932132a021a0a38091a7a296a096a8947193906297a192a1a7919381a971a9419031215060a851989184a08186718031))).map Grid.toRows)
private def box10672_14_gram10_run0 : Option (Grid 12) := box10672_14_gram10_run0Rows.map Grid.ofRows
private theorem box10672_14_gram10_run0_eq : (box10672_14_gram8_right.bind (run row10672Orientation.signs 24 0x932132a021a0a38091a7a296a096a8947193906297a192a1a7919381a971a9419031215060a851989184a08186718031)) = box10672_14_gram10_run0 := by decide +kernel

private theorem box10672_14_gram10_run : box10672_14_gram8_right.bind (run row10672Orientation.signs 24 0x932132a021a0a38091a7a296a096a8947193906297a192a1a7919381a971a9419031215060a851989184a08186718031) = box10672_14_gram10_run0 :=
  box10672_14_gram10_run0_eq

def box10672_14_gram10 : Tree 12 := .close 24 0x932132a021a0a38091a7a296a096a8947193906297a192a1a7919381a971a9419031215060a851989184a08186718031
private theorem box10672_14_gram10_checked : box10672_14_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box10672_14_gram10_run (by decide +kernel)

def box10672_14_gram8 : Tree 12 := .split 16 0x61a9a894a971a29687a192a1a791a391a971619797a661a4a894a791a941a041 1 8 (195462564024160) box10672_14_gram9 box10672_14_gram10
private theorem box10672_14_gram8_checked : box10672_14_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram8_run box10672_14_gram8_left_eq box10672_14_gram8_right_eq box10672_14_gram9_checked box10672_14_gram10_checked

def box10672_14_gram6 : Tree 12 := .split 1 0x9184 1 10 (54794006694653) box10672_14_gram7 box10672_14_gram8
private theorem box10672_14_gram6_checked : box10672_14_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram6_run box10672_14_gram6_left_eq box10672_14_gram6_right_eq box10672_14_gram7_checked box10672_14_gram8_checked

def box10672_14_gram4 : Tree 12 := .split 7 0x431040314310a341a04140314310 1 8 (181595706305814) box10672_14_gram5 box10672_14_gram6
private theorem box10672_14_gram4_checked : box10672_14_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box10672_14_gram4_run box10672_14_gram4_left_eq box10672_14_gram4_right_eq box10672_14_gram5_checked box10672_14_gram6_checked

private def box10672_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram3_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_14_gram11_run0 : Option (Grid 12) := box10672_14_gram11_run0Rows.map Grid.ofRows
private theorem box10672_14_gram11_run0_eq : (box10672_14_gram3_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_14_gram11_run0 := by decide +kernel

private theorem box10672_14_gram11_run : box10672_14_gram3_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_14_gram11_run0 :=
  box10672_14_gram11_run0_eq

private def box10672_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram11_run0 0 0 1 8 (181595706305814) false).map Grid.toRows)
private def box10672_14_gram11_left : Option (Grid 12) := box10672_14_gram11_leftRows.map Grid.ofRows
private theorem box10672_14_gram11_left_eq : splitChild? row10672Orientation.signs box10672_14_gram11_run0 0 0 1 8 (181595706305814) false = box10672_14_gram11_left := by decide +kernel

private def box10672_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram11_run0 0 0 1 8 (181595706305814) true).map Grid.toRows)
private def box10672_14_gram11_right : Option (Grid 12) := box10672_14_gram11_rightRows.map Grid.ofRows
private theorem box10672_14_gram11_right_eq : splitChild? row10672Orientation.signs box10672_14_gram11_run0 0 0 1 8 (181595706305814) true = box10672_14_gram11_right := by decide +kernel

private def box10672_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram11_left.bind (run row10672Orientation.signs 32 0x64986497a79486947493719342a0431064986497869493847493a971403143106498649786947493719374916497a7949384749371934031431093844031431040314310403174304310709390314031431074914391a941403191844381a0818031))).map Grid.toRows)
private def box10672_14_gram12_run0 : Option (Grid 12) := box10672_14_gram12_run0Rows.map Grid.ofRows
private theorem box10672_14_gram12_run0_eq : (box10672_14_gram11_left.bind (run row10672Orientation.signs 32 0x64986497a79486947493719342a0431064986497869493847493a971403143106498649786947493719374916497a7949384749371934031431093844031431040314310403174304310709390314031431074914391a941403191844381a0818031)) = box10672_14_gram12_run0 := by decide +kernel

private def box10672_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram12_run0.bind (run row10672Orientation.signs 17 0x64986497a79486947493719342a0431064986497869493847493a971403143106498))).map Grid.toRows)
private def box10672_14_gram12_run32 : Option (Grid 12) := box10672_14_gram12_run32Rows.map Grid.ofRows
private theorem box10672_14_gram12_run32_eq : (box10672_14_gram12_run0.bind (run row10672Orientation.signs 17 0x64986497a79486947493719342a0431064986497869493847493a971403143106498)) = box10672_14_gram12_run32 := by decide +kernel

private theorem box10672_14_gram12_run : box10672_14_gram11_left.bind (run row10672Orientation.signs 49 0x64986497a79486947493719342a0431064986497869493847493a971403143106498649786947493719374916497a7949384749371934031431093844031431040314310403174304310709390314031431074914391a941403191844381a0818031) = box10672_14_gram12_run32 :=
  run_from_eq row10672Orientation.signs 32 17 0x64986497a79486947493719342a0431064986497869493847493a971403143106498649786947493719374916497a7949384749371934031431093844031431040314310403174304310709390314031431074914391a941403191844381a0818031 box10672_14_gram12_run0_eq (box10672_14_gram12_run32_eq)

private def box10672_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram12_run32 0 0 1 10 (98946982422611) false).map Grid.toRows)
private def box10672_14_gram12_left : Option (Grid 12) := box10672_14_gram12_leftRows.map Grid.ofRows
private theorem box10672_14_gram12_left_eq : splitChild? row10672Orientation.signs box10672_14_gram12_run32 0 0 1 10 (98946982422611) false = box10672_14_gram12_left := by decide +kernel

private def box10672_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram12_run32 0 0 1 10 (98946982422611) true).map Grid.toRows)
private def box10672_14_gram12_right : Option (Grid 12) := box10672_14_gram12_rightRows.map Grid.ofRows
private theorem box10672_14_gram12_right_eq : splitChild? row10672Orientation.signs box10672_14_gram12_run32 0 0 1 10 (98946982422611) true = box10672_14_gram12_right := by decide +kernel

private def box10672_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram12_left.bind (run row10672Orientation.signs 16 0x90629231903132a0214060a8a296a8948694938492a1a391a081a971a941a341))).map Grid.toRows)
private def box10672_14_gram13_run0 : Option (Grid 12) := box10672_14_gram13_run0Rows.map Grid.ofRows
private theorem box10672_14_gram13_run0_eq : (box10672_14_gram12_left.bind (run row10672Orientation.signs 16 0x90629231903132a0214060a8a296a8948694938492a1a391a081a971a941a341)) = box10672_14_gram13_run0 := by decide +kernel

private theorem box10672_14_gram13_run : box10672_14_gram12_left.bind (run row10672Orientation.signs 16 0x90629231903132a0214060a8a296a8948694938492a1a391a081a971a941a341) = box10672_14_gram13_run0 :=
  box10672_14_gram13_run0_eq

def box10672_14_gram13 : Tree 12 := .close 16 0x90629231903132a0214060a8a296a8948694938492a1a391a081a971a941a341
private theorem box10672_14_gram13_checked : box10672_14_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram13_run (by decide +kernel)

private def box10672_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram12_right.bind (run row10672Orientation.signs 22 0xa09660a4a09290629231903132a021a0a9206497a39797a6a29660a492a1a791a391a971a941a341a0412140))).map Grid.toRows)
private def box10672_14_gram14_run0 : Option (Grid 12) := box10672_14_gram14_run0Rows.map Grid.ofRows
private theorem box10672_14_gram14_run0_eq : (box10672_14_gram12_right.bind (run row10672Orientation.signs 22 0xa09660a4a09290629231903132a021a0a9206497a39797a6a29660a492a1a791a391a971a941a341a0412140)) = box10672_14_gram14_run0 := by decide +kernel

private theorem box10672_14_gram14_run : box10672_14_gram12_right.bind (run row10672Orientation.signs 22 0xa09660a4a09290629231903132a021a0a9206497a39797a6a29660a492a1a791a391a971a941a341a0412140) = box10672_14_gram14_run0 :=
  box10672_14_gram14_run0_eq

def box10672_14_gram14 : Tree 12 := .close 22 0xa09660a4a09290629231903132a021a0a9206497a39797a6a29660a492a1a791a391a971a941a341a0412140
private theorem box10672_14_gram14_checked : box10672_14_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box10672_14_gram14_run (by decide +kernel)

def box10672_14_gram12 : Tree 12 := .split 49 0x64986497a79486947493719342a0431064986497869493847493a971403143106498649786947493719374916497a7949384749371934031431093844031431040314310403174304310709390314031431074914391a941403191844381a0818031 1 10 (98946982422611) box10672_14_gram13 box10672_14_gram14
private theorem box10672_14_gram12_checked : box10672_14_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box10672_14_gram12_run box10672_14_gram12_left_eq box10672_14_gram12_right_eq box10672_14_gram13_checked box10672_14_gram14_checked

private def box10672_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram11_right.bind (run row10672Orientation.signs 5 0x90314031918443818031))).map Grid.toRows)
private def box10672_14_gram15_run0 : Option (Grid 12) := box10672_14_gram15_run0Rows.map Grid.ofRows
private theorem box10672_14_gram15_run0_eq : (box10672_14_gram11_right.bind (run row10672Orientation.signs 5 0x90314031918443818031)) = box10672_14_gram15_run0 := by decide +kernel

private theorem box10672_14_gram15_run : box10672_14_gram11_right.bind (run row10672Orientation.signs 5 0x90314031918443818031) = box10672_14_gram15_run0 :=
  box10672_14_gram15_run0_eq

private def box10672_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram15_run0 0 0 1 10 (98946982422611) false).map Grid.toRows)
private def box10672_14_gram15_left : Option (Grid 12) := box10672_14_gram15_leftRows.map Grid.ofRows
private theorem box10672_14_gram15_left_eq : splitChild? row10672Orientation.signs box10672_14_gram15_run0 0 0 1 10 (98946982422611) false = box10672_14_gram15_left := by decide +kernel

private def box10672_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram15_run0 0 0 1 10 (98946982422611) true).map Grid.toRows)
private def box10672_14_gram15_right : Option (Grid 12) := box10672_14_gram15_rightRows.map Grid.ofRows
private theorem box10672_14_gram15_right_eq : splitChild? row10672Orientation.signs box10672_14_gram15_run0 0 0 1 10 (98946982422611) true = box10672_14_gram15_right := by decide +kernel

private def box10672_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram15_left.bind (run row10672Orientation.signs 32 0xa271726121a061a7619797a6a296a096608471939062a791a97192312130321072ba86a921a964a860a8649897a6a2968694719392a1a791a97161a964a8649897a6a296a8948694719392a1a791a97164a897a661a4a894a791a081a971a941a041))).map Grid.toRows)
private def box10672_14_gram16_run0 : Option (Grid 12) := box10672_14_gram16_run0Rows.map Grid.ofRows
private theorem box10672_14_gram16_run0_eq : (box10672_14_gram15_left.bind (run row10672Orientation.signs 32 0xa271726121a061a7619797a6a296a096608471939062a791a97192312130321072ba86a921a964a860a8649897a6a2968694719392a1a791a97161a964a8649897a6a296a8948694719392a1a791a97164a897a661a4a894a791a081a971a941a041)) = box10672_14_gram16_run0 := by decide +kernel

private def box10672_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram16_run0.bind (run row10672Orientation.signs 17 0xa271726121a061a7619797a6a296a096608471939062a791a97192312130321072ba))).map Grid.toRows)
private def box10672_14_gram16_run32 : Option (Grid 12) := box10672_14_gram16_run32Rows.map Grid.ofRows
private theorem box10672_14_gram16_run32_eq : (box10672_14_gram16_run0.bind (run row10672Orientation.signs 17 0xa271726121a061a7619797a6a296a096608471939062a791a97192312130321072ba)) = box10672_14_gram16_run32 := by decide +kernel

private theorem box10672_14_gram16_run : box10672_14_gram15_left.bind (run row10672Orientation.signs 49 0xa271726121a061a7619797a6a296a096608471939062a791a97192312130321072ba86a921a964a860a8649897a6a2968694719392a1a791a97161a964a8649897a6a296a8948694719392a1a791a97164a897a661a4a894a791a081a971a941a041) = box10672_14_gram16_run32 :=
  run_from_eq row10672Orientation.signs 32 17 0xa271726121a061a7619797a6a296a096608471939062a791a97192312130321072ba86a921a964a860a8649897a6a2968694719392a1a791a97161a964a8649897a6a296a8948694719392a1a791a97164a897a661a4a894a791a081a971a941a041 box10672_14_gram16_run0_eq (box10672_14_gram16_run32_eq)

def box10672_14_gram16 : Tree 12 := .close 49 0xa271726121a061a7619797a6a296a096608471939062a791a97192312130321072ba86a921a964a860a8649897a6a2968694719392a1a791a97161a964a8649897a6a296a8948694719392a1a791a97164a897a661a4a894a791a081a971a941a041
private theorem box10672_14_gram16_checked : box10672_14_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram16_run (by decide +kernel)

private def box10672_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram15_right.bind (run row10672Orientation.signs 21 0x4098809490629231324021303210429621a4608464984296869492a16498869442a021a064a9a941a041))).map Grid.toRows)
private def box10672_14_gram17_run0 : Option (Grid 12) := box10672_14_gram17_run0Rows.map Grid.ofRows
private theorem box10672_14_gram17_run0_eq : (box10672_14_gram15_right.bind (run row10672Orientation.signs 21 0x4098809490629231324021303210429621a4608464984296869492a16498869442a021a064a9a941a041)) = box10672_14_gram17_run0 := by decide +kernel

private theorem box10672_14_gram17_run : box10672_14_gram15_right.bind (run row10672Orientation.signs 21 0x4098809490629231324021303210429621a4608464984296869492a16498869442a021a064a9a941a041) = box10672_14_gram17_run0 :=
  box10672_14_gram17_run0_eq

def box10672_14_gram17 : Tree 12 := .close 21 0x4098809490629231324021303210429621a4608464984296869492a16498869442a021a064a9a941a041
private theorem box10672_14_gram17_checked : box10672_14_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box10672_14_gram17_run (by decide +kernel)

def box10672_14_gram15 : Tree 12 := .split 5 0x90314031918443818031 1 10 (98946982422611) box10672_14_gram16 box10672_14_gram17
private theorem box10672_14_gram15_checked : box10672_14_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram15_run box10672_14_gram15_left_eq box10672_14_gram15_right_eq box10672_14_gram16_checked box10672_14_gram17_checked

def box10672_14_gram11 : Tree 12 := .split 1 0xa041 1 8 (181595706305814) box10672_14_gram12 box10672_14_gram15
private theorem box10672_14_gram11_checked : box10672_14_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram11_run box10672_14_gram11_left_eq box10672_14_gram11_right_eq box10672_14_gram12_checked box10672_14_gram15_checked

def box10672_14_gram3 : Tree 12 := .split 3 0x403143919184 1 10 (76870494558632) box10672_14_gram4 box10672_14_gram11
private theorem box10672_14_gram3_checked : box10672_14_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram3_run box10672_14_gram3_left_eq box10672_14_gram3_right_eq box10672_14_gram4_checked box10672_14_gram11_checked

def box10672_14_gram1 : Tree 12 := .split 5 0x81434310403143104031 1 8 (153861990869123) box10672_14_gram2 box10672_14_gram3
private theorem box10672_14_gram1_checked : box10672_14_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_14_gram1_run box10672_14_gram1_left_eq box10672_14_gram1_right_eq box10672_14_gram2_checked box10672_14_gram3_checked

private def box10672_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031))).map Grid.toRows)
private def box10672_14_gram18_run0 : Option (Grid 12) := box10672_14_gram18_run0Rows.map Grid.ofRows
private theorem box10672_14_gram18_run0_eq : (box10672_14_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031)) = box10672_14_gram18_run0 := by decide +kernel

private theorem box10672_14_gram18_run : box10672_14_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031) = box10672_14_gram18_run0 :=
  box10672_14_gram18_run0_eq

private def box10672_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram18_run0 0 0 1 8 (153861990869123) false).map Grid.toRows)
private def box10672_14_gram18_left : Option (Grid 12) := box10672_14_gram18_leftRows.map Grid.ofRows
private theorem box10672_14_gram18_left_eq : splitChild? row10672Orientation.signs box10672_14_gram18_run0 0 0 1 8 (153861990869123) false = box10672_14_gram18_left := by decide +kernel

private def box10672_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram18_run0 0 0 1 8 (153861990869123) true).map Grid.toRows)
private def box10672_14_gram18_right : Option (Grid 12) := box10672_14_gram18_rightRows.map Grid.ofRows
private theorem box10672_14_gram18_right_eq : splitChild? row10672Orientation.signs box10672_14_gram18_run0 0 0 1 8 (153861990869123) true = box10672_14_gram18_right := by decide +kernel

private def box10672_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram18_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_14_gram19_run0 : Option (Grid 12) := box10672_14_gram19_run0Rows.map Grid.ofRows
private theorem box10672_14_gram19_run0_eq : (box10672_14_gram18_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_14_gram19_run0 := by decide +kernel

private theorem box10672_14_gram19_run : box10672_14_gram18_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_14_gram19_run0 :=
  box10672_14_gram19_run0_eq

def box10672_14_gram19 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_14_gram19_checked : box10672_14_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram19_run (by decide +kernel)

private def box10672_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram18_right.bind (run row10672Orientation.signs 7 0x4031431040314310403143919184))).map Grid.toRows)
private def box10672_14_gram20_run0 : Option (Grid 12) := box10672_14_gram20_run0Rows.map Grid.ofRows
private theorem box10672_14_gram20_run0_eq : (box10672_14_gram18_right.bind (run row10672Orientation.signs 7 0x4031431040314310403143919184)) = box10672_14_gram20_run0 := by decide +kernel

private theorem box10672_14_gram20_run : box10672_14_gram18_right.bind (run row10672Orientation.signs 7 0x4031431040314310403143919184) = box10672_14_gram20_run0 :=
  box10672_14_gram20_run0_eq

private def box10672_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram20_run0 0 0 1 10 (165176446014548) false).map Grid.toRows)
private def box10672_14_gram20_left : Option (Grid 12) := box10672_14_gram20_leftRows.map Grid.ofRows
private theorem box10672_14_gram20_left_eq : splitChild? row10672Orientation.signs box10672_14_gram20_run0 0 0 1 10 (165176446014548) false = box10672_14_gram20_left := by decide +kernel

private def box10672_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram20_run0 0 0 1 10 (165176446014548) true).map Grid.toRows)
private def box10672_14_gram20_right : Option (Grid 12) := box10672_14_gram20_rightRows.map Grid.ofRows
private theorem box10672_14_gram20_right_eq : splitChild? row10672Orientation.signs box10672_14_gram20_run0 0 0 1 10 (165176446014548) true = box10672_14_gram20_right := by decide +kernel

private theorem box10672_14_gram21_run : box10672_14_gram20_left.bind (run row10672Orientation.signs 0 0x0) = box10672_14_gram20_left :=
  run_from_zero row10672Orientation.signs 0 box10672_14_gram20_left

private def box10672_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram20_left 0 0 1 8 (181595706305814) false).map Grid.toRows)
private def box10672_14_gram21_left : Option (Grid 12) := box10672_14_gram21_leftRows.map Grid.ofRows
private theorem box10672_14_gram21_left_eq : splitChild? row10672Orientation.signs box10672_14_gram20_left 0 0 1 8 (181595706305814) false = box10672_14_gram21_left := by decide +kernel

private def box10672_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram20_left 0 0 1 8 (181595706305814) true).map Grid.toRows)
private def box10672_14_gram21_right : Option (Grid 12) := box10672_14_gram21_rightRows.map Grid.ofRows
private theorem box10672_14_gram21_right_eq : splitChild? row10672Orientation.signs box10672_14_gram20_left 0 0 1 8 (181595706305814) true = box10672_14_gram21_right := by decide +kernel

private def box10672_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram21_left.bind (run row10672Orientation.signs 32 0x60546592609250929231903132403210429664a59384a5402140431064988694509292319031403142a09580214043103210649864a586949384403142a0a5402140431064a590845084403142a0a54043105084403143104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_14_gram22_run0 : Option (Grid 12) := box10672_14_gram22_run0Rows.map Grid.ofRows
private theorem box10672_14_gram22_run0_eq : (box10672_14_gram21_left.bind (run row10672Orientation.signs 32 0x60546592609250929231903132403210429664a59384a5402140431064988694509292319031403142a09580214043103210649864a586949384403142a0a5402140431064a590845084403142a0a54043105084403143104391a081a0414031918443818031)) = box10672_14_gram22_run0 := by decide +kernel

private def box10672_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram22_run0.bind (run row10672Orientation.signs 19 0x60546592609250929231903132403210429664a59384a5402140431064988694509292319031))).map Grid.toRows)
private def box10672_14_gram22_run32 : Option (Grid 12) := box10672_14_gram22_run32Rows.map Grid.ofRows
private theorem box10672_14_gram22_run32_eq : (box10672_14_gram22_run0.bind (run row10672Orientation.signs 19 0x60546592609250929231903132403210429664a59384a5402140431064988694509292319031)) = box10672_14_gram22_run32 := by decide +kernel

private theorem box10672_14_gram22_run : box10672_14_gram21_left.bind (run row10672Orientation.signs 51 0x60546592609250929231903132403210429664a59384a5402140431064988694509292319031403142a09580214043103210649864a586949384403142a0a5402140431064a590845084403142a0a54043105084403143104391a081a0414031918443818031) = box10672_14_gram22_run32 :=
  run_from_eq row10672Orientation.signs 32 19 0x60546592609250929231903132403210429664a59384a5402140431064988694509292319031403142a09580214043103210649864a586949384403142a0a5402140431064a590845084403142a0a54043105084403143104391a081a0414031918443818031 box10672_14_gram22_run0_eq (box10672_14_gram22_run32_eq)

def box10672_14_gram22 : Tree 12 := .close 51 0x60546592609250929231903132403210429664a59384a5402140431064988694509292319031403142a09580214043103210649864a586949384403142a0a5402140431064a590845084403142a0a54043105084403143104391a081a0414031918443818031
private theorem box10672_14_gram22_checked : box10672_14_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram22_run (by decide +kernel)

private def box10672_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram21_right.bind (run row10672Orientation.signs 5 0x40314391903191844381))).map Grid.toRows)
private def box10672_14_gram23_run0 : Option (Grid 12) := box10672_14_gram23_run0Rows.map Grid.ofRows
private theorem box10672_14_gram23_run0_eq : (box10672_14_gram21_right.bind (run row10672Orientation.signs 5 0x40314391903191844381)) = box10672_14_gram23_run0 := by decide +kernel

private theorem box10672_14_gram23_run : box10672_14_gram21_right.bind (run row10672Orientation.signs 5 0x40314391903191844381) = box10672_14_gram23_run0 :=
  box10672_14_gram23_run0_eq

private def box10672_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram23_run0 0 0 1 10 (143099958150569) false).map Grid.toRows)
private def box10672_14_gram23_left : Option (Grid 12) := box10672_14_gram23_leftRows.map Grid.ofRows
private theorem box10672_14_gram23_left_eq : splitChild? row10672Orientation.signs box10672_14_gram23_run0 0 0 1 10 (143099958150569) false = box10672_14_gram23_left := by decide +kernel

private def box10672_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram23_run0 0 0 1 10 (143099958150569) true).map Grid.toRows)
private def box10672_14_gram23_right : Option (Grid 12) := box10672_14_gram23_rightRows.map Grid.ofRows
private theorem box10672_14_gram23_right_eq : splitChild? row10672Orientation.signs box10672_14_gram23_run0 0 0 1 10 (143099958150569) true = box10672_14_gram23_right := by decide +kernel

private def box10672_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram23_left.bind (run row10672Orientation.signs 18 0x90a2a042923142a021a03240321021a94296a09292a142a021a064a9a083a391a941a041))).map Grid.toRows)
private def box10672_14_gram24_run0 : Option (Grid 12) := box10672_14_gram24_run0Rows.map Grid.ofRows
private theorem box10672_14_gram24_run0_eq : (box10672_14_gram23_left.bind (run row10672Orientation.signs 18 0x90a2a042923142a021a03240321021a94296a09292a142a021a064a9a083a391a941a041)) = box10672_14_gram24_run0 := by decide +kernel

private theorem box10672_14_gram24_run : box10672_14_gram23_left.bind (run row10672Orientation.signs 18 0x90a2a042923142a021a03240321021a94296a09292a142a021a064a9a083a391a941a041) = box10672_14_gram24_run0 :=
  box10672_14_gram24_run0_eq

def box10672_14_gram24 : Tree 12 := .close 18 0x90a2a042923142a021a03240321021a94296a09292a142a021a064a9a083a391a941a041
private theorem box10672_14_gram24_checked : box10672_14_gram24.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram24_run (by decide +kernel)

private def box10672_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram23_right.bind (run row10672Orientation.signs 2 0xa341a041))).map Grid.toRows)
private def box10672_14_gram25_run0 : Option (Grid 12) := box10672_14_gram25_run0Rows.map Grid.ofRows
private theorem box10672_14_gram25_run0_eq : (box10672_14_gram23_right.bind (run row10672Orientation.signs 2 0xa341a041)) = box10672_14_gram25_run0 := by decide +kernel

private theorem box10672_14_gram25_run : box10672_14_gram23_right.bind (run row10672Orientation.signs 2 0xa341a041) = box10672_14_gram25_run0 :=
  box10672_14_gram25_run0_eq

private def box10672_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram25_run0 0 0 1 8 (195462564024160) false).map Grid.toRows)
private def box10672_14_gram25_left : Option (Grid 12) := box10672_14_gram25_leftRows.map Grid.ofRows
private theorem box10672_14_gram25_left_eq : splitChild? row10672Orientation.signs box10672_14_gram25_run0 0 0 1 8 (195462564024160) false = box10672_14_gram25_left := by decide +kernel

private def box10672_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram25_run0 0 0 1 8 (195462564024160) true).map Grid.toRows)
private def box10672_14_gram25_right : Option (Grid 12) := box10672_14_gram25_rightRows.map Grid.ofRows
private theorem box10672_14_gram25_right_eq : splitChild? row10672Orientation.signs box10672_14_gram25_run0 0 0 1 8 (195462564024160) true = box10672_14_gram25_right := by decide +kernel

private def box10672_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram25_left.bind (run row10672Orientation.signs 12 0x321032a921a992a3a3919381a94121a09184a981a0818031))).map Grid.toRows)
private def box10672_14_gram26_run0 : Option (Grid 12) := box10672_14_gram26_run0Rows.map Grid.ofRows
private theorem box10672_14_gram26_run0_eq : (box10672_14_gram25_left.bind (run row10672Orientation.signs 12 0x321032a921a992a3a3919381a94121a09184a981a0818031)) = box10672_14_gram26_run0 := by decide +kernel

private theorem box10672_14_gram26_run : box10672_14_gram25_left.bind (run row10672Orientation.signs 12 0x321032a921a992a3a3919381a94121a09184a981a0818031) = box10672_14_gram26_run0 :=
  box10672_14_gram26_run0_eq

def box10672_14_gram26 : Tree 12 := .close 12 0x321032a921a992a3a3919381a94121a09184a981a0818031
private theorem box10672_14_gram26_checked : box10672_14_gram26.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram26_run (by decide +kernel)

private def box10672_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram25_right.bind (run row10672Orientation.signs 17 0x312032a993a8a896219661a48694a94164a961a8918492a3a943a391a9814381a841))).map Grid.toRows)
private def box10672_14_gram27_run0 : Option (Grid 12) := box10672_14_gram27_run0Rows.map Grid.ofRows
private theorem box10672_14_gram27_run0_eq : (box10672_14_gram25_right.bind (run row10672Orientation.signs 17 0x312032a993a8a896219661a48694a94164a961a8918492a3a943a391a9814381a841)) = box10672_14_gram27_run0 := by decide +kernel

private theorem box10672_14_gram27_run : box10672_14_gram25_right.bind (run row10672Orientation.signs 17 0x312032a993a8a896219661a48694a94164a961a8918492a3a943a391a9814381a841) = box10672_14_gram27_run0 :=
  box10672_14_gram27_run0_eq

def box10672_14_gram27 : Tree 12 := .close 17 0x312032a993a8a896219661a48694a94164a961a8918492a3a943a391a9814381a841
private theorem box10672_14_gram27_checked : box10672_14_gram27.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box10672_14_gram27_run (by decide +kernel)

def box10672_14_gram25 : Tree 12 := .split 2 0xa341a041 1 8 (195462564024160) box10672_14_gram26 box10672_14_gram27
private theorem box10672_14_gram25_checked : box10672_14_gram25.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram25_run box10672_14_gram25_left_eq box10672_14_gram25_right_eq box10672_14_gram26_checked box10672_14_gram27_checked

def box10672_14_gram23 : Tree 12 := .split 5 0x40314391903191844381 1 10 (143099958150569) box10672_14_gram24 box10672_14_gram25
private theorem box10672_14_gram23_checked : box10672_14_gram23.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram23_run box10672_14_gram23_left_eq box10672_14_gram23_right_eq box10672_14_gram24_checked box10672_14_gram25_checked

def box10672_14_gram21 : Tree 12 := .split 0 0x0 1 8 (181595706305814) box10672_14_gram22 box10672_14_gram23
private theorem box10672_14_gram21_checked : box10672_14_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box10672_14_gram21_run box10672_14_gram21_left_eq box10672_14_gram21_right_eq box10672_14_gram22_checked box10672_14_gram23_checked

private def box10672_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram20_right.bind (run row10672Orientation.signs 7 0x43104031431051a4a04140314310))).map Grid.toRows)
private def box10672_14_gram28_run0 : Option (Grid 12) := box10672_14_gram28_run0Rows.map Grid.ofRows
private theorem box10672_14_gram28_run0_eq : (box10672_14_gram20_right.bind (run row10672Orientation.signs 7 0x43104031431051a4a04140314310)) = box10672_14_gram28_run0 := by decide +kernel

private theorem box10672_14_gram28_run : box10672_14_gram20_right.bind (run row10672Orientation.signs 7 0x43104031431051a4a04140314310) = box10672_14_gram28_run0 :=
  box10672_14_gram28_run0_eq

private def box10672_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram28_run0 0 0 1 8 (181595706305814) false).map Grid.toRows)
private def box10672_14_gram28_left : Option (Grid 12) := box10672_14_gram28_leftRows.map Grid.ofRows
private theorem box10672_14_gram28_left_eq : splitChild? row10672Orientation.signs box10672_14_gram28_run0 0 0 1 8 (181595706305814) false = box10672_14_gram28_left := by decide +kernel

private def box10672_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram28_run0 0 0 1 8 (181595706305814) true).map Grid.toRows)
private def box10672_14_gram28_right : Option (Grid 12) := box10672_14_gram28_rightRows.map Grid.ofRows
private theorem box10672_14_gram28_right_eq : splitChild? row10672Orientation.signs box10672_14_gram28_run0 0 0 1 8 (181595706305814) true = box10672_14_gram28_right := by decide +kernel

private def box10672_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram28_left.bind (run row10672Orientation.signs 32 0x7052759172919231972172302130321032a9938492a371937093a943a391a34121a0a980431093849084a043a341903140314310439140315198918443818031))).map Grid.toRows)
private def box10672_14_gram29_run0 : Option (Grid 12) := box10672_14_gram29_run0Rows.map Grid.ofRows
private theorem box10672_14_gram29_run0_eq : (box10672_14_gram28_left.bind (run row10672Orientation.signs 32 0x7052759172919231972172302130321032a9938492a371937093a943a391a34121a0a980431093849084a043a341903140314310439140315198918443818031)) = box10672_14_gram29_run0 := by decide +kernel

private theorem box10672_14_gram29_run : box10672_14_gram28_left.bind (run row10672Orientation.signs 32 0x7052759172919231972172302130321032a9938492a371937093a943a391a34121a0a980431093849084a043a341903140314310439140315198918443818031) = box10672_14_gram29_run0 :=
  box10672_14_gram29_run0_eq

def box10672_14_gram29 : Tree 12 := .close 32 0x7052759172919231972172302130321032a9938492a371937093a943a391a34121a0a980431093849084a043a341903140314310439140315198918443818031
private theorem box10672_14_gram29_checked : box10672_14_gram29.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram29_run (by decide +kernel)

private def box10672_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram28_right.bind (run row10672Orientation.signs 5 0x75914391519891844381))).map Grid.toRows)
private def box10672_14_gram30_run0 : Option (Grid 12) := box10672_14_gram30_run0Rows.map Grid.ofRows
private theorem box10672_14_gram30_run0_eq : (box10672_14_gram28_right.bind (run row10672Orientation.signs 5 0x75914391519891844381)) = box10672_14_gram30_run0 := by decide +kernel

private theorem box10672_14_gram30_run : box10672_14_gram28_right.bind (run row10672Orientation.signs 5 0x75914391519891844381) = box10672_14_gram30_run0 :=
  box10672_14_gram30_run0_eq

private def box10672_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram30_run0 0 0 1 10 (187252933878527) false).map Grid.toRows)
private def box10672_14_gram30_left : Option (Grid 12) := box10672_14_gram30_leftRows.map Grid.ofRows
private theorem box10672_14_gram30_left_eq : splitChild? row10672Orientation.signs box10672_14_gram30_run0 0 0 1 10 (187252933878527) false = box10672_14_gram30_left := by decide +kernel

private def box10672_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram30_run0 0 0 1 10 (187252933878527) true).map Grid.toRows)
private def box10672_14_gram30_right : Option (Grid 12) := box10672_14_gram30_rightRows.map Grid.ofRows
private theorem box10672_14_gram30_right_eq : splitChild? row10672Orientation.signs box10672_14_gram30_run0 0 0 1 10 (187252933878527) true = box10672_14_gram30_right := by decide +kernel

private def box10672_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram30_left.bind (run row10672Orientation.signs 3 0x321021a0a341))).map Grid.toRows)
private def box10672_14_gram31_run0 : Option (Grid 12) := box10672_14_gram31_run0Rows.map Grid.ofRows
private theorem box10672_14_gram31_run0_eq : (box10672_14_gram30_left.bind (run row10672Orientation.signs 3 0x321021a0a341)) = box10672_14_gram31_run0 := by decide +kernel

private theorem box10672_14_gram31_run : box10672_14_gram30_left.bind (run row10672Orientation.signs 3 0x321021a0a341) = box10672_14_gram31_run0 :=
  box10672_14_gram31_run0_eq

private def box10672_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram31_run0 0 0 1 8 (195462564024160) false).map Grid.toRows)
private def box10672_14_gram31_left : Option (Grid 12) := box10672_14_gram31_leftRows.map Grid.ofRows
private theorem box10672_14_gram31_left_eq : splitChild? row10672Orientation.signs box10672_14_gram31_run0 0 0 1 8 (195462564024160) false = box10672_14_gram31_left := by decide +kernel

private def box10672_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_14_gram31_run0 0 0 1 8 (195462564024160) true).map Grid.toRows)
private def box10672_14_gram31_right : Option (Grid 12) := box10672_14_gram31_rightRows.map Grid.ofRows
private theorem box10672_14_gram31_right_eq : splitChild? row10672Orientation.signs box10672_14_gram31_run0 0 0 1 8 (195462564024160) true = box10672_14_gram31_right := by decide +kernel

private def box10672_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram31_left.bind (run row10672Orientation.signs 17 0x70527591729192717251213032a95198918492a37193a943a391a98193814381a841))).map Grid.toRows)
private def box10672_14_gram32_run0 : Option (Grid 12) := box10672_14_gram32_run0Rows.map Grid.ofRows
private theorem box10672_14_gram32_run0_eq : (box10672_14_gram31_left.bind (run row10672Orientation.signs 17 0x70527591729192717251213032a95198918492a37193a943a391a98193814381a841)) = box10672_14_gram32_run0 := by decide +kernel

private theorem box10672_14_gram32_run : box10672_14_gram31_left.bind (run row10672Orientation.signs 17 0x70527591729192717251213032a95198918492a37193a943a391a98193814381a841) = box10672_14_gram32_run0 :=
  box10672_14_gram32_run0_eq

def box10672_14_gram32 : Tree 12 := .close 17 0x70527591729192717251213032a95198918492a37193a943a391a98193814381a841
private theorem box10672_14_gram32_checked : box10672_14_gram32.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box10672_14_gram32_run (by decide +kernel)

private def box10672_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram31_right.bind (run row10672Orientation.signs 13 0x7052759172919271213032a9519893849184a943a391a9814381))).map Grid.toRows)
private def box10672_14_gram33_run0 : Option (Grid 12) := box10672_14_gram33_run0Rows.map Grid.ofRows
private theorem box10672_14_gram33_run0_eq : (box10672_14_gram31_right.bind (run row10672Orientation.signs 13 0x7052759172919271213032a9519893849184a943a391a9814381)) = box10672_14_gram33_run0 := by decide +kernel

private theorem box10672_14_gram33_run : box10672_14_gram31_right.bind (run row10672Orientation.signs 13 0x7052759172919271213032a9519893849184a943a391a9814381) = box10672_14_gram33_run0 :=
  box10672_14_gram33_run0_eq

def box10672_14_gram33 : Tree 12 := .close 13 0x7052759172919271213032a9519893849184a943a391a9814381
private theorem box10672_14_gram33_checked : box10672_14_gram33.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box10672_14_gram33_run (by decide +kernel)

def box10672_14_gram31 : Tree 12 := .split 3 0x321021a0a341 1 8 (195462564024160) box10672_14_gram32 box10672_14_gram33
private theorem box10672_14_gram31_checked : box10672_14_gram31.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box10672_14_gram31_run box10672_14_gram31_left_eq box10672_14_gram31_right_eq box10672_14_gram32_checked box10672_14_gram33_checked

private def box10672_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_14_gram30_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981))).map Grid.toRows)
private def box10672_14_gram34_run0 : Option (Grid 12) := box10672_14_gram34_run0Rows.map Grid.ofRows
private theorem box10672_14_gram34_run0_eq : (box10672_14_gram30_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981)) = box10672_14_gram34_run0 := by decide +kernel

private theorem box10672_14_gram34_run : box10672_14_gram30_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981) = box10672_14_gram34_run0 :=
  box10672_14_gram34_run0_eq

def box10672_14_gram34 : Tree 12 := .close 7 0xa8968694a94164a9a943a391a981
private theorem box10672_14_gram34_checked : box10672_14_gram34.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box10672_14_gram34_run (by decide +kernel)

def box10672_14_gram30 : Tree 12 := .split 5 0x75914391519891844381 1 10 (187252933878527) box10672_14_gram31 box10672_14_gram34
private theorem box10672_14_gram30_checked : box10672_14_gram30.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram30_run box10672_14_gram30_left_eq box10672_14_gram30_right_eq box10672_14_gram31_checked box10672_14_gram34_checked

def box10672_14_gram28 : Tree 12 := .split 7 0x43104031431051a4a04140314310 1 8 (181595706305814) box10672_14_gram29 box10672_14_gram30
private theorem box10672_14_gram28_checked : box10672_14_gram28.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram28_run box10672_14_gram28_left_eq box10672_14_gram28_right_eq box10672_14_gram29_checked box10672_14_gram30_checked

def box10672_14_gram20 : Tree 12 := .split 7 0x4031431040314310403143919184 1 10 (165176446014548) box10672_14_gram21 box10672_14_gram28
private theorem box10672_14_gram20_checked : box10672_14_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram20_run box10672_14_gram20_left_eq box10672_14_gram20_right_eq box10672_14_gram21_checked box10672_14_gram28_checked

def box10672_14_gram18 : Tree 12 := .split 5 0x81434310403143104031 1 8 (153861990869123) box10672_14_gram19 box10672_14_gram20
private theorem box10672_14_gram18_checked : box10672_14_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_14_gram18_run box10672_14_gram18_left_eq box10672_14_gram18_right_eq box10672_14_gram19_checked box10672_14_gram20_checked

def box10672_14_gram0 : Tree 12 := .split 8 0x2130321064a543919041403121303210 1 10 (121023470286590) box10672_14_gram1 box10672_14_gram18
private theorem box10672_14_gram0_checked : box10672_14_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_14_start = true :=
  Tree.checkToFrom_split_eq box10672_14_gram0_run box10672_14_gram0_left_eq box10672_14_gram0_right_eq box10672_14_gram1_checked box10672_14_gram18_checked

def box10672_14 : CoherenceTree 12 := .box box10672_14_gram0

theorem box10672_14_checked : box10672_14.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10672_14_gram0)
    box10672_14_start_eq box10672_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
