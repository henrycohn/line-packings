module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box10672_15_start : Option (Grid 12) := box10672_15_startRows.map Grid.ofRows
private theorem box10672_15_start_eq : (some (angleStart row10672Pattern row10672Cuts (209329421742506, 209698857649439))) = box10672_15_start := by decide +kernel

private def box10672_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_start.bind (run row10672Orientation.signs 8 0x2130321064a543919041403121304210))).map Grid.toRows)
private def box10672_15_gram0_run0 : Option (Grid 12) := box10672_15_gram0_run0Rows.map Grid.ofRows
private theorem box10672_15_gram0_run0_eq : (box10672_15_start.bind (run row10672Orientation.signs 8 0x2130321064a543919041403121304210)) = box10672_15_gram0_run0 := by decide +kernel

private theorem box10672_15_gram0_run : box10672_15_start.bind (run row10672Orientation.signs 8 0x2130321064a543919041403121304210) = box10672_15_gram0_run0 :=
  box10672_15_gram0_run0_eq

private def box10672_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram0_run0 0 0 1 10 (121726370613165) false).map Grid.toRows)
private def box10672_15_gram0_left : Option (Grid 12) := box10672_15_gram0_leftRows.map Grid.ofRows
private theorem box10672_15_gram0_left_eq : splitChild? row10672Orientation.signs box10672_15_gram0_run0 0 0 1 10 (121726370613165) false = box10672_15_gram0_left := by decide +kernel

private def box10672_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram0_run0 0 0 1 10 (121726370613165) true).map Grid.toRows)
private def box10672_15_gram0_right : Option (Grid 12) := box10672_15_gram0_rightRows.map Grid.ofRows
private theorem box10672_15_gram0_right_eq : splitChild? row10672Orientation.signs box10672_15_gram0_run0 0 0 1 10 (121726370613165) true = box10672_15_gram0_right := by decide +kernel

private def box10672_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram0_left.bind (run row10672Orientation.signs 13 0x6498869481434310649886944031431064988694403164988694))).map Grid.toRows)
private def box10672_15_gram1_run0 : Option (Grid 12) := box10672_15_gram1_run0Rows.map Grid.ofRows
private theorem box10672_15_gram1_run0_eq : (box10672_15_gram0_left.bind (run row10672Orientation.signs 13 0x6498869481434310649886944031431064988694403164988694)) = box10672_15_gram1_run0 := by decide +kernel

private theorem box10672_15_gram1_run : box10672_15_gram0_left.bind (run row10672Orientation.signs 13 0x6498869481434310649886944031431064988694403164988694) = box10672_15_gram1_run0 :=
  box10672_15_gram1_run0_eq

private def box10672_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram1_run0 0 0 1 8 (154316695020228) false).map Grid.toRows)
private def box10672_15_gram1_left : Option (Grid 12) := box10672_15_gram1_leftRows.map Grid.ofRows
private theorem box10672_15_gram1_left_eq : splitChild? row10672Orientation.signs box10672_15_gram1_run0 0 0 1 8 (154316695020228) false = box10672_15_gram1_left := by decide +kernel

private def box10672_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram1_run0 0 0 1 8 (154316695020228) true).map Grid.toRows)
private def box10672_15_gram1_right : Option (Grid 12) := box10672_15_gram1_rightRows.map Grid.ofRows
private theorem box10672_15_gram1_right_eq : splitChild? row10672Orientation.signs box10672_15_gram1_run0 0 0 1 8 (154316695020228) true = box10672_15_gram1_right := by decide +kernel

private def box10672_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_15_gram2_run0 : Option (Grid 12) := box10672_15_gram2_run0Rows.map Grid.ofRows
private theorem box10672_15_gram2_run0_eq : (box10672_15_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_15_gram2_run0 := by decide +kernel

private theorem box10672_15_gram2_run : box10672_15_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_15_gram2_run0 :=
  box10672_15_gram2_run0_eq

def box10672_15_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_15_gram2_checked : box10672_15_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram2_run (by decide +kernel)

private theorem box10672_15_gram3_run : box10672_15_gram1_right.bind (run row10672Orientation.signs 0 0x0) = box10672_15_gram1_right :=
  run_from_zero row10672Orientation.signs 0 box10672_15_gram1_right

private def box10672_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram1_right 0 0 1 10 (77740127095028) false).map Grid.toRows)
private def box10672_15_gram3_left : Option (Grid 12) := box10672_15_gram3_leftRows.map Grid.ofRows
private theorem box10672_15_gram3_left_eq : splitChild? row10672Orientation.signs box10672_15_gram1_right 0 0 1 10 (77740127095028) false = box10672_15_gram3_left := by decide +kernel

private def box10672_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram1_right 0 0 1 10 (77740127095028) true).map Grid.toRows)
private def box10672_15_gram3_right : Option (Grid 12) := box10672_15_gram3_rightRows.map Grid.ofRows
private theorem box10672_15_gram3_right_eq : splitChild? row10672Orientation.signs box10672_15_gram1_right 0 0 1 10 (77740127095028) true = box10672_15_gram3_right := by decide +kernel

private def box10672_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram3_left.bind (run row10672Orientation.signs 2 0xa341a041))).map Grid.toRows)
private def box10672_15_gram4_run0 : Option (Grid 12) := box10672_15_gram4_run0Rows.map Grid.ofRows
private theorem box10672_15_gram4_run0_eq : (box10672_15_gram3_left.bind (run row10672Orientation.signs 2 0xa341a041)) = box10672_15_gram4_run0 := by decide +kernel

private theorem box10672_15_gram4_run : box10672_15_gram3_left.bind (run row10672Orientation.signs 2 0xa341a041) = box10672_15_gram4_run0 :=
  box10672_15_gram4_run0_eq

private def box10672_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram4_run0 0 0 1 8 (182007776334833) false).map Grid.toRows)
private def box10672_15_gram4_left : Option (Grid 12) := box10672_15_gram4_leftRows.map Grid.ofRows
private theorem box10672_15_gram4_left_eq : splitChild? row10672Orientation.signs box10672_15_gram4_run0 0 0 1 8 (182007776334833) false = box10672_15_gram4_left := by decide +kernel

private def box10672_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram4_run0 0 0 1 8 (182007776334833) true).map Grid.toRows)
private def box10672_15_gram4_right : Option (Grid 12) := box10672_15_gram4_rightRows.map Grid.ofRows
private theorem box10672_15_gram4_right_eq : splitChild? row10672Orientation.signs box10672_15_gram4_run0 0 0 1 8 (182007776334833) true = box10672_15_gram4_right := by decide +kernel

private def box10672_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram4_left.bind (run row10672Orientation.signs 32 0x705275a17591a5805198a0948094719390629231403132a095402130431060a8a8948694a394a094809493845084906272a1a97192319031403132a02130431064a960a8a894a39493847193a971403132a04310a39493847193a79140314310938471934031431086949384a08140319580431064a9a8944391a941903140319184518360a24381a0818031))).map Grid.toRows)
private def box10672_15_gram5_run0 : Option (Grid 12) := box10672_15_gram5_run0Rows.map Grid.ofRows
private theorem box10672_15_gram5_run0_eq : (box10672_15_gram4_left.bind (run row10672Orientation.signs 32 0x705275a17591a5805198a0948094719390629231403132a095402130431060a8a8948694a394a094809493845084906272a1a97192319031403132a02130431064a960a8a894a39493847193a971403132a04310a39493847193a79140314310938471934031431086949384a08140319580431064a9a8944391a941903140319184518360a24381a0818031)) = box10672_15_gram5_run0 := by decide +kernel

private def box10672_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram5_run0.bind (run row10672Orientation.signs 32 0x705275a17591a5805198a0948094719390629231403132a095402130431060a8a8948694a394a094809493845084906272a1a97192319031403132a02130431064a960a8a894a39493847193))).map Grid.toRows)
private def box10672_15_gram5_run32 : Option (Grid 12) := box10672_15_gram5_run32Rows.map Grid.ofRows
private theorem box10672_15_gram5_run32_eq : (box10672_15_gram5_run0.bind (run row10672Orientation.signs 32 0x705275a17591a5805198a0948094719390629231403132a095402130431060a8a8948694a394a094809493845084906272a1a97192319031403132a02130431064a960a8a894a39493847193)) = box10672_15_gram5_run32 := by decide +kernel

private def box10672_15_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram5_run32.bind (run row10672Orientation.signs 6 0x705275a17591a5805198a094))).map Grid.toRows)
private def box10672_15_gram5_run64 : Option (Grid 12) := box10672_15_gram5_run64Rows.map Grid.ofRows
private theorem box10672_15_gram5_run64_eq : (box10672_15_gram5_run32.bind (run row10672Orientation.signs 6 0x705275a17591a5805198a094)) = box10672_15_gram5_run64 := by decide +kernel

private theorem box10672_15_gram5_run : box10672_15_gram4_left.bind (run row10672Orientation.signs 70 0x705275a17591a5805198a0948094719390629231403132a095402130431060a8a8948694a394a094809493845084906272a1a97192319031403132a02130431064a960a8a894a39493847193a971403132a04310a39493847193a79140314310938471934031431086949384a08140319580431064a9a8944391a941903140319184518360a24381a0818031) = box10672_15_gram5_run64 :=
  run_from_eq row10672Orientation.signs 32 38 0x705275a17591a5805198a0948094719390629231403132a095402130431060a8a8948694a394a094809493845084906272a1a97192319031403132a02130431064a960a8a894a39493847193a971403132a04310a39493847193a79140314310938471934031431086949384a08140319580431064a9a8944391a941903140319184518360a24381a0818031 box10672_15_gram5_run0_eq (run_from_eq row10672Orientation.signs 32 6 0x705275a17591a5805198a0948094719390629231403132a095402130431060a8a8948694a394a094809493845084906272a1a97192319031403132a02130431064a960a8a894a39493847193 box10672_15_gram5_run32_eq (box10672_15_gram5_run64_eq))

def box10672_15_gram5 : Tree 12 := .close 70 0x705275a17591a5805198a0948094719390629231403132a095402130431060a8a8948694a394a094809493845084906272a1a97192319031403132a02130431064a960a8a894a39493847193a971403132a04310a39493847193a79140314310938471934031431086949384a08140319580431064a9a8944391a941903140319184518360a24381a0818031
private theorem box10672_15_gram5_checked : box10672_15_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram5_run (by decide +kernel)

private def box10672_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram4_right.bind (run row10672Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10672_15_gram6_run0 : Option (Grid 12) := box10672_15_gram6_run0Rows.map Grid.ofRows
private theorem box10672_15_gram6_run0_eq : (box10672_15_gram4_right.bind (run row10672Orientation.signs 1 0x9184)) = box10672_15_gram6_run0 := by decide +kernel

private theorem box10672_15_gram6_run : box10672_15_gram4_right.bind (run row10672Orientation.signs 1 0x9184) = box10672_15_gram6_run0 :=
  box10672_15_gram6_run0_eq

private def box10672_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram6_run0 0 0 1 10 (55747005335960) false).map Grid.toRows)
private def box10672_15_gram6_left : Option (Grid 12) := box10672_15_gram6_leftRows.map Grid.ofRows
private theorem box10672_15_gram6_left_eq : splitChild? row10672Orientation.signs box10672_15_gram6_run0 0 0 1 10 (55747005335960) false = box10672_15_gram6_left := by decide +kernel

private def box10672_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram6_run0 0 0 1 10 (55747005335960) true).map Grid.toRows)
private def box10672_15_gram6_right : Option (Grid 12) := box10672_15_gram6_rightRows.map Grid.ofRows
private theorem box10672_15_gram6_right_eq : splitChild? row10672Orientation.signs box10672_15_gram6_run0 0 0 1 10 (55747005335960) true = box10672_15_gram6_right := by decide +kernel

private def box10672_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram6_left.bind (run row10672Orientation.signs 14 0x726172312130321061a76197217697a172a161a9619761a4a791a941))).map Grid.toRows)
private def box10672_15_gram7_run0 : Option (Grid 12) := box10672_15_gram7_run0Rows.map Grid.ofRows
private theorem box10672_15_gram7_run0_eq : (box10672_15_gram6_left.bind (run row10672Orientation.signs 14 0x726172312130321061a76197217697a172a161a9619761a4a791a941)) = box10672_15_gram7_run0 := by decide +kernel

private theorem box10672_15_gram7_run : box10672_15_gram6_left.bind (run row10672Orientation.signs 14 0x726172312130321061a76197217697a172a161a9619761a4a791a941) = box10672_15_gram7_run0 :=
  box10672_15_gram7_run0_eq

def box10672_15_gram7 : Tree 12 := .close 14 0x726172312130321061a76197217697a172a161a9619761a4a791a941
private theorem box10672_15_gram7_checked : box10672_15_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram7_run (by decide +kernel)

private def box10672_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram6_right.bind (run row10672Orientation.signs 12 0xa89461a961a887a1a97197a661a4a894a791a971a941a041))).map Grid.toRows)
private def box10672_15_gram8_run0 : Option (Grid 12) := box10672_15_gram8_run0Rows.map Grid.ofRows
private theorem box10672_15_gram8_run0_eq : (box10672_15_gram6_right.bind (run row10672Orientation.signs 12 0xa89461a961a887a1a97197a661a4a894a791a971a941a041)) = box10672_15_gram8_run0 := by decide +kernel

private theorem box10672_15_gram8_run : box10672_15_gram6_right.bind (run row10672Orientation.signs 12 0xa89461a961a887a1a97197a661a4a894a791a971a941a041) = box10672_15_gram8_run0 :=
  box10672_15_gram8_run0_eq

private def box10672_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram8_run0 0 0 1 8 (195853316992136) false).map Grid.toRows)
private def box10672_15_gram8_left : Option (Grid 12) := box10672_15_gram8_leftRows.map Grid.ofRows
private theorem box10672_15_gram8_left_eq : splitChild? row10672Orientation.signs box10672_15_gram8_run0 0 0 1 8 (195853316992136) false = box10672_15_gram8_left := by decide +kernel

private def box10672_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram8_run0 0 0 1 8 (195853316992136) true).map Grid.toRows)
private def box10672_15_gram8_right : Option (Grid 12) := box10672_15_gram8_rightRows.map Grid.ofRows
private theorem box10672_15_gram8_right_eq : splitChild? row10672Orientation.signs box10672_15_gram8_run0 0 0 1 8 (195853316992136) true = box10672_15_gram8_right := by decide +kernel

private def box10672_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram8_left.bind (run row10672Orientation.signs 24 0x932132a021a0a296a096938421939062a39143919381a971a9419231903132a060a8a394918493814381a08186718031))).map Grid.toRows)
private def box10672_15_gram9_run0 : Option (Grid 12) := box10672_15_gram9_run0Rows.map Grid.ofRows
private theorem box10672_15_gram9_run0_eq : (box10672_15_gram8_left.bind (run row10672Orientation.signs 24 0x932132a021a0a296a096938421939062a39143919381a971a9419231903132a060a8a394918493814381a08186718031)) = box10672_15_gram9_run0 := by decide +kernel

private theorem box10672_15_gram9_run : box10672_15_gram8_left.bind (run row10672Orientation.signs 24 0x932132a021a0a296a096938421939062a39143919381a971a9419231903132a060a8a394918493814381a08186718031) = box10672_15_gram9_run0 :=
  box10672_15_gram9_run0_eq

def box10672_15_gram9 : Tree 12 := .close 24 0x932132a021a0a296a096938421939062a39143919381a971a9419231903132a060a8a394918493814381a08186718031
private theorem box10672_15_gram9_checked : box10672_15_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram9_run (by decide +kernel)

private def box10672_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram8_right.bind (run row10672Orientation.signs 23 0xa271726121a072ba61a76197a296a096906297a192a1a791a971a9419031215060a8519891845084a08186718031))).map Grid.toRows)
private def box10672_15_gram10_run0 : Option (Grid 12) := box10672_15_gram10_run0Rows.map Grid.ofRows
private theorem box10672_15_gram10_run0_eq : (box10672_15_gram8_right.bind (run row10672Orientation.signs 23 0xa271726121a072ba61a76197a296a096906297a192a1a791a971a9419031215060a8519891845084a08186718031)) = box10672_15_gram10_run0 := by decide +kernel

private theorem box10672_15_gram10_run : box10672_15_gram8_right.bind (run row10672Orientation.signs 23 0xa271726121a072ba61a76197a296a096906297a192a1a791a971a9419031215060a8519891845084a08186718031) = box10672_15_gram10_run0 :=
  box10672_15_gram10_run0_eq

def box10672_15_gram10 : Tree 12 := .close 23 0xa271726121a072ba61a76197a296a096906297a192a1a791a971a9419031215060a8519891845084a08186718031
private theorem box10672_15_gram10_checked : box10672_15_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box10672_15_gram10_run (by decide +kernel)

def box10672_15_gram8 : Tree 12 := .split 12 0xa89461a961a887a1a97197a661a4a894a791a971a941a041 1 8 (195853316992136) box10672_15_gram9 box10672_15_gram10
private theorem box10672_15_gram8_checked : box10672_15_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram8_run box10672_15_gram8_left_eq box10672_15_gram8_right_eq box10672_15_gram9_checked box10672_15_gram10_checked

def box10672_15_gram6 : Tree 12 := .split 1 0x9184 1 10 (55747005335960) box10672_15_gram7 box10672_15_gram8
private theorem box10672_15_gram6_checked : box10672_15_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram6_run box10672_15_gram6_left_eq box10672_15_gram6_right_eq box10672_15_gram7_checked box10672_15_gram8_checked

def box10672_15_gram4 : Tree 12 := .split 2 0xa341a041 1 8 (182007776334833) box10672_15_gram5 box10672_15_gram6
private theorem box10672_15_gram4_checked : box10672_15_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box10672_15_gram4_run box10672_15_gram4_left_eq box10672_15_gram4_right_eq box10672_15_gram5_checked box10672_15_gram6_checked

private def box10672_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram3_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_15_gram11_run0 : Option (Grid 12) := box10672_15_gram11_run0Rows.map Grid.ofRows
private theorem box10672_15_gram11_run0_eq : (box10672_15_gram3_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_15_gram11_run0 := by decide +kernel

private theorem box10672_15_gram11_run : box10672_15_gram3_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_15_gram11_run0 :=
  box10672_15_gram11_run0_eq

private def box10672_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram11_run0 0 0 1 8 (182007776334833) false).map Grid.toRows)
private def box10672_15_gram11_left : Option (Grid 12) := box10672_15_gram11_leftRows.map Grid.ofRows
private theorem box10672_15_gram11_left_eq : splitChild? row10672Orientation.signs box10672_15_gram11_run0 0 0 1 8 (182007776334833) false = box10672_15_gram11_left := by decide +kernel

private def box10672_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram11_run0 0 0 1 8 (182007776334833) true).map Grid.toRows)
private def box10672_15_gram11_right : Option (Grid 12) := box10672_15_gram11_rightRows.map Grid.ofRows
private theorem box10672_15_gram11_right_eq : splitChild? row10672Orientation.signs box10672_15_gram11_run0 0 0 1 8 (182007776334833) true = box10672_15_gram11_right := by decide +kernel

private def box10672_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram11_left.bind (run row10672Orientation.signs 32 0xa794749371937491a971403142a0938471934310a79493847493403143104031431040314310938440317430431070939031403174914391a94191844381a0818031))).map Grid.toRows)
private def box10672_15_gram12_run0 : Option (Grid 12) := box10672_15_gram12_run0Rows.map Grid.ofRows
private theorem box10672_15_gram12_run0_eq : (box10672_15_gram11_left.bind (run row10672Orientation.signs 32 0xa794749371937491a971403142a0938471934310a79493847493403143104031431040314310938440317430431070939031403174914391a94191844381a0818031)) = box10672_15_gram12_run0 := by decide +kernel

private def box10672_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram12_run0.bind (run row10672Orientation.signs 1 0xa794))).map Grid.toRows)
private def box10672_15_gram12_run32 : Option (Grid 12) := box10672_15_gram12_run32Rows.map Grid.ofRows
private theorem box10672_15_gram12_run32_eq : (box10672_15_gram12_run0.bind (run row10672Orientation.signs 1 0xa794)) = box10672_15_gram12_run32 := by decide +kernel

private theorem box10672_15_gram12_run : box10672_15_gram11_left.bind (run row10672Orientation.signs 33 0xa794749371937491a971403142a0938471934310a79493847493403143104031431040314310938440317430431070939031403174914391a94191844381a0818031) = box10672_15_gram12_run32 :=
  run_from_eq row10672Orientation.signs 32 1 0xa794749371937491a971403142a0938471934310a79493847493403143104031431040314310938440317430431070939031403174914391a94191844381a0818031 box10672_15_gram12_run0_eq (box10672_15_gram12_run32_eq)

private def box10672_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram12_run32 0 0 1 10 (99733248854096) false).map Grid.toRows)
private def box10672_15_gram12_left : Option (Grid 12) := box10672_15_gram12_leftRows.map Grid.ofRows
private theorem box10672_15_gram12_left_eq : splitChild? row10672Orientation.signs box10672_15_gram12_run32 0 0 1 10 (99733248854096) false = box10672_15_gram12_left := by decide +kernel

private def box10672_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram12_run32 0 0 1 10 (99733248854096) true).map Grid.toRows)
private def box10672_15_gram12_right : Option (Grid 12) := box10672_15_gram12_rightRows.map Grid.ofRows
private theorem box10672_15_gram12_right_eq : splitChild? row10672Orientation.signs box10672_15_gram12_run32 0 0 1 10 (99733248854096) true = box10672_15_gram12_right := by decide +kernel

private def box10672_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram12_left.bind (run row10672Orientation.signs 32 0xa271a7617261a290a94021306120321060a961a7a09660a4a794a094749371932193906274919231903132a0214061a960a8649797a6a29661a4a89492a1a391a081a971a941a341))).map Grid.toRows)
private def box10672_15_gram13_run0 : Option (Grid 12) := box10672_15_gram13_run0Rows.map Grid.ofRows
private theorem box10672_15_gram13_run0_eq : (box10672_15_gram12_left.bind (run row10672Orientation.signs 32 0xa271a7617261a290a94021306120321060a961a7a09660a4a794a094749371932193906274919231903132a0214061a960a8649797a6a29661a4a89492a1a391a081a971a941a341)) = box10672_15_gram13_run0 := by decide +kernel

private def box10672_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram13_run0.bind (run row10672Orientation.signs 4 0xa271a7617261a290))).map Grid.toRows)
private def box10672_15_gram13_run32 : Option (Grid 12) := box10672_15_gram13_run32Rows.map Grid.ofRows
private theorem box10672_15_gram13_run32_eq : (box10672_15_gram13_run0.bind (run row10672Orientation.signs 4 0xa271a7617261a290)) = box10672_15_gram13_run32 := by decide +kernel

private theorem box10672_15_gram13_run : box10672_15_gram12_left.bind (run row10672Orientation.signs 36 0xa271a7617261a290a94021306120321060a961a7a09660a4a794a094749371932193906274919231903132a0214061a960a8649797a6a29661a4a89492a1a391a081a971a941a341) = box10672_15_gram13_run32 :=
  run_from_eq row10672Orientation.signs 32 4 0xa271a7617261a290a94021306120321060a961a7a09660a4a794a094749371932193906274919231903132a0214061a960a8649797a6a29661a4a89492a1a391a081a971a941a341 box10672_15_gram13_run0_eq (box10672_15_gram13_run32_eq)

def box10672_15_gram13 : Tree 12 := .close 36 0xa271a7617261a290a94021306120321060a961a7a09660a4a794a094749371932193906274919231903132a0214061a960a8649797a6a29661a4a89492a1a391a081a971a941a341
private theorem box10672_15_gram13_checked : box10672_15_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram13_run (by decide +kernel)

private def box10672_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram12_right.bind (run row10672Orientation.signs 32 0x72617231729021306120321061a960a971932193709390a290627291923132a021a0a920a39797a6a29661a460a4938492a1a791a391a971a941a341a0419031403121404310))).map Grid.toRows)
private def box10672_15_gram14_run0 : Option (Grid 12) := box10672_15_gram14_run0Rows.map Grid.ofRows
private theorem box10672_15_gram14_run0_eq : (box10672_15_gram12_right.bind (run row10672Orientation.signs 32 0x72617231729021306120321061a960a971932193709390a290627291923132a021a0a920a39797a6a29661a460a4938492a1a791a391a971a941a341a0419031403121404310)) = box10672_15_gram14_run0 := by decide +kernel

private def box10672_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram14_run0.bind (run row10672Orientation.signs 3 0x726172317290))).map Grid.toRows)
private def box10672_15_gram14_run32 : Option (Grid 12) := box10672_15_gram14_run32Rows.map Grid.ofRows
private theorem box10672_15_gram14_run32_eq : (box10672_15_gram14_run0.bind (run row10672Orientation.signs 3 0x726172317290)) = box10672_15_gram14_run32 := by decide +kernel

private theorem box10672_15_gram14_run : box10672_15_gram12_right.bind (run row10672Orientation.signs 35 0x72617231729021306120321061a960a971932193709390a290627291923132a021a0a920a39797a6a29661a460a4938492a1a791a391a971a941a341a0419031403121404310) = box10672_15_gram14_run32 :=
  run_from_eq row10672Orientation.signs 32 3 0x72617231729021306120321061a960a971932193709390a290627291923132a021a0a920a39797a6a29661a460a4938492a1a791a391a971a941a341a0419031403121404310 box10672_15_gram14_run0_eq (box10672_15_gram14_run32_eq)

def box10672_15_gram14 : Tree 12 := .close 35 0x72617231729021306120321061a960a971932193709390a290627291923132a021a0a920a39797a6a29661a460a4938492a1a791a391a971a941a341a0419031403121404310
private theorem box10672_15_gram14_checked : box10672_15_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box10672_15_gram14_run (by decide +kernel)

def box10672_15_gram12 : Tree 12 := .split 33 0xa794749371937491a971403142a0938471934310a79493847493403143104031431040314310938440317430431070939031403174914391a94191844381a0818031 1 10 (99733248854096) box10672_15_gram13 box10672_15_gram14
private theorem box10672_15_gram12_checked : box10672_15_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box10672_15_gram12_run box10672_15_gram12_left_eq box10672_15_gram12_right_eq box10672_15_gram13_checked box10672_15_gram14_checked

private def box10672_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram11_right.bind (run row10672Orientation.signs 7 0x4031a79143919031918443818031))).map Grid.toRows)
private def box10672_15_gram15_run0 : Option (Grid 12) := box10672_15_gram15_run0Rows.map Grid.ofRows
private theorem box10672_15_gram15_run0_eq : (box10672_15_gram11_right.bind (run row10672Orientation.signs 7 0x4031a79143919031918443818031)) = box10672_15_gram15_run0 := by decide +kernel

private theorem box10672_15_gram15_run : box10672_15_gram11_right.bind (run row10672Orientation.signs 7 0x4031a79143919031918443818031) = box10672_15_gram15_run0 :=
  box10672_15_gram15_run0_eq

private def box10672_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram15_run0 0 0 1 10 (99733248854096) false).map Grid.toRows)
private def box10672_15_gram15_left : Option (Grid 12) := box10672_15_gram15_leftRows.map Grid.ofRows
private theorem box10672_15_gram15_left_eq : splitChild? row10672Orientation.signs box10672_15_gram15_run0 0 0 1 10 (99733248854096) false = box10672_15_gram15_left := by decide +kernel

private def box10672_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram15_run0 0 0 1 10 (99733248854096) true).map Grid.toRows)
private def box10672_15_gram15_right : Option (Grid 12) := box10672_15_gram15_rightRows.map Grid.ofRows
private theorem box10672_15_gram15_right_eq : splitChild? row10672Orientation.signs box10672_15_gram15_run0 0 0 1 10 (99733248854096) true = box10672_15_gram15_right := by decide +kernel

private def box10672_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram15_left.bind (run row10672Orientation.signs 32 0x8173716287a172a1879121a072ba21a961a7a296a096a89460847193906292a1a791a9712130321086a961a921a964a860a86498619797a6a296a89486947193a97164a8649897a6a8948694719392a1a791a97164a897a6a894a791a081a971a941a041))).map Grid.toRows)
private def box10672_15_gram16_run0 : Option (Grid 12) := box10672_15_gram16_run0Rows.map Grid.ofRows
private theorem box10672_15_gram16_run0_eq : (box10672_15_gram15_left.bind (run row10672Orientation.signs 32 0x8173716287a172a1879121a072ba21a961a7a296a096a89460847193906292a1a791a9712130321086a961a921a964a860a86498619797a6a296a89486947193a97164a8649897a6a8948694719392a1a791a97164a897a6a894a791a081a971a941a041)) = box10672_15_gram16_run0 := by decide +kernel

private def box10672_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram16_run0.bind (run row10672Orientation.signs 18 0x8173716287a172a1879121a072ba21a961a7a296a096a89460847193906292a1a791a971))).map Grid.toRows)
private def box10672_15_gram16_run32 : Option (Grid 12) := box10672_15_gram16_run32Rows.map Grid.ofRows
private theorem box10672_15_gram16_run32_eq : (box10672_15_gram16_run0.bind (run row10672Orientation.signs 18 0x8173716287a172a1879121a072ba21a961a7a296a096a89460847193906292a1a791a971)) = box10672_15_gram16_run32 := by decide +kernel

private theorem box10672_15_gram16_run : box10672_15_gram15_left.bind (run row10672Orientation.signs 50 0x8173716287a172a1879121a072ba21a961a7a296a096a89460847193906292a1a791a9712130321086a961a921a964a860a86498619797a6a296a89486947193a97164a8649897a6a8948694719392a1a791a97164a897a6a894a791a081a971a941a041) = box10672_15_gram16_run32 :=
  run_from_eq row10672Orientation.signs 32 18 0x8173716287a172a1879121a072ba21a961a7a296a096a89460847193906292a1a791a9712130321086a961a921a964a860a86498619797a6a296a89486947193a97164a8649897a6a8948694719392a1a791a97164a897a6a894a791a081a971a941a041 box10672_15_gram16_run0_eq (box10672_15_gram16_run32_eq)

def box10672_15_gram16 : Tree 12 := .close 50 0x8173716287a172a1879121a072ba21a961a7a296a096a89460847193906292a1a791a9712130321086a961a921a964a860a86498619797a6a296a89486947193a97164a8649897a6a8948694719392a1a791a97164a897a6a894a791a081a971a941a041
private theorem box10672_15_gram16_checked : box10672_15_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram16_run (by decide +kernel)

private def box10672_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram15_right.bind (run row10672Orientation.signs 20 0x409880949062923121a0321021a46084a0426498429686946498869492a142a021a064a9a941a041))).map Grid.toRows)
private def box10672_15_gram17_run0 : Option (Grid 12) := box10672_15_gram17_run0Rows.map Grid.ofRows
private theorem box10672_15_gram17_run0_eq : (box10672_15_gram15_right.bind (run row10672Orientation.signs 20 0x409880949062923121a0321021a46084a0426498429686946498869492a142a021a064a9a941a041)) = box10672_15_gram17_run0 := by decide +kernel

private theorem box10672_15_gram17_run : box10672_15_gram15_right.bind (run row10672Orientation.signs 20 0x409880949062923121a0321021a46084a0426498429686946498869492a142a021a064a9a941a041) = box10672_15_gram17_run0 :=
  box10672_15_gram17_run0_eq

def box10672_15_gram17 : Tree 12 := .close 20 0x409880949062923121a0321021a46084a0426498429686946498869492a142a021a064a9a941a041
private theorem box10672_15_gram17_checked : box10672_15_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box10672_15_gram17_run (by decide +kernel)

def box10672_15_gram15 : Tree 12 := .split 7 0x4031a79143919031918443818031 1 10 (99733248854096) box10672_15_gram16 box10672_15_gram17
private theorem box10672_15_gram15_checked : box10672_15_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram15_run box10672_15_gram15_left_eq box10672_15_gram15_right_eq box10672_15_gram16_checked box10672_15_gram17_checked

def box10672_15_gram11 : Tree 12 := .split 1 0xa041 1 8 (182007776334833) box10672_15_gram12 box10672_15_gram15
private theorem box10672_15_gram11_checked : box10672_15_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram11_run box10672_15_gram11_left_eq box10672_15_gram11_right_eq box10672_15_gram12_checked box10672_15_gram15_checked

def box10672_15_gram3 : Tree 12 := .split 0 0x0 1 10 (77740127095028) box10672_15_gram4 box10672_15_gram11
private theorem box10672_15_gram3_checked : box10672_15_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram3_run box10672_15_gram3_left_eq box10672_15_gram3_right_eq box10672_15_gram4_checked box10672_15_gram11_checked

def box10672_15_gram1 : Tree 12 := .split 13 0x6498869481434310649886944031431064988694403164988694 1 8 (154316695020228) box10672_15_gram2 box10672_15_gram3
private theorem box10672_15_gram1_checked : box10672_15_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_15_gram1_run box10672_15_gram1_left_eq box10672_15_gram1_right_eq box10672_15_gram2_checked box10672_15_gram3_checked

private def box10672_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031))).map Grid.toRows)
private def box10672_15_gram18_run0 : Option (Grid 12) := box10672_15_gram18_run0Rows.map Grid.ofRows
private theorem box10672_15_gram18_run0_eq : (box10672_15_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031)) = box10672_15_gram18_run0 := by decide +kernel

private theorem box10672_15_gram18_run : box10672_15_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031) = box10672_15_gram18_run0 :=
  box10672_15_gram18_run0_eq

private def box10672_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram18_run0 0 0 1 8 (154316695020228) false).map Grid.toRows)
private def box10672_15_gram18_left : Option (Grid 12) := box10672_15_gram18_leftRows.map Grid.ofRows
private theorem box10672_15_gram18_left_eq : splitChild? row10672Orientation.signs box10672_15_gram18_run0 0 0 1 8 (154316695020228) false = box10672_15_gram18_left := by decide +kernel

private def box10672_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram18_run0 0 0 1 8 (154316695020228) true).map Grid.toRows)
private def box10672_15_gram18_right : Option (Grid 12) := box10672_15_gram18_rightRows.map Grid.ofRows
private theorem box10672_15_gram18_right_eq : splitChild? row10672Orientation.signs box10672_15_gram18_run0 0 0 1 8 (154316695020228) true = box10672_15_gram18_right := by decide +kernel

private def box10672_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram18_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_15_gram19_run0 : Option (Grid 12) := box10672_15_gram19_run0Rows.map Grid.ofRows
private theorem box10672_15_gram19_run0_eq : (box10672_15_gram18_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_15_gram19_run0 := by decide +kernel

private theorem box10672_15_gram19_run : box10672_15_gram18_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_15_gram19_run0 :=
  box10672_15_gram19_run0_eq

def box10672_15_gram19 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_15_gram19_checked : box10672_15_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram19_run (by decide +kernel)

private theorem box10672_15_gram20_run : box10672_15_gram18_right.bind (run row10672Orientation.signs 0 0x0) = box10672_15_gram18_right :=
  run_from_zero row10672Orientation.signs 0 box10672_15_gram18_right

private def box10672_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram18_right 0 0 1 10 (165712614131302) false).map Grid.toRows)
private def box10672_15_gram20_left : Option (Grid 12) := box10672_15_gram20_leftRows.map Grid.ofRows
private theorem box10672_15_gram20_left_eq : splitChild? row10672Orientation.signs box10672_15_gram18_right 0 0 1 10 (165712614131302) false = box10672_15_gram20_left := by decide +kernel

private def box10672_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram18_right 0 0 1 10 (165712614131302) true).map Grid.toRows)
private def box10672_15_gram20_right : Option (Grid 12) := box10672_15_gram20_rightRows.map Grid.ofRows
private theorem box10672_15_gram20_right_eq : splitChild? row10672Orientation.signs box10672_15_gram18_right 0 0 1 10 (165712614131302) true = box10672_15_gram20_right := by decide +kernel

private theorem box10672_15_gram21_run : box10672_15_gram20_left.bind (run row10672Orientation.signs 0 0x0) = box10672_15_gram20_left :=
  run_from_zero row10672Orientation.signs 0 box10672_15_gram20_left

private def box10672_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram20_left 0 0 1 8 (182007776334833) false).map Grid.toRows)
private def box10672_15_gram21_left : Option (Grid 12) := box10672_15_gram21_leftRows.map Grid.ofRows
private theorem box10672_15_gram21_left_eq : splitChild? row10672Orientation.signs box10672_15_gram20_left 0 0 1 8 (182007776334833) false = box10672_15_gram21_left := by decide +kernel

private def box10672_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram20_left 0 0 1 8 (182007776334833) true).map Grid.toRows)
private def box10672_15_gram21_right : Option (Grid 12) := box10672_15_gram21_rightRows.map Grid.ofRows
private theorem box10672_15_gram21_right_eq : splitChild? row10672Orientation.signs box10672_15_gram20_left 0 0 1 8 (182007776334833) true = box10672_15_gram21_right := by decide +kernel

private def box10672_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram21_left.bind (run row10672Orientation.signs 32 0x60546592609250929231903132402140429664a59384a5404310649886945092923190314031214043103210649864a586949384403142a09580a5402140431064a59031403142a0a5404310508440314310403143104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_15_gram22_run0 : Option (Grid 12) := box10672_15_gram22_run0Rows.map Grid.ofRows
private theorem box10672_15_gram22_run0_eq : (box10672_15_gram21_left.bind (run row10672Orientation.signs 32 0x60546592609250929231903132402140429664a59384a5404310649886945092923190314031214043103210649864a586949384403142a09580a5402140431064a59031403142a0a5404310508440314310403143104391a081a0414031918443818031)) = box10672_15_gram22_run0 := by decide +kernel

private def box10672_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram22_run0.bind (run row10672Orientation.signs 18 0x60546592609250929231903132402140429664a59384a540431064988694509292319031))).map Grid.toRows)
private def box10672_15_gram22_run32 : Option (Grid 12) := box10672_15_gram22_run32Rows.map Grid.ofRows
private theorem box10672_15_gram22_run32_eq : (box10672_15_gram22_run0.bind (run row10672Orientation.signs 18 0x60546592609250929231903132402140429664a59384a540431064988694509292319031)) = box10672_15_gram22_run32 := by decide +kernel

private theorem box10672_15_gram22_run : box10672_15_gram21_left.bind (run row10672Orientation.signs 50 0x60546592609250929231903132402140429664a59384a5404310649886945092923190314031214043103210649864a586949384403142a09580a5402140431064a59031403142a0a5404310508440314310403143104391a081a0414031918443818031) = box10672_15_gram22_run32 :=
  run_from_eq row10672Orientation.signs 32 18 0x60546592609250929231903132402140429664a59384a5404310649886945092923190314031214043103210649864a586949384403142a09580a5402140431064a59031403142a0a5404310508440314310403143104391a081a0414031918443818031 box10672_15_gram22_run0_eq (box10672_15_gram22_run32_eq)

def box10672_15_gram22 : Tree 12 := .close 50 0x60546592609250929231903132402140429664a59384a5404310649886945092923190314031214043103210649864a586949384403142a09580a5402140431064a59031403142a0a5404310508440314310403143104391a081a0414031918443818031
private theorem box10672_15_gram22_checked : box10672_15_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram22_run (by decide +kernel)

private def box10672_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram21_right.bind (run row10672Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10672_15_gram23_run0 : Option (Grid 12) := box10672_15_gram23_run0Rows.map Grid.ofRows
private theorem box10672_15_gram23_run0_eq : (box10672_15_gram21_right.bind (run row10672Orientation.signs 1 0x9184)) = box10672_15_gram23_run0 := by decide +kernel

private theorem box10672_15_gram23_run : box10672_15_gram21_right.bind (run row10672Orientation.signs 1 0x9184) = box10672_15_gram23_run0 :=
  box10672_15_gram23_run0_eq

private def box10672_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram23_run0 0 0 1 10 (143719492372233) false).map Grid.toRows)
private def box10672_15_gram23_left : Option (Grid 12) := box10672_15_gram23_leftRows.map Grid.ofRows
private theorem box10672_15_gram23_left_eq : splitChild? row10672Orientation.signs box10672_15_gram23_run0 0 0 1 10 (143719492372233) false = box10672_15_gram23_left := by decide +kernel

private def box10672_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram23_run0 0 0 1 10 (143719492372233) true).map Grid.toRows)
private def box10672_15_gram23_right : Option (Grid 12) := box10672_15_gram23_rightRows.map Grid.ofRows
private theorem box10672_15_gram23_right_eq : splitChild? row10672Orientation.signs box10672_15_gram23_run0 0 0 1 10 (143719492372233) true = box10672_15_gram23_right := by decide +kernel

private def box10672_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram23_left.bind (run row10672Orientation.signs 6 0xa89686946498869464a9a941))).map Grid.toRows)
private def box10672_15_gram24_run0 : Option (Grid 12) := box10672_15_gram24_run0Rows.map Grid.ofRows
private theorem box10672_15_gram24_run0_eq : (box10672_15_gram23_left.bind (run row10672Orientation.signs 6 0xa89686946498869464a9a941)) = box10672_15_gram24_run0 := by decide +kernel

private theorem box10672_15_gram24_run : box10672_15_gram23_left.bind (run row10672Orientation.signs 6 0xa89686946498869464a9a941) = box10672_15_gram24_run0 :=
  box10672_15_gram24_run0_eq

def box10672_15_gram24 : Tree 12 := .close 6 0xa89686946498869464a9a941
private theorem box10672_15_gram24_checked : box10672_15_gram24.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram24_run (by decide +kernel)

private def box10672_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram23_right.bind (run row10672Orientation.signs 1 0xa341))).map Grid.toRows)
private def box10672_15_gram25_run0 : Option (Grid 12) := box10672_15_gram25_run0Rows.map Grid.ofRows
private theorem box10672_15_gram25_run0_eq : (box10672_15_gram23_right.bind (run row10672Orientation.signs 1 0xa341)) = box10672_15_gram25_run0 := by decide +kernel

private theorem box10672_15_gram25_run : box10672_15_gram23_right.bind (run row10672Orientation.signs 1 0xa341) = box10672_15_gram25_run0 :=
  box10672_15_gram25_run0_eq

private def box10672_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram25_run0 0 0 1 8 (195853316992136) false).map Grid.toRows)
private def box10672_15_gram25_left : Option (Grid 12) := box10672_15_gram25_leftRows.map Grid.ofRows
private theorem box10672_15_gram25_left_eq : splitChild? row10672Orientation.signs box10672_15_gram25_run0 0 0 1 8 (195853316992136) false = box10672_15_gram25_left := by decide +kernel

private def box10672_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram25_run0 0 0 1 8 (195853316992136) true).map Grid.toRows)
private def box10672_15_gram25_right : Option (Grid 12) := box10672_15_gram25_rightRows.map Grid.ofRows
private theorem box10672_15_gram25_right_eq : splitChild? row10672Orientation.signs box10672_15_gram25_run0 0 0 1 8 (195853316992136) true = box10672_15_gram25_right := by decide +kernel

private def box10672_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram25_left.bind (run row10672Orientation.signs 8 0x312032a921a992a3a391a9419184a981))).map Grid.toRows)
private def box10672_15_gram26_run0 : Option (Grid 12) := box10672_15_gram26_run0Rows.map Grid.ofRows
private theorem box10672_15_gram26_run0_eq : (box10672_15_gram25_left.bind (run row10672Orientation.signs 8 0x312032a921a992a3a391a9419184a981)) = box10672_15_gram26_run0 := by decide +kernel

private theorem box10672_15_gram26_run : box10672_15_gram25_left.bind (run row10672Orientation.signs 8 0x312032a921a992a3a391a9419184a981) = box10672_15_gram26_run0 :=
  box10672_15_gram26_run0_eq

def box10672_15_gram26 : Tree 12 := .close 8 0x312032a921a992a3a391a9419184a981
private theorem box10672_15_gram26_checked : box10672_15_gram26.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram26_run (by decide +kernel)

private def box10672_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram25_right.bind (run row10672Orientation.signs 19 0x312032a993a8a896219661a48694a94164a992a861a8918492a3a94382a1a391a9814381a841))).map Grid.toRows)
private def box10672_15_gram27_run0 : Option (Grid 12) := box10672_15_gram27_run0Rows.map Grid.ofRows
private theorem box10672_15_gram27_run0_eq : (box10672_15_gram25_right.bind (run row10672Orientation.signs 19 0x312032a993a8a896219661a48694a94164a992a861a8918492a3a94382a1a391a9814381a841)) = box10672_15_gram27_run0 := by decide +kernel

private theorem box10672_15_gram27_run : box10672_15_gram25_right.bind (run row10672Orientation.signs 19 0x312032a993a8a896219661a48694a94164a992a861a8918492a3a94382a1a391a9814381a841) = box10672_15_gram27_run0 :=
  box10672_15_gram27_run0_eq

def box10672_15_gram27 : Tree 12 := .close 19 0x312032a993a8a896219661a48694a94164a992a861a8918492a3a94382a1a391a9814381a841
private theorem box10672_15_gram27_checked : box10672_15_gram27.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box10672_15_gram27_run (by decide +kernel)

def box10672_15_gram25 : Tree 12 := .split 1 0xa341 1 8 (195853316992136) box10672_15_gram26 box10672_15_gram27
private theorem box10672_15_gram25_checked : box10672_15_gram25.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram25_run box10672_15_gram25_left_eq box10672_15_gram25_right_eq box10672_15_gram26_checked box10672_15_gram27_checked

def box10672_15_gram23 : Tree 12 := .split 1 0x9184 1 10 (143719492372233) box10672_15_gram24 box10672_15_gram25
private theorem box10672_15_gram23_checked : box10672_15_gram23.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram23_run box10672_15_gram23_left_eq box10672_15_gram23_right_eq box10672_15_gram24_checked box10672_15_gram25_checked

def box10672_15_gram21 : Tree 12 := .split 0 0x0 1 8 (182007776334833) box10672_15_gram22 box10672_15_gram23
private theorem box10672_15_gram21_checked : box10672_15_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box10672_15_gram21_run box10672_15_gram21_left_eq box10672_15_gram21_right_eq box10672_15_gram22_checked box10672_15_gram23_checked

private def box10672_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram20_right.bind (run row10672Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box10672_15_gram28_run0 : Option (Grid 12) := box10672_15_gram28_run0Rows.map Grid.ofRows
private theorem box10672_15_gram28_run0_eq : (box10672_15_gram20_right.bind (run row10672Orientation.signs 1 0x51a4)) = box10672_15_gram28_run0 := by decide +kernel

private theorem box10672_15_gram28_run : box10672_15_gram20_right.bind (run row10672Orientation.signs 1 0x51a4) = box10672_15_gram28_run0 :=
  box10672_15_gram28_run0_eq

private def box10672_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram28_run0 0 0 1 8 (182007776334833) false).map Grid.toRows)
private def box10672_15_gram28_left : Option (Grid 12) := box10672_15_gram28_leftRows.map Grid.ofRows
private theorem box10672_15_gram28_left_eq : splitChild? row10672Orientation.signs box10672_15_gram28_run0 0 0 1 8 (182007776334833) false = box10672_15_gram28_left := by decide +kernel

private def box10672_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram28_run0 0 0 1 8 (182007776334833) true).map Grid.toRows)
private def box10672_15_gram28_right : Option (Grid 12) := box10672_15_gram28_rightRows.map Grid.ofRows
private theorem box10672_15_gram28_right_eq : splitChild? row10672Orientation.signs box10672_15_gram28_run0 0 0 1 8 (182007776334833) true = box10672_15_gram28_right := by decide +kernel

private def box10672_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram28_left.bind (run row10672Orientation.signs 28 0x428582949284823142302130321032a9938492a3a943a391a341403142a021a0a980431093849084a0414031431043914031918443818031))).map Grid.toRows)
private def box10672_15_gram29_run0 : Option (Grid 12) := box10672_15_gram29_run0Rows.map Grid.ofRows
private theorem box10672_15_gram29_run0_eq : (box10672_15_gram28_left.bind (run row10672Orientation.signs 28 0x428582949284823142302130321032a9938492a3a943a391a341403142a021a0a980431093849084a0414031431043914031918443818031)) = box10672_15_gram29_run0 := by decide +kernel

private theorem box10672_15_gram29_run : box10672_15_gram28_left.bind (run row10672Orientation.signs 28 0x428582949284823142302130321032a9938492a3a943a391a341403142a021a0a980431093849084a0414031431043914031918443818031) = box10672_15_gram29_run0 :=
  box10672_15_gram29_run0_eq

def box10672_15_gram29 : Tree 12 := .close 28 0x428582949284823142302130321032a9938492a3a943a391a341403142a021a0a980431093849084a0414031431043914031918443818031
private theorem box10672_15_gram29_checked : box10672_15_gram29.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram29_run (by decide +kernel)

private def box10672_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram28_right.bind (run row10672Orientation.signs 5 0x75914391519891844381))).map Grid.toRows)
private def box10672_15_gram30_run0 : Option (Grid 12) := box10672_15_gram30_run0Rows.map Grid.ofRows
private theorem box10672_15_gram30_run0_eq : (box10672_15_gram28_right.bind (run row10672Orientation.signs 5 0x75914391519891844381)) = box10672_15_gram30_run0 := by decide +kernel

private theorem box10672_15_gram30_run : box10672_15_gram28_right.bind (run row10672Orientation.signs 5 0x75914391519891844381) = box10672_15_gram30_run0 :=
  box10672_15_gram30_run0_eq

private def box10672_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram30_run0 0 0 1 10 (187705735890370) false).map Grid.toRows)
private def box10672_15_gram30_left : Option (Grid 12) := box10672_15_gram30_leftRows.map Grid.ofRows
private theorem box10672_15_gram30_left_eq : splitChild? row10672Orientation.signs box10672_15_gram30_run0 0 0 1 10 (187705735890370) false = box10672_15_gram30_left := by decide +kernel

private def box10672_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram30_run0 0 0 1 10 (187705735890370) true).map Grid.toRows)
private def box10672_15_gram30_right : Option (Grid 12) := box10672_15_gram30_rightRows.map Grid.ofRows
private theorem box10672_15_gram30_right_eq : splitChild? row10672Orientation.signs box10672_15_gram30_run0 0 0 1 10 (187705735890370) true = box10672_15_gram30_right := by decide +kernel

private def box10672_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram30_left.bind (run row10672Orientation.signs 2 0x3210a341))).map Grid.toRows)
private def box10672_15_gram31_run0 : Option (Grid 12) := box10672_15_gram31_run0Rows.map Grid.ofRows
private theorem box10672_15_gram31_run0_eq : (box10672_15_gram30_left.bind (run row10672Orientation.signs 2 0x3210a341)) = box10672_15_gram31_run0 := by decide +kernel

private theorem box10672_15_gram31_run : box10672_15_gram30_left.bind (run row10672Orientation.signs 2 0x3210a341) = box10672_15_gram31_run0 :=
  box10672_15_gram31_run0_eq

private def box10672_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram31_run0 0 0 1 8 (195853316992136) false).map Grid.toRows)
private def box10672_15_gram31_left : Option (Grid 12) := box10672_15_gram31_leftRows.map Grid.ofRows
private theorem box10672_15_gram31_left_eq : splitChild? row10672Orientation.signs box10672_15_gram31_run0 0 0 1 8 (195853316992136) false = box10672_15_gram31_left := by decide +kernel

private def box10672_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_15_gram31_run0 0 0 1 8 (195853316992136) true).map Grid.toRows)
private def box10672_15_gram31_right : Option (Grid 12) := box10672_15_gram31_rightRows.map Grid.ofRows
private theorem box10672_15_gram31_right_eq : splitChild? row10672Orientation.signs box10672_15_gram31_run0 0 0 1 8 (195853316992136) true = box10672_15_gram31_right := by decide +kernel

private def box10672_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram31_left.bind (run row10672Orientation.signs 8 0xa8968694a94164a9a943a391a9814381))).map Grid.toRows)
private def box10672_15_gram32_run0 : Option (Grid 12) := box10672_15_gram32_run0Rows.map Grid.ofRows
private theorem box10672_15_gram32_run0_eq : (box10672_15_gram31_left.bind (run row10672Orientation.signs 8 0xa8968694a94164a9a943a391a9814381)) = box10672_15_gram32_run0 := by decide +kernel

private theorem box10672_15_gram32_run : box10672_15_gram31_left.bind (run row10672Orientation.signs 8 0xa8968694a94164a9a943a391a9814381) = box10672_15_gram32_run0 :=
  box10672_15_gram32_run0_eq

def box10672_15_gram32 : Tree 12 := .close 8 0xa8968694a94164a9a943a391a9814381
private theorem box10672_15_gram32_checked : box10672_15_gram32.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box10672_15_gram32_run (by decide +kernel)

private def box10672_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram31_right.bind (run row10672Orientation.signs 15 0x70527591729192717251213032a951989384918492a3a943a391a9814381))).map Grid.toRows)
private def box10672_15_gram33_run0 : Option (Grid 12) := box10672_15_gram33_run0Rows.map Grid.ofRows
private theorem box10672_15_gram33_run0_eq : (box10672_15_gram31_right.bind (run row10672Orientation.signs 15 0x70527591729192717251213032a951989384918492a3a943a391a9814381)) = box10672_15_gram33_run0 := by decide +kernel

private theorem box10672_15_gram33_run : box10672_15_gram31_right.bind (run row10672Orientation.signs 15 0x70527591729192717251213032a951989384918492a3a943a391a9814381) = box10672_15_gram33_run0 :=
  box10672_15_gram33_run0_eq

def box10672_15_gram33 : Tree 12 := .close 15 0x70527591729192717251213032a951989384918492a3a943a391a9814381
private theorem box10672_15_gram33_checked : box10672_15_gram33.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box10672_15_gram33_run (by decide +kernel)

def box10672_15_gram31 : Tree 12 := .split 2 0x3210a341 1 8 (195853316992136) box10672_15_gram32 box10672_15_gram33
private theorem box10672_15_gram31_checked : box10672_15_gram31.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box10672_15_gram31_run box10672_15_gram31_left_eq box10672_15_gram31_right_eq box10672_15_gram32_checked box10672_15_gram33_checked

private def box10672_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_15_gram30_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981))).map Grid.toRows)
private def box10672_15_gram34_run0 : Option (Grid 12) := box10672_15_gram34_run0Rows.map Grid.ofRows
private theorem box10672_15_gram34_run0_eq : (box10672_15_gram30_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981)) = box10672_15_gram34_run0 := by decide +kernel

private theorem box10672_15_gram34_run : box10672_15_gram30_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981) = box10672_15_gram34_run0 :=
  box10672_15_gram34_run0_eq

def box10672_15_gram34 : Tree 12 := .close 7 0xa8968694a94164a9a943a391a981
private theorem box10672_15_gram34_checked : box10672_15_gram34.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box10672_15_gram34_run (by decide +kernel)

def box10672_15_gram30 : Tree 12 := .split 5 0x75914391519891844381 1 10 (187705735890370) box10672_15_gram31 box10672_15_gram34
private theorem box10672_15_gram30_checked : box10672_15_gram30.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram30_run box10672_15_gram30_left_eq box10672_15_gram30_right_eq box10672_15_gram31_checked box10672_15_gram34_checked

def box10672_15_gram28 : Tree 12 := .split 1 0x51a4 1 8 (182007776334833) box10672_15_gram29 box10672_15_gram30
private theorem box10672_15_gram28_checked : box10672_15_gram28.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram28_run box10672_15_gram28_left_eq box10672_15_gram28_right_eq box10672_15_gram29_checked box10672_15_gram30_checked

def box10672_15_gram20 : Tree 12 := .split 0 0x0 1 10 (165712614131302) box10672_15_gram21 box10672_15_gram28
private theorem box10672_15_gram20_checked : box10672_15_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram20_run box10672_15_gram20_left_eq box10672_15_gram20_right_eq box10672_15_gram21_checked box10672_15_gram28_checked

def box10672_15_gram18 : Tree 12 := .split 5 0x81434310403143104031 1 8 (154316695020228) box10672_15_gram19 box10672_15_gram20
private theorem box10672_15_gram18_checked : box10672_15_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_15_gram18_run box10672_15_gram18_left_eq box10672_15_gram18_right_eq box10672_15_gram19_checked box10672_15_gram20_checked

def box10672_15_gram0 : Tree 12 := .split 8 0x2130321064a543919041403121304210 1 10 (121726370613165) box10672_15_gram1 box10672_15_gram18
private theorem box10672_15_gram0_checked : box10672_15_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_15_start = true :=
  Tree.checkToFrom_split_eq box10672_15_gram0_run box10672_15_gram0_left_eq box10672_15_gram0_right_eq box10672_15_gram1_checked box10672_15_gram18_checked

def box10672_15 : CoherenceTree 12 := .box box10672_15_gram0

theorem box10672_15_checked : box10672_15.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10672_15_gram0)
    box10672_15_start_eq box10672_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
