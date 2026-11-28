module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13172_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box13172_5_start : Option (Grid 12) := box13172_5_startRows.map Grid.ofRows
private theorem box13172_5_start_eq : (some (angleStart row13172Pattern row13172Cuts (205635062673177, 206004498580110))) = box13172_5_start := by decide +kernel

private def box13172_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_start.bind (run row13172Orientation.signs 14 0x60b8b0864271213086b964b942a7a9b6a276b085a3726372a0723270))).map Grid.toRows)
private def box13172_5_gram0_run0 : Option (Grid 12) := box13172_5_gram0_run0Rows.map Grid.ofRows
private theorem box13172_5_gram0_run0_eq : (box13172_5_start.bind (run row13172Orientation.signs 14 0x60b8b0864271213086b964b942a7a9b6a276b085a3726372a0723270)) = box13172_5_gram0_run0 := by decide +kernel

private theorem box13172_5_gram0_run : box13172_5_start.bind (run row13172Orientation.signs 14 0x60b8b0864271213086b964b942a7a9b6a276b085a3726372a0723270) = box13172_5_gram0_run0 :=
  box13172_5_gram0_run0_eq

private def box13172_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram0_run0 0 0 3 4 (111863161276460) false).map Grid.toRows)
private def box13172_5_gram0_left : Option (Grid 12) := box13172_5_gram0_leftRows.map Grid.ofRows
private theorem box13172_5_gram0_left_eq : splitChild? row13172Orientation.signs box13172_5_gram0_run0 0 0 3 4 (111863161276460) false = box13172_5_gram0_left := by decide +kernel

private def box13172_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram0_run0 0 0 3 4 (111863161276460) true).map Grid.toRows)
private def box13172_5_gram0_right : Option (Grid 12) := box13172_5_gram0_rightRows.map Grid.ofRows
private theorem box13172_5_gram0_right_eq : splitChild? row13172Orientation.signs box13172_5_gram0_run0 0 0 3 4 (111863161276460) true = box13172_5_gram0_right := by decide +kernel

private def box13172_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram0_left.bind (run row13172Orientation.signs 3 0xa57454baa574))).map Grid.toRows)
private def box13172_5_gram1_run0 : Option (Grid 12) := box13172_5_gram1_run0Rows.map Grid.ofRows
private theorem box13172_5_gram1_run0_eq : (box13172_5_gram0_left.bind (run row13172Orientation.signs 3 0xa57454baa574)) = box13172_5_gram1_run0 := by decide +kernel

private theorem box13172_5_gram1_run : box13172_5_gram0_left.bind (run row13172Orientation.signs 3 0xa57454baa574) = box13172_5_gram1_run0 :=
  box13172_5_gram1_run0_eq

private def box13172_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram1_run0 0 0 3 10 (-116345879972849) false).map Grid.toRows)
private def box13172_5_gram1_left : Option (Grid 12) := box13172_5_gram1_leftRows.map Grid.ofRows
private theorem box13172_5_gram1_left_eq : splitChild? row13172Orientation.signs box13172_5_gram1_run0 0 0 3 10 (-116345879972849) false = box13172_5_gram1_left := by decide +kernel

private def box13172_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram1_run0 0 0 3 10 (-116345879972849) true).map Grid.toRows)
private def box13172_5_gram1_right : Option (Grid 12) := box13172_5_gram1_rightRows.map Grid.ofRows
private theorem box13172_5_gram1_right_eq : splitChild? row13172Orientation.signs box13172_5_gram1_run0 0 0 3 10 (-116345879972849) true = box13172_5_gram1_right := by decide +kernel

private def box13172_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7))).map Grid.toRows)
private def box13172_5_gram2_run0 : Option (Grid 12) := box13172_5_gram2_run0Rows.map Grid.ofRows
private theorem box13172_5_gram2_run0_eq : (box13172_5_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7)) = box13172_5_gram2_run0 := by decide +kernel

private theorem box13172_5_gram2_run : box13172_5_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7) = box13172_5_gram2_run0 :=
  box13172_5_gram2_run0_eq

private def box13172_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram2_run0 0 0 3 4 (65423357757073) false).map Grid.toRows)
private def box13172_5_gram2_left : Option (Grid 12) := box13172_5_gram2_leftRows.map Grid.ofRows
private theorem box13172_5_gram2_left_eq : splitChild? row13172Orientation.signs box13172_5_gram2_run0 0 0 3 4 (65423357757073) false = box13172_5_gram2_left := by decide +kernel

private def box13172_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram2_run0 0 0 3 4 (65423357757073) true).map Grid.toRows)
private def box13172_5_gram2_right : Option (Grid 12) := box13172_5_gram2_rightRows.map Grid.ofRows
private theorem box13172_5_gram2_right_eq : splitChild? row13172Orientation.signs box13172_5_gram2_run0 0 0 3 4 (65423357757073) true = box13172_5_gram2_right := by decide +kernel

private def box13172_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram2_left.bind (run row13172Orientation.signs 32 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342b7417421427021703240b1a792a642a6b296a2969384537432745483845392437043a27142714071b7416480847021703240b1a7538792a642a6a276b7a5b385a5b4938487538453704376a2b142a271427140712170538753745483875370435387537454838753705350435374548353745483847387535374548384734031))).map Grid.toRows)
private def box13172_5_gram3_run0 : Option (Grid 12) := box13172_5_gram3_run0Rows.map Grid.ofRows
private theorem box13172_5_gram3_run0_eq : (box13172_5_gram2_left.bind (run row13172Orientation.signs 32 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342b7417421427021703240b1a792a642a6b296a2969384537432745483845392437043a27142714071b7416480847021703240b1a7538792a642a6a276b7a5b385a5b4938487538453704376a2b142a271427140712170538753745483875370435387537454838753705350435374548353745483847387535374548384734031)) = box13172_5_gram3_run0 := by decide +kernel

private def box13172_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram3_run0.bind (run row13172Orientation.signs 32 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342b7417421427021703240b1a792a642a6b296a2969384537432745483845392437043a27142714071b7416480847021703240b1a7538792a642a6a276b7a5b385))).map Grid.toRows)
private def box13172_5_gram3_run32 : Option (Grid 12) := box13172_5_gram3_run32Rows.map Grid.ofRows
private theorem box13172_5_gram3_run32_eq : (box13172_5_gram3_run0.bind (run row13172Orientation.signs 32 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342b7417421427021703240b1a792a642a6b296a2969384537432745483845392437043a27142714071b7416480847021703240b1a7538792a642a6a276b7a5b385)) = box13172_5_gram3_run32 := by decide +kernel

private def box13172_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram3_run32.bind (run row13172Orientation.signs 14 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342))).map Grid.toRows)
private def box13172_5_gram3_run64 : Option (Grid 12) := box13172_5_gram3_run64Rows.map Grid.ofRows
private theorem box13172_5_gram3_run64_eq : (box13172_5_gram3_run32.bind (run row13172Orientation.signs 14 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342)) = box13172_5_gram3_run64 := by decide +kernel

private theorem box13172_5_gram3_run : box13172_5_gram2_left.bind (run row13172Orientation.signs 78 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342b7417421427021703240b1a792a642a6b296a2969384537432745483845392437043a27142714071b7416480847021703240b1a7538792a642a6a276b7a5b385a5b4938487538453704376a2b142a271427140712170538753745483875370435387537454838753705350435374548353745483847387535374548384734031) = box13172_5_gram3_run64 :=
  run_from_eq row13172Orientation.signs 32 46 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342b7417421427021703240b1a792a642a6b296a2969384537432745483845392437043a27142714071b7416480847021703240b1a7538792a642a6a276b7a5b385a5b4938487538453704376a2b142a271427140712170538753745483875370435387537454838753705350435374548353745483847387535374548384734031 box13172_5_gram3_run0_eq (run_from_eq row13172Orientation.signs 32 14 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342b7417421427021703240b1a792a642a6b296a2969384537432745483845392437043a27142714071b7416480847021703240b1a7538792a642a6a276b7a5b385 box13172_5_gram3_run32_eq (box13172_5_gram3_run64_eq))

def box13172_5_gram3 : Tree 12 := .close 78 0x312032a7a29672b5a3b4b7a492742174b254978387534372b3529342b7417421427021703240b1a792a642a6b296a2969384537432745483845392437043a27142714071b7416480847021703240b1a7538792a642a6a276b7a5b385a5b4938487538453704376a2b142a271427140712170538753745483875370435387537454838753705350435374548353745483847387535374548384734031
private theorem box13172_5_gram3_checked : box13172_5_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box13172_5_gram3_run (by decide +kernel)

private def box13172_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram2_right.bind (run row13172Orientation.signs 12 0x93b8b341b1a7b741b340b14090b8a0b4b041a04190414031))).map Grid.toRows)
private def box13172_5_gram4_run0 : Option (Grid 12) := box13172_5_gram4_run0Rows.map Grid.ofRows
private theorem box13172_5_gram4_run0_eq : (box13172_5_gram2_right.bind (run row13172Orientation.signs 12 0x93b8b341b1a7b741b340b14090b8a0b4b041a04190414031)) = box13172_5_gram4_run0 := by decide +kernel

private theorem box13172_5_gram4_run : box13172_5_gram2_right.bind (run row13172Orientation.signs 12 0x93b8b341b1a7b741b340b14090b8a0b4b041a04190414031) = box13172_5_gram4_run0 :=
  box13172_5_gram4_run0_eq

private def box13172_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram4_run0 0 0 3 10 (-150784924226044) false).map Grid.toRows)
private def box13172_5_gram4_left : Option (Grid 12) := box13172_5_gram4_leftRows.map Grid.ofRows
private theorem box13172_5_gram4_left_eq : splitChild? row13172Orientation.signs box13172_5_gram4_run0 0 0 3 10 (-150784924226044) false = box13172_5_gram4_left := by decide +kernel

private def box13172_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram4_run0 0 0 3 10 (-150784924226044) true).map Grid.toRows)
private def box13172_5_gram4_right : Option (Grid 12) := box13172_5_gram4_rightRows.map Grid.ofRows
private theorem box13172_5_gram4_right_eq : splitChild? row13172Orientation.signs box13172_5_gram4_run0 0 0 3 10 (-150784924226044) true = box13172_5_gram4_right := by decide +kernel

private def box13172_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram4_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_5_gram5_run0 : Option (Grid 12) := box13172_5_gram5_run0Rows.map Grid.ofRows
private theorem box13172_5_gram5_run0_eq : (box13172_5_gram4_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_5_gram5_run0 := by decide +kernel

private theorem box13172_5_gram5_run : box13172_5_gram4_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_5_gram5_run0 :=
  box13172_5_gram5_run0_eq

def box13172_5_gram5 : Tree 12 := .close 1 0xa043
private theorem box13172_5_gram5_checked : box13172_5_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box13172_5_gram5_run (by decide +kernel)

private def box13172_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram4_right.bind (run row13172Orientation.signs 7 0xa8738740847063b8b3a742a670a3))).map Grid.toRows)
private def box13172_5_gram6_run0 : Option (Grid 12) := box13172_5_gram6_run0Rows.map Grid.ofRows
private theorem box13172_5_gram6_run0_eq : (box13172_5_gram4_right.bind (run row13172Orientation.signs 7 0xa8738740847063b8b3a742a670a3)) = box13172_5_gram6_run0 := by decide +kernel

private theorem box13172_5_gram6_run : box13172_5_gram4_right.bind (run row13172Orientation.signs 7 0xa8738740847063b8b3a742a670a3) = box13172_5_gram6_run0 :=
  box13172_5_gram6_run0_eq

private def box13172_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram6_run0 0 0 3 4 (88643259516766) false).map Grid.toRows)
private def box13172_5_gram6_left : Option (Grid 12) := box13172_5_gram6_leftRows.map Grid.ofRows
private theorem box13172_5_gram6_left_eq : splitChild? row13172Orientation.signs box13172_5_gram6_run0 0 0 3 4 (88643259516766) false = box13172_5_gram6_left := by decide +kernel

private def box13172_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram6_run0 0 0 3 4 (88643259516766) true).map Grid.toRows)
private def box13172_5_gram6_right : Option (Grid 12) := box13172_5_gram6_rightRows.map Grid.ofRows
private theorem box13172_5_gram6_right_eq : splitChild? row13172Orientation.signs box13172_5_gram6_run0 0 0 3 4 (88643259516766) true = box13172_5_gram6_right := by decide +kernel

private def box13172_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram6_left.bind (run row13172Orientation.signs 16 0x432032a742a6a2969243a27192316480427021703240a9b8a8b3914370434031))).map Grid.toRows)
private def box13172_5_gram7_run0 : Option (Grid 12) := box13172_5_gram7_run0Rows.map Grid.ofRows
private theorem box13172_5_gram7_run0_eq : (box13172_5_gram6_left.bind (run row13172Orientation.signs 16 0x432032a742a6a2969243a27192316480427021703240a9b8a8b3914370434031)) = box13172_5_gram7_run0 := by decide +kernel

private theorem box13172_5_gram7_run : box13172_5_gram6_left.bind (run row13172Orientation.signs 16 0x432032a742a6a2969243a27192316480427021703240a9b8a8b3914370434031) = box13172_5_gram7_run0 :=
  box13172_5_gram7_run0_eq

def box13172_5_gram7 : Tree 12 := .close 16 0x432032a742a6a2969243a27192316480427021703240a9b8a8b3914370434031
private theorem box13172_5_gram7_checked : box13172_5_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box13172_5_gram7_run (by decide +kernel)

private def box13172_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram6_right.bind (run row13172Orientation.signs 13 0x9340431093b890a6a086a0b4b3a4a8b360a3a943a043b3414031))).map Grid.toRows)
private def box13172_5_gram8_run0 : Option (Grid 12) := box13172_5_gram8_run0Rows.map Grid.ofRows
private theorem box13172_5_gram8_run0_eq : (box13172_5_gram6_right.bind (run row13172Orientation.signs 13 0x9340431093b890a6a086a0b4b3a4a8b360a3a943a043b3414031)) = box13172_5_gram8_run0 := by decide +kernel

private theorem box13172_5_gram8_run : box13172_5_gram6_right.bind (run row13172Orientation.signs 13 0x9340431093b890a6a086a0b4b3a4a8b360a3a943a043b3414031) = box13172_5_gram8_run0 :=
  box13172_5_gram8_run0_eq

def box13172_5_gram8 : Tree 12 := .close 13 0x9340431093b890a6a086a0b4b3a4a8b360a3a943a043b3414031
private theorem box13172_5_gram8_checked : box13172_5_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box13172_5_gram8_run (by decide +kernel)

def box13172_5_gram6 : Tree 12 := .split 7 0xa8738740847063b8b3a742a670a3 3 4 (88643259516766) box13172_5_gram7 box13172_5_gram8
private theorem box13172_5_gram6_checked : box13172_5_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box13172_5_gram6_run box13172_5_gram6_left_eq box13172_5_gram6_right_eq box13172_5_gram7_checked box13172_5_gram8_checked

def box13172_5_gram4 : Tree 12 := .split 12 0x93b8b341b1a7b741b340b14090b8a0b4b041a04190414031 3 10 (-150784924226044) box13172_5_gram5 box13172_5_gram6
private theorem box13172_5_gram4_checked : box13172_5_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_5_gram4_run box13172_5_gram4_left_eq box13172_5_gram4_right_eq box13172_5_gram5_checked box13172_5_gram6_checked

def box13172_5_gram2 : Tree 12 := .split 2 0x875353a7 3 4 (65423357757073) box13172_5_gram3 box13172_5_gram4
private theorem box13172_5_gram2_checked : box13172_5_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_5_gram2_run box13172_5_gram2_left_eq box13172_5_gram2_right_eq box13172_5_gram3_checked box13172_5_gram4_checked

private theorem box13172_5_gram9_run : box13172_5_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_5_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_5_gram1_right

private def box13172_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram1_right 0 0 3 4 (65423357757073) false).map Grid.toRows)
private def box13172_5_gram9_left : Option (Grid 12) := box13172_5_gram9_leftRows.map Grid.ofRows
private theorem box13172_5_gram9_left_eq : splitChild? row13172Orientation.signs box13172_5_gram1_right 0 0 3 4 (65423357757073) false = box13172_5_gram9_left := by decide +kernel

private def box13172_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram1_right 0 0 3 4 (65423357757073) true).map Grid.toRows)
private def box13172_5_gram9_right : Option (Grid 12) := box13172_5_gram9_rightRows.map Grid.ofRows
private theorem box13172_5_gram9_right_eq : splitChild? row13172Orientation.signs box13172_5_gram1_right 0 0 3 4 (65423357757073) true = box13172_5_gram9_right := by decide +kernel

private def box13172_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram9_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_5_gram10_run0 : Option (Grid 12) := box13172_5_gram10_run0Rows.map Grid.ofRows
private theorem box13172_5_gram10_run0_eq : (box13172_5_gram9_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_5_gram10_run0 := by decide +kernel

private theorem box13172_5_gram10_run : box13172_5_gram9_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_5_gram10_run0 :=
  box13172_5_gram10_run0_eq

private def box13172_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram10_run0 0 0 3 10 (-71516570669219) false).map Grid.toRows)
private def box13172_5_gram10_left : Option (Grid 12) := box13172_5_gram10_leftRows.map Grid.ofRows
private theorem box13172_5_gram10_left_eq : splitChild? row13172Orientation.signs box13172_5_gram10_run0 0 0 3 10 (-71516570669219) false = box13172_5_gram10_left := by decide +kernel

private def box13172_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram10_run0 0 0 3 10 (-71516570669219) true).map Grid.toRows)
private def box13172_5_gram10_right : Option (Grid 12) := box13172_5_gram10_rightRows.map Grid.ofRows
private theorem box13172_5_gram10_right_eq : splitChild? row13172Orientation.signs box13172_5_gram10_run0 0 0 3 10 (-71516570669219) true = box13172_5_gram10_right := by decide +kernel

private theorem box13172_5_gram11_run : box13172_5_gram10_left.bind (run row13172Orientation.signs 0 0x0) = box13172_5_gram10_left :=
  run_from_zero row13172Orientation.signs 0 box13172_5_gram10_left

private def box13172_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram10_left 0 0 3 4 (42203455997379) false).map Grid.toRows)
private def box13172_5_gram11_left : Option (Grid 12) := box13172_5_gram11_leftRows.map Grid.ofRows
private theorem box13172_5_gram11_left_eq : splitChild? row13172Orientation.signs box13172_5_gram10_left 0 0 3 4 (42203455997379) false = box13172_5_gram11_left := by decide +kernel

private def box13172_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram10_left 0 0 3 4 (42203455997379) true).map Grid.toRows)
private def box13172_5_gram11_right : Option (Grid 12) := box13172_5_gram11_rightRows.map Grid.ofRows
private theorem box13172_5_gram11_right_eq : splitChild? row13172Orientation.signs box13172_5_gram10_left 0 0 3 4 (42203455997379) true = box13172_5_gram11_right := by decide +kernel

private def box13172_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram11_left.bind (run row13172Orientation.signs 6 0xa043a0714071a07370434031))).map Grid.toRows)
private def box13172_5_gram12_run0 : Option (Grid 12) := box13172_5_gram12_run0Rows.map Grid.ofRows
private theorem box13172_5_gram12_run0_eq : (box13172_5_gram11_left.bind (run row13172Orientation.signs 6 0xa043a0714071a07370434031)) = box13172_5_gram12_run0 := by decide +kernel

private theorem box13172_5_gram12_run : box13172_5_gram11_left.bind (run row13172Orientation.signs 6 0xa043a0714071a07370434031) = box13172_5_gram12_run0 :=
  box13172_5_gram12_run0_eq

def box13172_5_gram12 : Tree 12 := .close 6 0xa043a0714071a07370434031
private theorem box13172_5_gram12_checked : box13172_5_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box13172_5_gram12_run (by decide +kernel)

private def box13172_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram11_right.bind (run row13172Orientation.signs 10 0x7430431070a340a3a043a031a0737043a0414031))).map Grid.toRows)
private def box13172_5_gram13_run0 : Option (Grid 12) := box13172_5_gram13_run0Rows.map Grid.ofRows
private theorem box13172_5_gram13_run0_eq : (box13172_5_gram11_right.bind (run row13172Orientation.signs 10 0x7430431070a340a3a043a031a0737043a0414031)) = box13172_5_gram13_run0 := by decide +kernel

private theorem box13172_5_gram13_run : box13172_5_gram11_right.bind (run row13172Orientation.signs 10 0x7430431070a340a3a043a031a0737043a0414031) = box13172_5_gram13_run0 :=
  box13172_5_gram13_run0_eq

def box13172_5_gram13 : Tree 12 := .close 10 0x7430431070a340a3a043a031a0737043a0414031
private theorem box13172_5_gram13_checked : box13172_5_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box13172_5_gram13_run (by decide +kernel)

def box13172_5_gram11 : Tree 12 := .split 0 0x0 3 4 (42203455997379) box13172_5_gram12 box13172_5_gram13
private theorem box13172_5_gram11_checked : box13172_5_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box13172_5_gram11_run box13172_5_gram11_left_eq box13172_5_gram11_right_eq box13172_5_gram12_checked box13172_5_gram13_checked

private def box13172_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram10_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031))).map Grid.toRows)
private def box13172_5_gram14_run0 : Option (Grid 12) := box13172_5_gram14_run0Rows.map Grid.ofRows
private theorem box13172_5_gram14_run0_eq : (box13172_5_gram10_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031)) = box13172_5_gram14_run0 := by decide +kernel

private theorem box13172_5_gram14_run : box13172_5_gram10_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031) = box13172_5_gram14_run0 :=
  box13172_5_gram14_run0_eq

def box13172_5_gram14 : Tree 12 := .close 5 0x7043703232a770a3a031
private theorem box13172_5_gram14_checked : box13172_5_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box13172_5_gram14_run (by decide +kernel)

def box13172_5_gram10 : Tree 12 := .split 1 0x4031 3 10 (-71516570669219) box13172_5_gram11 box13172_5_gram14
private theorem box13172_5_gram10_checked : box13172_5_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box13172_5_gram10_run box13172_5_gram10_left_eq box13172_5_gram10_right_eq box13172_5_gram11_checked box13172_5_gram14_checked

private def box13172_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram9_right.bind (run row13172Orientation.signs 18 0x213093b863b8b1a7b741b34132a0b34090b8b1a7b741a031b140a0b4b041a04190414031))).map Grid.toRows)
private def box13172_5_gram15_run0 : Option (Grid 12) := box13172_5_gram15_run0Rows.map Grid.ofRows
private theorem box13172_5_gram15_run0_eq : (box13172_5_gram9_right.bind (run row13172Orientation.signs 18 0x213093b863b8b1a7b741b34132a0b34090b8b1a7b741a031b140a0b4b041a04190414031)) = box13172_5_gram15_run0 := by decide +kernel

private theorem box13172_5_gram15_run : box13172_5_gram9_right.bind (run row13172Orientation.signs 18 0x213093b863b8b1a7b741b34132a0b34090b8b1a7b741a031b140a0b4b041a04190414031) = box13172_5_gram15_run0 :=
  box13172_5_gram15_run0_eq

private def box13172_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram15_run0 0 0 3 10 (-71516570669219) false).map Grid.toRows)
private def box13172_5_gram15_left : Option (Grid 12) := box13172_5_gram15_leftRows.map Grid.ofRows
private theorem box13172_5_gram15_left_eq : splitChild? row13172Orientation.signs box13172_5_gram15_run0 0 0 3 10 (-71516570669219) false = box13172_5_gram15_left := by decide +kernel

private def box13172_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram15_run0 0 0 3 10 (-71516570669219) true).map Grid.toRows)
private def box13172_5_gram15_right : Option (Grid 12) := box13172_5_gram15_rightRows.map Grid.ofRows
private theorem box13172_5_gram15_right_eq : splitChild? row13172Orientation.signs box13172_5_gram15_run0 0 0 3 10 (-71516570669219) true = box13172_5_gram15_right := by decide +kernel

private def box13172_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram15_left.bind (run row13172Orientation.signs 6 0x213032a060b8b3a7b0a4a031))).map Grid.toRows)
private def box13172_5_gram16_run0 : Option (Grid 12) := box13172_5_gram16_run0Rows.map Grid.ofRows
private theorem box13172_5_gram16_run0_eq : (box13172_5_gram15_left.bind (run row13172Orientation.signs 6 0x213032a060b8b3a7b0a4a031)) = box13172_5_gram16_run0 := by decide +kernel

private theorem box13172_5_gram16_run : box13172_5_gram15_left.bind (run row13172Orientation.signs 6 0x213032a060b8b3a7b0a4a031) = box13172_5_gram16_run0 :=
  box13172_5_gram16_run0_eq

private def box13172_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram16_run0 0 0 3 4 (88643259516766) false).map Grid.toRows)
private def box13172_5_gram16_left : Option (Grid 12) := box13172_5_gram16_leftRows.map Grid.ofRows
private theorem box13172_5_gram16_left_eq : splitChild? row13172Orientation.signs box13172_5_gram16_run0 0 0 3 4 (88643259516766) false = box13172_5_gram16_left := by decide +kernel

private def box13172_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_5_gram16_run0 0 0 3 4 (88643259516766) true).map Grid.toRows)
private def box13172_5_gram16_right : Option (Grid 12) := box13172_5_gram16_rightRows.map Grid.ofRows
private theorem box13172_5_gram16_right_eq : splitChild? row13172Orientation.signs box13172_5_gram16_run0 0 0 3 4 (88643259516766) true = box13172_5_gram16_right := by decide +kernel

private def box13172_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram16_left.bind (run row13172Orientation.signs 10 0x432042a632a6a2716480217063b993b87043b341))).map Grid.toRows)
private def box13172_5_gram17_run0 : Option (Grid 12) := box13172_5_gram17_run0Rows.map Grid.ofRows
private theorem box13172_5_gram17_run0_eq : (box13172_5_gram16_left.bind (run row13172Orientation.signs 10 0x432042a632a6a2716480217063b993b87043b341)) = box13172_5_gram17_run0 := by decide +kernel

private theorem box13172_5_gram17_run : box13172_5_gram16_left.bind (run row13172Orientation.signs 10 0x432042a632a6a2716480217063b993b87043b341) = box13172_5_gram17_run0 :=
  box13172_5_gram17_run0_eq

def box13172_5_gram17 : Tree 12 := .close 10 0x432042a632a6a2716480217063b993b87043b341
private theorem box13172_5_gram17_checked : box13172_5_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box13172_5_gram17_run (by decide +kernel)

private def box13172_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram16_right.bind (run row13172Orientation.signs 32 0x90747493709397839062403192a0a9409740874093409730431093b890a6a296a096a0b4a9b3b04390437043b341923140319340431093b860b890a6a9b39143b0439043b3414031))).map Grid.toRows)
private def box13172_5_gram18_run0 : Option (Grid 12) := box13172_5_gram18_run0Rows.map Grid.ofRows
private theorem box13172_5_gram18_run0_eq : (box13172_5_gram16_right.bind (run row13172Orientation.signs 32 0x90747493709397839062403192a0a9409740874093409730431093b890a6a296a096a0b4a9b3b04390437043b341923140319340431093b860b890a6a9b39143b0439043b3414031)) = box13172_5_gram18_run0 := by decide +kernel

private def box13172_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram18_run0.bind (run row13172Orientation.signs 4 0x9074749370939783))).map Grid.toRows)
private def box13172_5_gram18_run32 : Option (Grid 12) := box13172_5_gram18_run32Rows.map Grid.ofRows
private theorem box13172_5_gram18_run32_eq : (box13172_5_gram18_run0.bind (run row13172Orientation.signs 4 0x9074749370939783)) = box13172_5_gram18_run32 := by decide +kernel

private theorem box13172_5_gram18_run : box13172_5_gram16_right.bind (run row13172Orientation.signs 36 0x90747493709397839062403192a0a9409740874093409730431093b890a6a296a096a0b4a9b3b04390437043b341923140319340431093b860b890a6a9b39143b0439043b3414031) = box13172_5_gram18_run32 :=
  run_from_eq row13172Orientation.signs 32 4 0x90747493709397839062403192a0a9409740874093409730431093b890a6a296a096a0b4a9b3b04390437043b341923140319340431093b860b890a6a9b39143b0439043b3414031 box13172_5_gram18_run0_eq (box13172_5_gram18_run32_eq)

def box13172_5_gram18 : Tree 12 := .close 36 0x90747493709397839062403192a0a9409740874093409730431093b890a6a296a096a0b4a9b3b04390437043b341923140319340431093b860b890a6a9b39143b0439043b3414031
private theorem box13172_5_gram18_checked : box13172_5_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box13172_5_gram18_run (by decide +kernel)

def box13172_5_gram16 : Tree 12 := .split 6 0x213032a060b8b3a7b0a4a031 3 4 (88643259516766) box13172_5_gram17 box13172_5_gram18
private theorem box13172_5_gram16_checked : box13172_5_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box13172_5_gram16_run box13172_5_gram16_left_eq box13172_5_gram16_right_eq box13172_5_gram17_checked box13172_5_gram18_checked

private def box13172_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram15_right.bind (run row13172Orientation.signs 5 0x312032a621a3a23163a0))).map Grid.toRows)
private def box13172_5_gram19_run0 : Option (Grid 12) := box13172_5_gram19_run0Rows.map Grid.ofRows
private theorem box13172_5_gram19_run0_eq : (box13172_5_gram15_right.bind (run row13172Orientation.signs 5 0x312032a621a3a23163a0)) = box13172_5_gram19_run0 := by decide +kernel

private theorem box13172_5_gram19_run : box13172_5_gram15_right.bind (run row13172Orientation.signs 5 0x312032a621a3a23163a0) = box13172_5_gram19_run0 :=
  box13172_5_gram19_run0_eq

def box13172_5_gram19 : Tree 12 := .close 5 0x312032a621a3a23163a0
private theorem box13172_5_gram19_checked : box13172_5_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box13172_5_gram19_run (by decide +kernel)

def box13172_5_gram15 : Tree 12 := .split 18 0x213093b863b8b1a7b741b34132a0b34090b8b1a7b741a031b140a0b4b041a04190414031 3 10 (-71516570669219) box13172_5_gram16 box13172_5_gram19
private theorem box13172_5_gram15_checked : box13172_5_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box13172_5_gram15_run box13172_5_gram15_left_eq box13172_5_gram15_right_eq box13172_5_gram16_checked box13172_5_gram19_checked

def box13172_5_gram9 : Tree 12 := .split 0 0x0 3 4 (65423357757073) box13172_5_gram10 box13172_5_gram15
private theorem box13172_5_gram9_checked : box13172_5_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_5_gram9_run box13172_5_gram9_left_eq box13172_5_gram9_right_eq box13172_5_gram10_checked box13172_5_gram15_checked

def box13172_5_gram1 : Tree 12 := .split 3 0xa57454baa574 3 10 (-116345879972849) box13172_5_gram2 box13172_5_gram9
private theorem box13172_5_gram1_checked : box13172_5_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_5_gram1_run box13172_5_gram1_left_eq box13172_5_gram1_right_eq box13172_5_gram2_checked box13172_5_gram9_checked

private def box13172_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_5_gram0_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_5_gram20_run0 : Option (Grid 12) := box13172_5_gram20_run0Rows.map Grid.ofRows
private theorem box13172_5_gram20_run0_eq : (box13172_5_gram0_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_5_gram20_run0 := by decide +kernel

private theorem box13172_5_gram20_run : box13172_5_gram0_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_5_gram20_run0 :=
  box13172_5_gram20_run0_eq

def box13172_5_gram20 : Tree 12 := .close 1 0x3041
private theorem box13172_5_gram20_checked : box13172_5_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box13172_5_gram20_run (by decide +kernel)

def box13172_5_gram0 : Tree 12 := .split 14 0x60b8b0864271213086b964b942a7a9b6a276b085a3726372a0723270 3 4 (111863161276460) box13172_5_gram1 box13172_5_gram20
private theorem box13172_5_gram0_checked : box13172_5_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_5_start = true :=
  Tree.checkToFrom_split_eq box13172_5_gram0_run box13172_5_gram0_left_eq box13172_5_gram0_right_eq box13172_5_gram1_checked box13172_5_gram20_checked

def box13172_5 : CoherenceTree 12 := .box box13172_5_gram0

theorem box13172_5_checked : box13172_5.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box13172_5_gram0)
    box13172_5_start_eq box13172_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
