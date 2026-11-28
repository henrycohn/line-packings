module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13172_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box13172_2_start : Option (Grid 12) := box13172_2_startRows.map Grid.ofRows
private theorem box13172_2_start_eq : (some (angleStart row13172Pattern row13172Cuts (204526754952379, 204896190859312))) = box13172_2_start := by decide +kernel

private def box13172_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_start.bind (run row13172Orientation.signs 13 0x42b560b8b2969286b086213086b964b942a7a9b6a276b0853270))).map Grid.toRows)
private def box13172_2_gram0_run0 : Option (Grid 12) := box13172_2_gram0_run0Rows.map Grid.ofRows
private theorem box13172_2_gram0_run0_eq : (box13172_2_start.bind (run row13172Orientation.signs 13 0x42b560b8b2969286b086213086b964b942a7a9b6a276b0853270)) = box13172_2_gram0_run0 := by decide +kernel

private theorem box13172_2_gram0_run : box13172_2_start.bind (run row13172Orientation.signs 13 0x42b560b8b2969286b086213086b964b942a7a9b6a276b0853270) = box13172_2_gram0_run0 :=
  box13172_2_gram0_run0_eq

private def box13172_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_2_gram0_run0 0 0 3 4 (110324860391599) false).map Grid.toRows)
private def box13172_2_gram0_left : Option (Grid 12) := box13172_2_gram0_leftRows.map Grid.ofRows
private theorem box13172_2_gram0_left_eq : splitChild? row13172Orientation.signs box13172_2_gram0_run0 0 0 3 4 (110324860391599) false = box13172_2_gram0_left := by decide +kernel

private def box13172_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_2_gram0_run0 0 0 3 4 (110324860391599) true).map Grid.toRows)
private def box13172_2_gram0_right : Option (Grid 12) := box13172_2_gram0_rightRows.map Grid.ofRows
private theorem box13172_2_gram0_right_eq : splitChild? row13172Orientation.signs box13172_2_gram0_run0 0 0 3 4 (110324860391599) true = box13172_2_gram0_right := by decide +kernel

private def box13172_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram0_left.bind (run row13172Orientation.signs 1 0xa574))).map Grid.toRows)
private def box13172_2_gram1_run0 : Option (Grid 12) := box13172_2_gram1_run0Rows.map Grid.ofRows
private theorem box13172_2_gram1_run0_eq : (box13172_2_gram0_left.bind (run row13172Orientation.signs 1 0xa574)) = box13172_2_gram1_run0 := by decide +kernel

private theorem box13172_2_gram1_run : box13172_2_gram0_left.bind (run row13172Orientation.signs 1 0xa574) = box13172_2_gram1_run0 :=
  box13172_2_gram1_run0_eq

private def box13172_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_2_gram1_run0 0 0 3 10 (-112961644290728) false).map Grid.toRows)
private def box13172_2_gram1_left : Option (Grid 12) := box13172_2_gram1_leftRows.map Grid.ofRows
private theorem box13172_2_gram1_left_eq : splitChild? row13172Orientation.signs box13172_2_gram1_run0 0 0 3 10 (-112961644290728) false = box13172_2_gram1_left := by decide +kernel

private def box13172_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_2_gram1_run0 0 0 3 10 (-112961644290728) true).map Grid.toRows)
private def box13172_2_gram1_right : Option (Grid 12) := box13172_2_gram1_rightRows.map Grid.ofRows
private theorem box13172_2_gram1_right_eq : splitChild? row13172Orientation.signs box13172_2_gram1_run0 0 0 3 10 (-112961644290728) true = box13172_2_gram1_right := by decide +kernel

private def box13172_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram1_left.bind (run row13172Orientation.signs 3 0x875363a753a7))).map Grid.toRows)
private def box13172_2_gram2_run0 : Option (Grid 12) := box13172_2_gram2_run0Rows.map Grid.ofRows
private theorem box13172_2_gram2_run0_eq : (box13172_2_gram1_left.bind (run row13172Orientation.signs 3 0x875363a753a7)) = box13172_2_gram2_run0 := by decide +kernel

private theorem box13172_2_gram2_run : box13172_2_gram1_left.bind (run row13172Orientation.signs 3 0x875363a753a7) = box13172_2_gram2_run0 :=
  box13172_2_gram2_run0_eq

private def box13172_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_2_gram2_run0 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box13172_2_gram2_left : Option (Grid 12) := box13172_2_gram2_leftRows.map Grid.ofRows
private theorem box13172_2_gram2_left_eq : splitChild? row13172Orientation.signs box13172_2_gram2_run0 0 0 3 4 (63039195157742) false = box13172_2_gram2_left := by decide +kernel

private def box13172_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_2_gram2_run0 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box13172_2_gram2_right : Option (Grid 12) := box13172_2_gram2_rightRows.map Grid.ofRows
private theorem box13172_2_gram2_right_eq : splitChild? row13172Orientation.signs box13172_2_gram2_run0 0 0 3 4 (63039195157742) true = box13172_2_gram2_right := by decide +kernel

private def box13172_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram2_left.bind (run row13172Orientation.signs 32 0x429792b692a642a69785b254547395439243a27142712170538742b5938454838753845370435374705454835043b2969286537482545483847387534271213053743274548384734031))).map Grid.toRows)
private def box13172_2_gram3_run0 : Option (Grid 12) := box13172_2_gram3_run0Rows.map Grid.ofRows
private theorem box13172_2_gram3_run0_eq : (box13172_2_gram2_left.bind (run row13172Orientation.signs 32 0x429792b692a642a69785b254547395439243a27142712170538742b5938454838753845370435374705454835043b2969286537482545483847387534271213053743274548384734031)) = box13172_2_gram3_run0 := by decide +kernel

private def box13172_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram3_run0.bind (run row13172Orientation.signs 5 0x429792b692a642a69785))).map Grid.toRows)
private def box13172_2_gram3_run32 : Option (Grid 12) := box13172_2_gram3_run32Rows.map Grid.ofRows
private theorem box13172_2_gram3_run32_eq : (box13172_2_gram3_run0.bind (run row13172Orientation.signs 5 0x429792b692a642a69785)) = box13172_2_gram3_run32 := by decide +kernel

private theorem box13172_2_gram3_run : box13172_2_gram2_left.bind (run row13172Orientation.signs 37 0x429792b692a642a69785b254547395439243a27142712170538742b5938454838753845370435374705454835043b2969286537482545483847387534271213053743274548384734031) = box13172_2_gram3_run32 :=
  run_from_eq row13172Orientation.signs 32 5 0x429792b692a642a69785b254547395439243a27142712170538742b5938454838753845370435374705454835043b2969286537482545483847387534271213053743274548384734031 box13172_2_gram3_run0_eq (box13172_2_gram3_run32_eq)

def box13172_2_gram3 : Tree 12 := .close 37 0x429792b692a642a69785b254547395439243a27142712170538742b5938454838753845370435374705454835043b2969286537482545483847387534271213053743274548384734031
private theorem box13172_2_gram3_checked : box13172_2_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box13172_2_gram3_run (by decide +kernel)

private def box13172_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram2_right.bind (run row13172Orientation.signs 26 0x312032a62174a273a3723240a29642b592433240b296429692434270324093b863b84271b34164808470b340b140421070434031))).map Grid.toRows)
private def box13172_2_gram4_run0 : Option (Grid 12) := box13172_2_gram4_run0Rows.map Grid.ofRows
private theorem box13172_2_gram4_run0_eq : (box13172_2_gram2_right.bind (run row13172Orientation.signs 26 0x312032a62174a273a3723240a29642b592433240b296429692434270324093b863b84271b34164808470b340b140421070434031)) = box13172_2_gram4_run0 := by decide +kernel

private theorem box13172_2_gram4_run : box13172_2_gram2_right.bind (run row13172Orientation.signs 26 0x312032a62174a273a3723240a29642b592433240b296429692434270324093b863b84271b34164808470b340b140421070434031) = box13172_2_gram4_run0 :=
  box13172_2_gram4_run0_eq

def box13172_2_gram4 : Tree 12 := .close 26 0x312032a62174a273a3723240a29642b592433240b296429692434270324093b863b84271b34164808470b340b140421070434031
private theorem box13172_2_gram4_checked : box13172_2_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box13172_2_gram4_run (by decide +kernel)

def box13172_2_gram2 : Tree 12 := .split 3 0x875363a753a7 3 4 (63039195157742) box13172_2_gram3 box13172_2_gram4
private theorem box13172_2_gram2_checked : box13172_2_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_2_gram2_run box13172_2_gram2_left_eq box13172_2_gram2_right_eq box13172_2_gram3_checked box13172_2_gram4_checked

private theorem box13172_2_gram5_run : box13172_2_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_2_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_2_gram1_right

private def box13172_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_2_gram1_right 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box13172_2_gram5_left : Option (Grid 12) := box13172_2_gram5_leftRows.map Grid.ofRows
private theorem box13172_2_gram5_left_eq : splitChild? row13172Orientation.signs box13172_2_gram1_right 0 0 3 4 (63039195157742) false = box13172_2_gram5_left := by decide +kernel

private def box13172_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_2_gram1_right 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box13172_2_gram5_right : Option (Grid 12) := box13172_2_gram5_rightRows.map Grid.ofRows
private theorem box13172_2_gram5_right_eq : splitChild? row13172Orientation.signs box13172_2_gram1_right 0 0 3 4 (63039195157742) true = box13172_2_gram5_right := by decide +kernel

private def box13172_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram5_left.bind (run row13172Orientation.signs 32 0xa310a086a873a073704360a2a862a0624071a231a32182703270217087303274a07370437032a2712130321042a63274a271213042a63274a2712130321042a6a271213032744031))).map Grid.toRows)
private def box13172_2_gram6_run0 : Option (Grid 12) := box13172_2_gram6_run0Rows.map Grid.ofRows
private theorem box13172_2_gram6_run0_eq : (box13172_2_gram5_left.bind (run row13172Orientation.signs 32 0xa310a086a873a073704360a2a862a0624071a231a32182703270217087303274a07370437032a2712130321042a63274a271213042a63274a2712130321042a6a271213032744031)) = box13172_2_gram6_run0 := by decide +kernel

private def box13172_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram6_run0.bind (run row13172Orientation.signs 4 0xa310a086a873a073))).map Grid.toRows)
private def box13172_2_gram6_run32 : Option (Grid 12) := box13172_2_gram6_run32Rows.map Grid.ofRows
private theorem box13172_2_gram6_run32_eq : (box13172_2_gram6_run0.bind (run row13172Orientation.signs 4 0xa310a086a873a073)) = box13172_2_gram6_run32 := by decide +kernel

private theorem box13172_2_gram6_run : box13172_2_gram5_left.bind (run row13172Orientation.signs 36 0xa310a086a873a073704360a2a862a0624071a231a32182703270217087303274a07370437032a2712130321042a63274a271213042a63274a2712130321042a6a271213032744031) = box13172_2_gram6_run32 :=
  run_from_eq row13172Orientation.signs 32 4 0xa310a086a873a073704360a2a862a0624071a231a32182703270217087303274a07370437032a2712130321042a63274a271213042a63274a2712130321042a6a271213032744031 box13172_2_gram6_run0_eq (box13172_2_gram6_run32_eq)

def box13172_2_gram6 : Tree 12 := .close 36 0xa310a086a873a073704360a2a862a0624071a231a32182703270217087303274a07370437032a2712130321042a63274a271213042a63274a2712130321042a6a271213032744031
private theorem box13172_2_gram6_checked : box13172_2_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box13172_2_gram6_run (by decide +kernel)

private def box13172_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram5_right.bind (run row13172Orientation.signs 32 0xa36232a1a23163a032402130a320321060b832a6a29642b521a39243a271a031a32132402130b296a2964296a9b3924364804270324093b863b8b0434271b34184702170b340b1406320a0b47043a0414031))).map Grid.toRows)
private def box13172_2_gram7_run0 : Option (Grid 12) := box13172_2_gram7_run0Rows.map Grid.ofRows
private theorem box13172_2_gram7_run0_eq : (box13172_2_gram5_right.bind (run row13172Orientation.signs 32 0xa36232a1a23163a032402130a320321060b832a6a29642b521a39243a271a031a32132402130b296a2964296a9b3924364804270324093b863b8b0434271b34184702170b340b1406320a0b47043a0414031)) = box13172_2_gram7_run0 := by decide +kernel

private def box13172_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram7_run0.bind (run row13172Orientation.signs 9 0xa36232a1a23163a032402130a320321060b8))).map Grid.toRows)
private def box13172_2_gram7_run32 : Option (Grid 12) := box13172_2_gram7_run32Rows.map Grid.ofRows
private theorem box13172_2_gram7_run32_eq : (box13172_2_gram7_run0.bind (run row13172Orientation.signs 9 0xa36232a1a23163a032402130a320321060b8)) = box13172_2_gram7_run32 := by decide +kernel

private theorem box13172_2_gram7_run : box13172_2_gram5_right.bind (run row13172Orientation.signs 41 0xa36232a1a23163a032402130a320321060b832a6a29642b521a39243a271a031a32132402130b296a2964296a9b3924364804270324093b863b8b0434271b34184702170b340b1406320a0b47043a0414031) = box13172_2_gram7_run32 :=
  run_from_eq row13172Orientation.signs 32 9 0xa36232a1a23163a032402130a320321060b832a6a29642b521a39243a271a031a32132402130b296a2964296a9b3924364804270324093b863b8b0434271b34184702170b340b1406320a0b47043a0414031 box13172_2_gram7_run0_eq (box13172_2_gram7_run32_eq)

def box13172_2_gram7 : Tree 12 := .close 41 0xa36232a1a23163a032402130a320321060b832a6a29642b521a39243a271a031a32132402130b296a2964296a9b3924364804270324093b863b8b0434271b34184702170b340b1406320a0b47043a0414031
private theorem box13172_2_gram7_checked : box13172_2_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box13172_2_gram7_run (by decide +kernel)

def box13172_2_gram5 : Tree 12 := .split 0 0x0 3 4 (63039195157742) box13172_2_gram6 box13172_2_gram7
private theorem box13172_2_gram5_checked : box13172_2_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_2_gram5_run box13172_2_gram5_left_eq box13172_2_gram5_right_eq box13172_2_gram6_checked box13172_2_gram7_checked

def box13172_2_gram1 : Tree 12 := .split 1 0xa574 3 10 (-112961644290728) box13172_2_gram2 box13172_2_gram5
private theorem box13172_2_gram1_checked : box13172_2_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_2_gram1_run box13172_2_gram1_left_eq box13172_2_gram1_right_eq box13172_2_gram2_checked box13172_2_gram5_checked

private def box13172_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_2_gram0_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_2_gram8_run0 : Option (Grid 12) := box13172_2_gram8_run0Rows.map Grid.ofRows
private theorem box13172_2_gram8_run0_eq : (box13172_2_gram0_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_2_gram8_run0 := by decide +kernel

private theorem box13172_2_gram8_run : box13172_2_gram0_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_2_gram8_run0 :=
  box13172_2_gram8_run0_eq

def box13172_2_gram8 : Tree 12 := .close 1 0x3041
private theorem box13172_2_gram8_checked : box13172_2_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box13172_2_gram8_run (by decide +kernel)

def box13172_2_gram0 : Tree 12 := .split 13 0x42b560b8b2969286b086213086b964b942a7a9b6a276b0853270 3 4 (110324860391599) box13172_2_gram1 box13172_2_gram8
private theorem box13172_2_gram0_checked : box13172_2_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_2_start = true :=
  Tree.checkToFrom_split_eq box13172_2_gram0_run box13172_2_gram0_left_eq box13172_2_gram0_right_eq box13172_2_gram1_checked box13172_2_gram8_checked

def box13172_2 : CoherenceTree 12 := .box box13172_2_gram0

theorem box13172_2_checked : box13172_2.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box13172_2_gram0)
    box13172_2_start_eq box13172_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
