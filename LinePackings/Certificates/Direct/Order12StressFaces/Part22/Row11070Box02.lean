module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11070_2_start : Option (Grid 12) := box11070_2_startRows.map Grid.ofRows
private theorem box11070_2_start_eq : (some (angleStart row11070Pattern row11070Cuts (204526754952379, 204896190859312))) = box11070_2_start := by decide +kernel

private def box11070_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_start.bind (run row11070Orientation.signs 3 0x21404021a6b9))).map Grid.toRows)
private def box11070_2_gram0_run0 : Option (Grid 12) := box11070_2_gram0_run0Rows.map Grid.ofRows
private theorem box11070_2_gram0_run0_eq : (box11070_2_start.bind (run row11070Orientation.signs 3 0x21404021a6b9)) = box11070_2_gram0_run0 := by decide +kernel

private theorem box11070_2_gram0_run : box11070_2_start.bind (run row11070Orientation.signs 3 0x21404021a6b9) = box11070_2_gram0_run0 :=
  box11070_2_gram0_run0_eq

private def box11070_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram0_run0 0 0 4 5 (110324860391599) false).map Grid.toRows)
private def box11070_2_gram0_left : Option (Grid 12) := box11070_2_gram0_leftRows.map Grid.ofRows
private theorem box11070_2_gram0_left_eq : splitChild? row11070Orientation.signs box11070_2_gram0_run0 0 0 4 5 (110324860391599) false = box11070_2_gram0_left := by decide +kernel

private def box11070_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram0_run0 0 0 4 5 (110324860391599) true).map Grid.toRows)
private def box11070_2_gram0_right : Option (Grid 12) := box11070_2_gram0_rightRows.map Grid.ofRows
private theorem box11070_2_gram0_right_eq : splitChild? row11070Orientation.signs box11070_2_gram0_run0 0 0 4 5 (110324860391599) true = box11070_2_gram0_right := by decide +kernel

private theorem box11070_2_gram1_run : box11070_2_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_2_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_2_gram0_left

private def box11070_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram0_left 0 0 6 10 (-123574500143394) false).map Grid.toRows)
private def box11070_2_gram1_left : Option (Grid 12) := box11070_2_gram1_leftRows.map Grid.ofRows
private theorem box11070_2_gram1_left_eq : splitChild? row11070Orientation.signs box11070_2_gram0_left 0 0 6 10 (-123574500143394) false = box11070_2_gram1_left := by decide +kernel

private def box11070_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram0_left 0 0 6 10 (-123574500143394) true).map Grid.toRows)
private def box11070_2_gram1_right : Option (Grid 12) := box11070_2_gram1_rightRows.map Grid.ofRows
private theorem box11070_2_gram1_right_eq : splitChild? row11070Orientation.signs box11070_2_gram0_left 0 0 6 10 (-123574500143394) true = box11070_2_gram1_right := by decide +kernel

private theorem box11070_2_gram2_run : box11070_2_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_2_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_2_gram1_left

private def box11070_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram1_left 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box11070_2_gram2_left : Option (Grid 12) := box11070_2_gram2_leftRows.map Grid.ofRows
private theorem box11070_2_gram2_left_eq : splitChild? row11070Orientation.signs box11070_2_gram1_left 0 0 4 5 (63039195157742) false = box11070_2_gram2_left := by decide +kernel

private def box11070_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram1_left 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box11070_2_gram2_right : Option (Grid 12) := box11070_2_gram2_rightRows.map Grid.ofRows
private theorem box11070_2_gram2_right_eq : splitChild? row11070Orientation.signs box11070_2_gram1_left 0 0 4 5 (63039195157742) true = box11070_2_gram2_right := by decide +kernel

private def box11070_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram2_left.bind (run row11070Orientation.signs 3 0xa765746565a4))).map Grid.toRows)
private def box11070_2_gram3_run0 : Option (Grid 12) := box11070_2_gram3_run0Rows.map Grid.ofRows
private theorem box11070_2_gram3_run0_eq : (box11070_2_gram2_left.bind (run row11070Orientation.signs 3 0xa765746565a4)) = box11070_2_gram3_run0 := by decide +kernel

private theorem box11070_2_gram3_run : box11070_2_gram2_left.bind (run row11070Orientation.signs 3 0xa765746565a4) = box11070_2_gram3_run0 :=
  box11070_2_gram3_run0_eq

private def box11070_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram3_run0 0 0 6 10 (-164235345501353) false).map Grid.toRows)
private def box11070_2_gram3_left : Option (Grid 12) := box11070_2_gram3_leftRows.map Grid.ofRows
private theorem box11070_2_gram3_left_eq : splitChild? row11070Orientation.signs box11070_2_gram3_run0 0 0 6 10 (-164235345501353) false = box11070_2_gram3_left := by decide +kernel

private def box11070_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram3_run0 0 0 6 10 (-164235345501353) true).map Grid.toRows)
private def box11070_2_gram3_right : Option (Grid 12) := box11070_2_gram3_rightRows.map Grid.ofRows
private theorem box11070_2_gram3_right_eq : splitChild? row11070Orientation.signs box11070_2_gram3_run0 0 0 6 10 (-164235345501353) true = box11070_2_gram3_right := by decide +kernel

private def box11070_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram3_left.bind (run row11070Orientation.signs 7 0x9486869484a2849686a582a5a264))).map Grid.toRows)
private def box11070_2_gram4_run0 : Option (Grid 12) := box11070_2_gram4_run0Rows.map Grid.ofRows
private theorem box11070_2_gram4_run0_eq : (box11070_2_gram3_left.bind (run row11070Orientation.signs 7 0x9486869484a2849686a582a5a264)) = box11070_2_gram4_run0 := by decide +kernel

private theorem box11070_2_gram4_run : box11070_2_gram3_left.bind (run row11070Orientation.signs 7 0x9486869484a2849686a582a5a264) = box11070_2_gram4_run0 :=
  box11070_2_gram4_run0_eq

def box11070_2_gram4 : Tree 12 := .close 7 0x9486869484a2849686a582a5a264
private theorem box11070_2_gram4_checked : box11070_2_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_2_gram4_run (by decide +kernel)

private def box11070_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram3_right.bind (run row11070Orientation.signs 32 0x817687a576a57685a76561a4819491749754a1727462876176ba95ba74baa7b9b5a8a7b697857685a765a86495648742b8a965a8b8968496826586a982a5869474bab4a984a9b4a6a296a964))).map Grid.toRows)
private def box11070_2_gram5_run0 : Option (Grid 12) := box11070_2_gram5_run0Rows.map Grid.ofRows
private theorem box11070_2_gram5_run0_eq : (box11070_2_gram3_right.bind (run row11070Orientation.signs 32 0x817687a576a57685a76561a4819491749754a1727462876176ba95ba74baa7b9b5a8a7b697857685a765a86495648742b8a965a8b8968496826586a982a5869474bab4a984a9b4a6a296a964)) = box11070_2_gram5_run0 := by decide +kernel

private def box11070_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram5_run0.bind (run row11070Orientation.signs 6 0x817687a576a57685a76561a4))).map Grid.toRows)
private def box11070_2_gram5_run32 : Option (Grid 12) := box11070_2_gram5_run32Rows.map Grid.ofRows
private theorem box11070_2_gram5_run32_eq : (box11070_2_gram5_run0.bind (run row11070Orientation.signs 6 0x817687a576a57685a76561a4)) = box11070_2_gram5_run32 := by decide +kernel

private theorem box11070_2_gram5_run : box11070_2_gram3_right.bind (run row11070Orientation.signs 38 0x817687a576a57685a76561a4819491749754a1727462876176ba95ba74baa7b9b5a8a7b697857685a765a86495648742b8a965a8b8968496826586a982a5869474bab4a984a9b4a6a296a964) = box11070_2_gram5_run32 :=
  run_from_eq row11070Orientation.signs 32 6 0x817687a576a57685a76561a4819491749754a1727462876176ba95ba74baa7b9b5a8a7b697857685a765a86495648742b8a965a8b8968496826586a982a5869474bab4a984a9b4a6a296a964 box11070_2_gram5_run0_eq (box11070_2_gram5_run32_eq)

def box11070_2_gram5 : Tree 12 := .close 38 0x817687a576a57685a76561a4819491749754a1727462876176ba95ba74baa7b9b5a8a7b697857685a765a86495648742b8a965a8b8968496826586a982a5869474bab4a984a9b4a6a296a964
private theorem box11070_2_gram5_checked : box11070_2_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11070_2_gram5_run (by decide +kernel)

def box11070_2_gram3 : Tree 12 := .split 3 0xa765746565a4 6 10 (-164235345501353) box11070_2_gram4 box11070_2_gram5
private theorem box11070_2_gram3_checked : box11070_2_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_2_gram3_run box11070_2_gram3_left_eq box11070_2_gram3_right_eq box11070_2_gram4_checked box11070_2_gram5_checked

private def box11070_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram2_right.bind (run row11070Orientation.signs 32 0x312032a993a8a385a27553742174a75472434372a742a34253427432a34143212130321074a521744372a7427432432121304310321074a52174a74274212130321074a52174a75274a5a76565a4a2547452))).map Grid.toRows)
private def box11070_2_gram6_run0 : Option (Grid 12) := box11070_2_gram6_run0Rows.map Grid.ofRows
private theorem box11070_2_gram6_run0_eq : (box11070_2_gram2_right.bind (run row11070Orientation.signs 32 0x312032a993a8a385a27553742174a75472434372a742a34253427432a34143212130321074a521744372a7427432432121304310321074a52174a74274212130321074a52174a75274a5a76565a4a2547452)) = box11070_2_gram6_run0 := by decide +kernel

private def box11070_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram6_run0.bind (run row11070Orientation.signs 9 0x312032a993a8a385a27553742174a7547243))).map Grid.toRows)
private def box11070_2_gram6_run32 : Option (Grid 12) := box11070_2_gram6_run32Rows.map Grid.ofRows
private theorem box11070_2_gram6_run32_eq : (box11070_2_gram6_run0.bind (run row11070Orientation.signs 9 0x312032a993a8a385a27553742174a7547243)) = box11070_2_gram6_run32 := by decide +kernel

private theorem box11070_2_gram6_run : box11070_2_gram2_right.bind (run row11070Orientation.signs 41 0x312032a993a8a385a27553742174a75472434372a742a34253427432a34143212130321074a521744372a7427432432121304310321074a52174a74274212130321074a52174a75274a5a76565a4a2547452) = box11070_2_gram6_run32 :=
  run_from_eq row11070Orientation.signs 32 9 0x312032a993a8a385a27553742174a75472434372a742a34253427432a34143212130321074a521744372a7427432432121304310321074a52174a74274212130321074a52174a75274a5a76565a4a2547452 box11070_2_gram6_run0_eq (box11070_2_gram6_run32_eq)

def box11070_2_gram6 : Tree 12 := .close 41 0x312032a993a8a385a27553742174a75472434372a742a34253427432a34143212130321074a521744372a7427432432121304310321074a52174a74274212130321074a52174a75274a5a76565a4a2547452
private theorem box11070_2_gram6_checked : box11070_2_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box11070_2_gram6_run (by decide +kernel)

def box11070_2_gram2 : Tree 12 := .split 0 0x0 4 5 (63039195157742) box11070_2_gram3 box11070_2_gram6
private theorem box11070_2_gram2_checked : box11070_2_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_2_gram2_run box11070_2_gram2_left_eq box11070_2_gram2_right_eq box11070_2_gram3_checked box11070_2_gram6_checked

private def box11070_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6))).map Grid.toRows)
private def box11070_2_gram7_run0 : Option (Grid 12) := box11070_2_gram7_run0Rows.map Grid.ofRows
private theorem box11070_2_gram7_run0_eq : (box11070_2_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6)) = box11070_2_gram7_run0 := by decide +kernel

private theorem box11070_2_gram7_run : box11070_2_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6) = box11070_2_gram7_run0 :=
  box11070_2_gram7_run0_eq

private def box11070_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram7_run0 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box11070_2_gram7_left : Option (Grid 12) := box11070_2_gram7_leftRows.map Grid.ofRows
private theorem box11070_2_gram7_left_eq : splitChild? row11070Orientation.signs box11070_2_gram7_run0 0 0 4 5 (63039195157742) false = box11070_2_gram7_left := by decide +kernel

private def box11070_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram7_run0 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box11070_2_gram7_right : Option (Grid 12) := box11070_2_gram7_rightRows.map Grid.ofRows
private theorem box11070_2_gram7_right_eq : splitChild? row11070Orientation.signs box11070_2_gram7_run0 0 0 4 5 (63039195157742) true = box11070_2_gram7_right := by decide +kernel

private def box11070_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram7_left.bind (run row11070Orientation.signs 3 0x74a582a5a254))).map Grid.toRows)
private def box11070_2_gram8_run0 : Option (Grid 12) := box11070_2_gram8_run0Rows.map Grid.ofRows
private theorem box11070_2_gram8_run0_eq : (box11070_2_gram7_left.bind (run row11070Orientation.signs 3 0x74a582a5a254)) = box11070_2_gram8_run0 := by decide +kernel

private theorem box11070_2_gram8_run : box11070_2_gram7_left.bind (run row11070Orientation.signs 3 0x74a582a5a254) = box11070_2_gram8_run0 :=
  box11070_2_gram8_run0_eq

private def box11070_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram8_run0 0 0 6 10 (-82913654785435) false).map Grid.toRows)
private def box11070_2_gram8_left : Option (Grid 12) := box11070_2_gram8_leftRows.map Grid.ofRows
private theorem box11070_2_gram8_left_eq : splitChild? row11070Orientation.signs box11070_2_gram8_run0 0 0 6 10 (-82913654785435) false = box11070_2_gram8_left := by decide +kernel

private def box11070_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_2_gram8_run0 0 0 6 10 (-82913654785435) true).map Grid.toRows)
private def box11070_2_gram8_right : Option (Grid 12) := box11070_2_gram8_rightRows.map Grid.ofRows
private theorem box11070_2_gram8_right_eq : splitChild? row11070Orientation.signs box11070_2_gram8_run0 0 0 6 10 (-82913654785435) true = box11070_2_gram8_right := by decide +kernel

private def box11070_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram8_left.bind (run row11070Orientation.signs 32 0xa671a76176baa7b9a9b8a6b8b9a8a8b6a7b6a18697857685b8758742a76195ba86a9b5a865a8a186b875a86482547483b8a9b5a8b8a684a6b89684968265876186a965a4a964))).map Grid.toRows)
private def box11070_2_gram9_run0 : Option (Grid 12) := box11070_2_gram9_run0Rows.map Grid.ofRows
private theorem box11070_2_gram9_run0_eq : (box11070_2_gram8_left.bind (run row11070Orientation.signs 32 0xa671a76176baa7b9a9b8a6b8b9a8a8b6a7b6a18697857685b8758742a76195ba86a9b5a865a8a186b875a86482547483b8a9b5a8b8a684a6b89684968265876186a965a4a964)) = box11070_2_gram9_run0 := by decide +kernel

private def box11070_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram9_run0.bind (run row11070Orientation.signs 3 0xa671a76176ba))).map Grid.toRows)
private def box11070_2_gram9_run32 : Option (Grid 12) := box11070_2_gram9_run32Rows.map Grid.ofRows
private theorem box11070_2_gram9_run32_eq : (box11070_2_gram9_run0.bind (run row11070Orientation.signs 3 0xa671a76176ba)) = box11070_2_gram9_run32 := by decide +kernel

private theorem box11070_2_gram9_run : box11070_2_gram8_left.bind (run row11070Orientation.signs 35 0xa671a76176baa7b9a9b8a6b8b9a8a8b6a7b6a18697857685b8758742a76195ba86a9b5a865a8a186b875a86482547483b8a9b5a8b8a684a6b89684968265876186a965a4a964) = box11070_2_gram9_run32 :=
  run_from_eq row11070Orientation.signs 32 3 0xa671a76176baa7b9a9b8a6b8b9a8a8b6a7b6a18697857685b8758742a76195ba86a9b5a865a8a186b875a86482547483b8a9b5a8b8a684a6b89684968265876186a965a4a964 box11070_2_gram9_run0_eq (box11070_2_gram9_run32_eq)

def box11070_2_gram9 : Tree 12 := .close 35 0xa671a76176baa7b9a9b8a6b8b9a8a8b6a7b6a18697857685b8758742a76195ba86a9b5a865a8a186b875a86482547483b8a9b5a8b8a684a6b89684968265876186a965a4a964
private theorem box11070_2_gram9_checked : box11070_2_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box11070_2_gram9_run (by decide +kernel)

private def box11070_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram8_right.bind (run row11070Orientation.signs 30 0xb875b5a487ba54bab8a9b5a8b875b5a4a9648742a761a6b9b8a9b5a8b8a6b4a6b8968496a1868265a9647654658274baa6b986a9b9a6b4a665a4a964))).map Grid.toRows)
private def box11070_2_gram10_run0 : Option (Grid 12) := box11070_2_gram10_run0Rows.map Grid.ofRows
private theorem box11070_2_gram10_run0_eq : (box11070_2_gram8_right.bind (run row11070Orientation.signs 30 0xb875b5a487ba54bab8a9b5a8b875b5a4a9648742a761a6b9b8a9b5a8b8a6b4a6b8968496a1868265a9647654658274baa6b986a9b9a6b4a665a4a964)) = box11070_2_gram10_run0 := by decide +kernel

private theorem box11070_2_gram10_run : box11070_2_gram8_right.bind (run row11070Orientation.signs 30 0xb875b5a487ba54bab8a9b5a8b875b5a4a9648742a761a6b9b8a9b5a8b8a6b4a6b8968496a1868265a9647654658274baa6b986a9b9a6b4a665a4a964) = box11070_2_gram10_run0 :=
  box11070_2_gram10_run0_eq

def box11070_2_gram10 : Tree 12 := .close 30 0xb875b5a487ba54bab8a9b5a8b875b5a4a9648742a761a6b9b8a9b5a8b8a6b4a6b8968496a1868265a9647654658274baa6b986a9b9a6b4a665a4a964
private theorem box11070_2_gram10_checked : box11070_2_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box11070_2_gram10_run (by decide +kernel)

def box11070_2_gram8 : Tree 12 := .split 3 0x74a582a5a254 6 10 (-82913654785435) box11070_2_gram9 box11070_2_gram10
private theorem box11070_2_gram8_checked : box11070_2_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box11070_2_gram8_run box11070_2_gram8_left_eq box11070_2_gram8_right_eq box11070_2_gram9_checked box11070_2_gram10_checked

private def box11070_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram7_right.bind (run row11070Orientation.signs 26 0x10737143704343727142704274324031432121303210217443722130321074a5a742742121303210217474a5a7b5b5a4a2547452))).map Grid.toRows)
private def box11070_2_gram11_run0 : Option (Grid 12) := box11070_2_gram11_run0Rows.map Grid.ofRows
private theorem box11070_2_gram11_run0_eq : (box11070_2_gram7_right.bind (run row11070Orientation.signs 26 0x10737143704343727142704274324031432121303210217443722130321074a5a742742121303210217474a5a7b5b5a4a2547452)) = box11070_2_gram11_run0 := by decide +kernel

private theorem box11070_2_gram11_run : box11070_2_gram7_right.bind (run row11070Orientation.signs 26 0x10737143704343727142704274324031432121303210217443722130321074a5a742742121303210217474a5a7b5b5a4a2547452) = box11070_2_gram11_run0 :=
  box11070_2_gram11_run0_eq

def box11070_2_gram11 : Tree 12 := .close 26 0x10737143704343727142704274324031432121303210217443722130321074a5a742742121303210217474a5a7b5b5a4a2547452
private theorem box11070_2_gram11_checked : box11070_2_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box11070_2_gram11_run (by decide +kernel)

def box11070_2_gram7 : Tree 12 := .split 1 0xb4a6 4 5 (63039195157742) box11070_2_gram8 box11070_2_gram11
private theorem box11070_2_gram7_checked : box11070_2_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_2_gram7_run box11070_2_gram7_left_eq box11070_2_gram7_right_eq box11070_2_gram8_checked box11070_2_gram11_checked

def box11070_2_gram1 : Tree 12 := .split 0 0x0 6 10 (-123574500143394) box11070_2_gram2 box11070_2_gram7
private theorem box11070_2_gram1_checked : box11070_2_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_2_gram1_run box11070_2_gram1_left_eq box11070_2_gram1_right_eq box11070_2_gram2_checked box11070_2_gram7_checked

private def box11070_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_2_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_2_gram12_run0 : Option (Grid 12) := box11070_2_gram12_run0Rows.map Grid.ofRows
private theorem box11070_2_gram12_run0_eq : (box11070_2_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_2_gram12_run0 := by decide +kernel

private theorem box11070_2_gram12_run : box11070_2_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_2_gram12_run0 :=
  box11070_2_gram12_run0_eq

def box11070_2_gram12 : Tree 12 := .close 1 0x42a5
private theorem box11070_2_gram12_checked : box11070_2_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_2_gram12_run (by decide +kernel)

def box11070_2_gram0 : Tree 12 := .split 3 0x21404021a6b9 4 5 (110324860391599) box11070_2_gram1 box11070_2_gram12
private theorem box11070_2_gram0_checked : box11070_2_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_2_start = true :=
  Tree.checkToFrom_split_eq box11070_2_gram0_run box11070_2_gram0_left_eq box11070_2_gram0_right_eq box11070_2_gram1_checked box11070_2_gram12_checked

def box11070_2 : CoherenceTree 12 := .box box11070_2_gram0

theorem box11070_2_checked : box11070_2.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11070_2_gram0)
    box11070_2_start_eq box11070_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
