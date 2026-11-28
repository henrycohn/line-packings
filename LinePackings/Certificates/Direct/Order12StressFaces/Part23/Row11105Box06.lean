module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11105_6_start : Option (Grid 12) := box11105_6_startRows.map Grid.ofRows
private theorem box11105_6_start_eq : (some (angleStart row11105Pattern row11105Cuts (206004498580110, 206373934487043))) = box11105_6_start := by decide +kernel

private def box11105_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_start.bind (run row11105Orientation.signs 12 0xb3a72140a3b7b3a740212140a3b797bab3a797a472a4a674))).map Grid.toRows)
private def box11105_6_gram0_run0 : Option (Grid 12) := box11105_6_gram0_run0Rows.map Grid.ofRows
private theorem box11105_6_gram0_run0_eq : (box11105_6_start.bind (run row11105Orientation.signs 12 0xb3a72140a3b7b3a740212140a3b797bab3a797a472a4a674)) = box11105_6_gram0_run0 := by decide +kernel

private theorem box11105_6_gram0_run : box11105_6_start.bind (run row11105Orientation.signs 12 0xb3a72140a3b7b3a740212140a3b797bab3a797a472a4a674) = box11105_6_gram0_run0 :=
  box11105_6_gram0_run0_eq

private def box11105_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram0_run0 0 0 4 5 (115447380884958) false).map Grid.toRows)
private def box11105_6_gram0_left : Option (Grid 12) := box11105_6_gram0_leftRows.map Grid.ofRows
private theorem box11105_6_gram0_left_eq : splitChild? row11105Orientation.signs box11105_6_gram0_run0 0 0 4 5 (115447380884958) false = box11105_6_gram0_left := by decide +kernel

private def box11105_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram0_run0 0 0 4 5 (115447380884958) true).map Grid.toRows)
private def box11105_6_gram0_right : Option (Grid 12) := box11105_6_gram0_rightRows.map Grid.ofRows
private theorem box11105_6_gram0_right_eq : splitChild? row11105Orientation.signs box11105_6_gram0_run0 0 0 4 5 (115447380884958) true = box11105_6_gram0_right := by decide +kernel

private def box11105_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_6_gram1_run0 : Option (Grid 12) := box11105_6_gram1_run0Rows.map Grid.ofRows
private theorem box11105_6_gram1_run0_eq : (box11105_6_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_6_gram1_run0 := by decide +kernel

private theorem box11105_6_gram1_run : box11105_6_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_6_gram1_run0 :=
  box11105_6_gram1_run0_eq

private def box11105_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram1_run0 0 0 6 10 (-112579532586387) false).map Grid.toRows)
private def box11105_6_gram1_left : Option (Grid 12) := box11105_6_gram1_leftRows.map Grid.ofRows
private theorem box11105_6_gram1_left_eq : splitChild? row11105Orientation.signs box11105_6_gram1_run0 0 0 6 10 (-112579532586387) false = box11105_6_gram1_left := by decide +kernel

private def box11105_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram1_run0 0 0 6 10 (-112579532586387) true).map Grid.toRows)
private def box11105_6_gram1_right : Option (Grid 12) := box11105_6_gram1_rightRows.map Grid.ofRows
private theorem box11105_6_gram1_right_eq : splitChild? row11105Orientation.signs box11105_6_gram1_run0 0 0 6 10 (-112579532586387) true = box11105_6_gram1_right := by decide +kernel

private def box11105_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_6_gram2_run0 : Option (Grid 12) := box11105_6_gram2_run0Rows.map Grid.ofRows
private theorem box11105_6_gram2_run0_eq : (box11105_6_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_6_gram2_run0 := by decide +kernel

private theorem box11105_6_gram2_run : box11105_6_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_6_gram2_run0 :=
  box11105_6_gram2_run0_eq

def box11105_6_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_6_gram2_checked : box11105_6_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_6_gram2_run (by decide +kernel)

private def box11105_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6))).map Grid.toRows)
private def box11105_6_gram3_run0 : Option (Grid 12) := box11105_6_gram3_run0Rows.map Grid.ofRows
private theorem box11105_6_gram3_run0_eq : (box11105_6_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6)) = box11105_6_gram3_run0 := by decide +kernel

private theorem box11105_6_gram3_run : box11105_6_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6) = box11105_6_gram3_run0 :=
  box11105_6_gram3_run0_eq

private def box11105_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram3_run0 0 0 4 5 (69984104083915) false).map Grid.toRows)
private def box11105_6_gram3_left : Option (Grid 12) := box11105_6_gram3_leftRows.map Grid.ofRows
private theorem box11105_6_gram3_left_eq : splitChild? row11105Orientation.signs box11105_6_gram3_run0 0 0 4 5 (69984104083915) false = box11105_6_gram3_left := by decide +kernel

private def box11105_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram3_run0 0 0 4 5 (69984104083915) true).map Grid.toRows)
private def box11105_6_gram3_right : Option (Grid 12) := box11105_6_gram3_rightRows.map Grid.ofRows
private theorem box11105_6_gram3_right_eq : splitChild? row11105Orientation.signs box11105_6_gram3_run0 0 0 4 5 (69984104083915) true = box11105_6_gram3_right := by decide +kernel

private def box11105_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram3_left.bind (run row11105Orientation.signs 7 0x213032102174725472b675a4b254))).map Grid.toRows)
private def box11105_6_gram4_run0 : Option (Grid 12) := box11105_6_gram4_run0Rows.map Grid.ofRows
private theorem box11105_6_gram4_run0_eq : (box11105_6_gram3_left.bind (run row11105Orientation.signs 7 0x213032102174725472b675a4b254)) = box11105_6_gram4_run0 := by decide +kernel

private theorem box11105_6_gram4_run : box11105_6_gram3_left.bind (run row11105Orientation.signs 7 0x213032102174725472b675a4b254) = box11105_6_gram4_run0 :=
  box11105_6_gram4_run0_eq

private def box11105_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram4_run0 0 0 6 10 (-81362985447602) false).map Grid.toRows)
private def box11105_6_gram4_left : Option (Grid 12) := box11105_6_gram4_leftRows.map Grid.ofRows
private theorem box11105_6_gram4_left_eq : splitChild? row11105Orientation.signs box11105_6_gram4_run0 0 0 6 10 (-81362985447602) false = box11105_6_gram4_left := by decide +kernel

private def box11105_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram4_run0 0 0 6 10 (-81362985447602) true).map Grid.toRows)
private def box11105_6_gram4_right : Option (Grid 12) := box11105_6_gram4_rightRows.map Grid.ofRows
private theorem box11105_6_gram4_right_eq : splitChild? row11105Orientation.signs box11105_6_gram4_run0 0 0 6 10 (-81362985447602) true = box11105_6_gram4_right := by decide +kernel

private def box11105_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram4_left.bind (run row11105Orientation.signs 20 0x9783874093bab3a9b3a7a37663727032726140212130321072a6217697ba76ba74ba84a9b4a6a964))).map Grid.toRows)
private def box11105_6_gram5_run0 : Option (Grid 12) := box11105_6_gram5_run0Rows.map Grid.ofRows
private theorem box11105_6_gram5_run0_eq : (box11105_6_gram4_left.bind (run row11105Orientation.signs 20 0x9783874093bab3a9b3a7a37663727032726140212130321072a6217697ba76ba74ba84a9b4a6a964)) = box11105_6_gram5_run0 := by decide +kernel

private theorem box11105_6_gram5_run : box11105_6_gram4_left.bind (run row11105Orientation.signs 20 0x9783874093bab3a9b3a7a37663727032726140212130321072a6217697ba76ba74ba84a9b4a6a964) = box11105_6_gram5_run0 :=
  box11105_6_gram5_run0_eq

def box11105_6_gram5 : Tree 12 := .close 20 0x9783874093bab3a9b3a7a37663727032726140212130321072a6217697ba76ba74ba84a9b4a6a964
private theorem box11105_6_gram5_checked : box11105_6_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11105_6_gram5_run (by decide +kernel)

private def box11105_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram4_right.bind (run row11105Orientation.signs 27 0x10737143704343727142704240314321213032104276217672544372754276ba4276a6747254726172412130321074bab4a6217676a4))).map Grid.toRows)
private def box11105_6_gram6_run0 : Option (Grid 12) := box11105_6_gram6_run0Rows.map Grid.ofRows
private theorem box11105_6_gram6_run0_eq : (box11105_6_gram4_right.bind (run row11105Orientation.signs 27 0x10737143704343727142704240314321213032104276217672544372754276ba4276a6747254726172412130321074bab4a6217676a4)) = box11105_6_gram6_run0 := by decide +kernel

private theorem box11105_6_gram6_run : box11105_6_gram4_right.bind (run row11105Orientation.signs 27 0x10737143704343727142704240314321213032104276217672544372754276ba4276a6747254726172412130321074bab4a6217676a4) = box11105_6_gram6_run0 :=
  box11105_6_gram6_run0_eq

def box11105_6_gram6 : Tree 12 := .close 27 0x10737143704343727142704240314321213032104276217672544372754276ba4276a6747254726172412130321074bab4a6217676a4
private theorem box11105_6_gram6_checked : box11105_6_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box11105_6_gram6_run (by decide +kernel)

def box11105_6_gram4 : Tree 12 := .split 7 0x213032102174725472b675a4b254 6 10 (-81362985447602) box11105_6_gram5 box11105_6_gram6
private theorem box11105_6_gram4_checked : box11105_6_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_6_gram4_run box11105_6_gram4_left_eq box11105_6_gram4_right_eq box11105_6_gram5_checked box11105_6_gram6_checked

private def box11105_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram3_right.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_6_gram7_run0 : Option (Grid 12) := box11105_6_gram7_run0Rows.map Grid.ofRows
private theorem box11105_6_gram7_run0_eq : (box11105_6_gram3_right.bind (run row11105Orientation.signs 1 0xa254)) = box11105_6_gram7_run0 := by decide +kernel

private theorem box11105_6_gram7_run : box11105_6_gram3_right.bind (run row11105Orientation.signs 1 0xa254) = box11105_6_gram7_run0 :=
  box11105_6_gram7_run0_eq

private def box11105_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram7_run0 0 0 6 10 (-81362985447602) false).map Grid.toRows)
private def box11105_6_gram7_left : Option (Grid 12) := box11105_6_gram7_leftRows.map Grid.ofRows
private theorem box11105_6_gram7_left_eq : splitChild? row11105Orientation.signs box11105_6_gram7_run0 0 0 6 10 (-81362985447602) false = box11105_6_gram7_left := by decide +kernel

private def box11105_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram7_run0 0 0 6 10 (-81362985447602) true).map Grid.toRows)
private def box11105_6_gram7_right : Option (Grid 12) := box11105_6_gram7_rightRows.map Grid.ofRows
private theorem box11105_6_gram7_right_eq : splitChild? row11105Orientation.signs box11105_6_gram7_run0 0 0 6 10 (-81362985447602) true = box11105_6_gram7_right := by decide +kernel

private def box11105_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram7_left.bind (run row11105Orientation.signs 5 0xa17697ba76bab4a6a964))).map Grid.toRows)
private def box11105_6_gram8_run0 : Option (Grid 12) := box11105_6_gram8_run0Rows.map Grid.ofRows
private theorem box11105_6_gram8_run0_eq : (box11105_6_gram7_left.bind (run row11105Orientation.signs 5 0xa17697ba76bab4a6a964)) = box11105_6_gram8_run0 := by decide +kernel

private theorem box11105_6_gram8_run : box11105_6_gram7_left.bind (run row11105Orientation.signs 5 0xa17697ba76bab4a6a964) = box11105_6_gram8_run0 :=
  box11105_6_gram8_run0_eq

private def box11105_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram8_run0 0 0 4 5 (92715742484436) false).map Grid.toRows)
private def box11105_6_gram8_left : Option (Grid 12) := box11105_6_gram8_leftRows.map Grid.ofRows
private theorem box11105_6_gram8_left_eq : splitChild? row11105Orientation.signs box11105_6_gram8_run0 0 0 4 5 (92715742484436) false = box11105_6_gram8_left := by decide +kernel

private def box11105_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram8_run0 0 0 4 5 (92715742484436) true).map Grid.toRows)
private def box11105_6_gram8_right : Option (Grid 12) := box11105_6_gram8_rightRows.map Grid.ofRows
private theorem box11105_6_gram8_right_eq : splitChild? row11105Orientation.signs box11105_6_gram8_run0 0 0 4 5 (92715742484436) true = box11105_6_gram8_right := by decide +kernel

private def box11105_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram8_left.bind (run row11105Orientation.signs 4 0x72b675a4b254a254))).map Grid.toRows)
private def box11105_6_gram9_run0 : Option (Grid 12) := box11105_6_gram9_run0Rows.map Grid.ofRows
private theorem box11105_6_gram9_run0_eq : (box11105_6_gram8_left.bind (run row11105Orientation.signs 4 0x72b675a4b254a254)) = box11105_6_gram9_run0 := by decide +kernel

private theorem box11105_6_gram9_run : box11105_6_gram8_left.bind (run row11105Orientation.signs 4 0x72b675a4b254a254) = box11105_6_gram9_run0 :=
  box11105_6_gram9_run0_eq

private def box11105_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram9_run0 0 0 6 10 (-96971259016995) false).map Grid.toRows)
private def box11105_6_gram9_left : Option (Grid 12) := box11105_6_gram9_leftRows.map Grid.ofRows
private theorem box11105_6_gram9_left_eq : splitChild? row11105Orientation.signs box11105_6_gram9_run0 0 0 6 10 (-96971259016995) false = box11105_6_gram9_left := by decide +kernel

private def box11105_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram9_run0 0 0 6 10 (-96971259016995) true).map Grid.toRows)
private def box11105_6_gram9_right : Option (Grid 12) := box11105_6_gram9_rightRows.map Grid.ofRows
private theorem box11105_6_gram9_right_eq : splitChild? row11105Orientation.signs box11105_6_gram9_run0 0 0 6 10 (-96971259016995) true = box11105_6_gram9_right := by decide +kernel

private def box11105_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram9_left.bind (run row11105Orientation.signs 15 0x516251422130321042b6217651a46174b254725476ba74bab4a6a17665a4))).map Grid.toRows)
private def box11105_6_gram10_run0 : Option (Grid 12) := box11105_6_gram10_run0Rows.map Grid.ofRows
private theorem box11105_6_gram10_run0_eq : (box11105_6_gram9_left.bind (run row11105Orientation.signs 15 0x516251422130321042b6217651a46174b254725476ba74bab4a6a17665a4)) = box11105_6_gram10_run0 := by decide +kernel

private theorem box11105_6_gram10_run : box11105_6_gram9_left.bind (run row11105Orientation.signs 15 0x516251422130321042b6217651a46174b254725476ba74bab4a6a17665a4) = box11105_6_gram10_run0 :=
  box11105_6_gram10_run0_eq

def box11105_6_gram10 : Tree 12 := .close 15 0x516251422130321042b6217651a46174b254725476ba74bab4a6a17665a4
private theorem box11105_6_gram10_checked : box11105_6_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box11105_6_gram10_run (by decide +kernel)

private def box11105_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram9_right.bind (run row11105Orientation.signs 17 0x765272612130321021b6b2a672a6729675a4b1a4617476ba74bab2a9b4a692a665a4))).map Grid.toRows)
private def box11105_6_gram11_run0 : Option (Grid 12) := box11105_6_gram11_run0Rows.map Grid.ofRows
private theorem box11105_6_gram11_run0_eq : (box11105_6_gram9_right.bind (run row11105Orientation.signs 17 0x765272612130321021b6b2a672a6729675a4b1a4617476ba74bab2a9b4a692a665a4)) = box11105_6_gram11_run0 := by decide +kernel

private theorem box11105_6_gram11_run : box11105_6_gram9_right.bind (run row11105Orientation.signs 17 0x765272612130321021b6b2a672a6729675a4b1a4617476ba74bab2a9b4a692a665a4) = box11105_6_gram11_run0 :=
  box11105_6_gram11_run0_eq

def box11105_6_gram11 : Tree 12 := .close 17 0x765272612130321021b6b2a672a6729675a4b1a4617476ba74bab2a9b4a692a665a4
private theorem box11105_6_gram11_checked : box11105_6_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box11105_6_gram11_run (by decide +kernel)

def box11105_6_gram9 : Tree 12 := .split 4 0x72b675a4b254a254 6 10 (-96971259016995) box11105_6_gram10 box11105_6_gram11
private theorem box11105_6_gram9_checked : box11105_6_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box11105_6_gram9_run box11105_6_gram9_left_eq box11105_6_gram9_right_eq box11105_6_gram10_checked box11105_6_gram11_checked

private def box11105_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram8_right.bind (run row11105Orientation.signs 22 0x9783876193bab3a7a397978386718761a3b793b5b39586548152534193b595a465a451a48694825484525342))).map Grid.toRows)
private def box11105_6_gram12_run0 : Option (Grid 12) := box11105_6_gram12_run0Rows.map Grid.ofRows
private theorem box11105_6_gram12_run0_eq : (box11105_6_gram8_right.bind (run row11105Orientation.signs 22 0x9783876193bab3a7a397978386718761a3b793b5b39586548152534193b595a465a451a48694825484525342)) = box11105_6_gram12_run0 := by decide +kernel

private theorem box11105_6_gram12_run : box11105_6_gram8_right.bind (run row11105Orientation.signs 22 0x9783876193bab3a7a397978386718761a3b793b5b39586548152534193b595a465a451a48694825484525342) = box11105_6_gram12_run0 :=
  box11105_6_gram12_run0_eq

def box11105_6_gram12 : Tree 12 := .close 22 0x9783876193bab3a7a397978386718761a3b793b5b39586548152534193b595a465a451a48694825484525342
private theorem box11105_6_gram12_checked : box11105_6_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box11105_6_gram12_run (by decide +kernel)

def box11105_6_gram8 : Tree 12 := .split 5 0xa17697ba76bab4a6a964 4 5 (92715742484436) box11105_6_gram9 box11105_6_gram12
private theorem box11105_6_gram8_checked : box11105_6_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box11105_6_gram8_run box11105_6_gram8_left_eq box11105_6_gram8_right_eq box11105_6_gram9_checked box11105_6_gram12_checked

private def box11105_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram7_right.bind (run row11105Orientation.signs 12 0xa96476ba74ba75a9b4a672a575a4a674976476ba74bab4a6))).map Grid.toRows)
private def box11105_6_gram13_run0 : Option (Grid 12) := box11105_6_gram13_run0Rows.map Grid.ofRows
private theorem box11105_6_gram13_run0_eq : (box11105_6_gram7_right.bind (run row11105Orientation.signs 12 0xa96476ba74ba75a9b4a672a575a4a674976476ba74bab4a6)) = box11105_6_gram13_run0 := by decide +kernel

private theorem box11105_6_gram13_run : box11105_6_gram7_right.bind (run row11105Orientation.signs 12 0xa96476ba74ba75a9b4a672a575a4a674976476ba74bab4a6) = box11105_6_gram13_run0 :=
  box11105_6_gram13_run0_eq

private def box11105_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram13_run0 0 0 4 5 (92715742484436) false).map Grid.toRows)
private def box11105_6_gram13_left : Option (Grid 12) := box11105_6_gram13_leftRows.map Grid.ofRows
private theorem box11105_6_gram13_left_eq : splitChild? row11105Orientation.signs box11105_6_gram13_run0 0 0 4 5 (92715742484436) false = box11105_6_gram13_left := by decide +kernel

private def box11105_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_6_gram13_run0 0 0 4 5 (92715742484436) true).map Grid.toRows)
private def box11105_6_gram13_right : Option (Grid 12) := box11105_6_gram13_rightRows.map Grid.ofRows
private theorem box11105_6_gram13_right_eq : splitChild? row11105Orientation.signs box11105_6_gram13_run0 0 0 4 5 (92715742484436) true = box11105_6_gram13_right := by decide +kernel

private def box11105_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram13_left.bind (run row11105Orientation.signs 13 0x71627652726172412130321072a6217675a465a46574a2547254))).map Grid.toRows)
private def box11105_6_gram14_run0 : Option (Grid 12) := box11105_6_gram14_run0Rows.map Grid.ofRows
private theorem box11105_6_gram14_run0_eq : (box11105_6_gram13_left.bind (run row11105Orientation.signs 13 0x71627652726172412130321072a6217675a465a46574a2547254)) = box11105_6_gram14_run0 := by decide +kernel

private theorem box11105_6_gram14_run : box11105_6_gram13_left.bind (run row11105Orientation.signs 13 0x71627652726172412130321072a6217675a465a46574a2547254) = box11105_6_gram14_run0 :=
  box11105_6_gram14_run0_eq

def box11105_6_gram14 : Tree 12 := .close 13 0x71627652726172412130321072a6217675a465a46574a2547254
private theorem box11105_6_gram14_checked : box11105_6_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box11105_6_gram14_run (by decide +kernel)

private def box11105_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram13_right.bind (run row11105Orientation.signs 16 0x9732726172412130321092a672a6217693b572a5b375b5a495a475a4a2545342))).map Grid.toRows)
private def box11105_6_gram15_run0 : Option (Grid 12) := box11105_6_gram15_run0Rows.map Grid.ofRows
private theorem box11105_6_gram15_run0_eq : (box11105_6_gram13_right.bind (run row11105Orientation.signs 16 0x9732726172412130321092a672a6217693b572a5b375b5a495a475a4a2545342)) = box11105_6_gram15_run0 := by decide +kernel

private theorem box11105_6_gram15_run : box11105_6_gram13_right.bind (run row11105Orientation.signs 16 0x9732726172412130321092a672a6217693b572a5b375b5a495a475a4a2545342) = box11105_6_gram15_run0 :=
  box11105_6_gram15_run0_eq

def box11105_6_gram15 : Tree 12 := .close 16 0x9732726172412130321092a672a6217693b572a5b375b5a495a475a4a2545342
private theorem box11105_6_gram15_checked : box11105_6_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11105_6_gram15_run (by decide +kernel)

def box11105_6_gram13 : Tree 12 := .split 12 0xa96476ba74ba75a9b4a672a575a4a674976476ba74bab4a6 4 5 (92715742484436) box11105_6_gram14 box11105_6_gram15
private theorem box11105_6_gram13_checked : box11105_6_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box11105_6_gram13_run box11105_6_gram13_left_eq box11105_6_gram13_right_eq box11105_6_gram14_checked box11105_6_gram15_checked

def box11105_6_gram7 : Tree 12 := .split 1 0xa254 6 10 (-81362985447602) box11105_6_gram8 box11105_6_gram13
private theorem box11105_6_gram7_checked : box11105_6_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_6_gram7_run box11105_6_gram7_left_eq box11105_6_gram7_right_eq box11105_6_gram8_checked box11105_6_gram13_checked

def box11105_6_gram3 : Tree 12 := .split 1 0xb4a6 4 5 (69984104083915) box11105_6_gram4 box11105_6_gram7
private theorem box11105_6_gram3_checked : box11105_6_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_6_gram3_run box11105_6_gram3_left_eq box11105_6_gram3_right_eq box11105_6_gram4_checked box11105_6_gram7_checked

def box11105_6_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-112579532586387) box11105_6_gram2 box11105_6_gram3
private theorem box11105_6_gram1_checked : box11105_6_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_6_gram1_run box11105_6_gram1_left_eq box11105_6_gram1_right_eq box11105_6_gram2_checked box11105_6_gram3_checked

private def box11105_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram0_right.bind (run row11105Orientation.signs 32 0x76a4a694a9b7a6b7b9a776949783874272412130321097ba76baa9b7a6b7b9a793b5b39597838742954272412130321076baa6b793b59264726421648452534276ba42a595a48254))).map Grid.toRows)
private def box11105_6_gram16_run0 : Option (Grid 12) := box11105_6_gram16_run0Rows.map Grid.ofRows
private theorem box11105_6_gram16_run0_eq : (box11105_6_gram0_right.bind (run row11105Orientation.signs 32 0x76a4a694a9b7a6b7b9a776949783874272412130321097ba76baa9b7a6b7b9a793b5b39597838742954272412130321076baa6b793b59264726421648452534276ba42a595a48254)) = box11105_6_gram16_run0 := by decide +kernel

private def box11105_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_6_gram16_run0.bind (run row11105Orientation.signs 4 0x76a4a694a9b7a6b7))).map Grid.toRows)
private def box11105_6_gram16_run32 : Option (Grid 12) := box11105_6_gram16_run32Rows.map Grid.ofRows
private theorem box11105_6_gram16_run32_eq : (box11105_6_gram16_run0.bind (run row11105Orientation.signs 4 0x76a4a694a9b7a6b7)) = box11105_6_gram16_run32 := by decide +kernel

private theorem box11105_6_gram16_run : box11105_6_gram0_right.bind (run row11105Orientation.signs 36 0x76a4a694a9b7a6b7b9a776949783874272412130321097ba76baa9b7a6b7b9a793b5b39597838742954272412130321076baa6b793b59264726421648452534276ba42a595a48254) = box11105_6_gram16_run32 :=
  run_from_eq row11105Orientation.signs 32 4 0x76a4a694a9b7a6b7b9a776949783874272412130321097ba76baa9b7a6b7b9a793b5b39597838742954272412130321076baa6b793b59264726421648452534276ba42a595a48254 box11105_6_gram16_run0_eq (box11105_6_gram16_run32_eq)

def box11105_6_gram16 : Tree 12 := .close 36 0x76a4a694a9b7a6b7b9a776949783874272412130321097ba76baa9b7a6b7b9a793b5b39597838742954272412130321076baa6b793b59264726421648452534276ba42a595a48254
private theorem box11105_6_gram16_checked : box11105_6_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_6_gram16_run (by decide +kernel)

def box11105_6_gram0 : Tree 12 := .split 12 0xb3a72140a3b7b3a740212140a3b797bab3a797a472a4a674 4 5 (115447380884958) box11105_6_gram1 box11105_6_gram16
private theorem box11105_6_gram0_checked : box11105_6_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_6_start = true :=
  Tree.checkToFrom_split_eq box11105_6_gram0_run box11105_6_gram0_left_eq box11105_6_gram0_right_eq box11105_6_gram1_checked box11105_6_gram16_checked

def box11105_6 : CoherenceTree 12 := .box box11105_6_gram0

theorem box11105_6_checked : box11105_6.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11105_6_gram0)
    box11105_6_start_eq box11105_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
