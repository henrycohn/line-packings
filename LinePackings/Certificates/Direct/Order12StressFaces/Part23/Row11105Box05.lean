module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11105_5_start : Option (Grid 12) := box11105_5_startRows.map Grid.ofRows
private theorem box11105_5_start_eq : (some (angleStart row11105Pattern row11105Cuts (205635062673177, 206004498580110))) = box11105_5_start := by decide +kernel

private def box11105_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_start.bind (run row11105Orientation.signs 15 0xb3a7a3b7b3a7a3b7b3a7a3b7b3a721404021214097baa3b797a472a4a674))).map Grid.toRows)
private def box11105_5_gram0_run0 : Option (Grid 12) := box11105_5_gram0_run0Rows.map Grid.ofRows
private theorem box11105_5_gram0_run0_eq : (box11105_5_start.bind (run row11105Orientation.signs 15 0xb3a7a3b7b3a7a3b7b3a7a3b7b3a721404021214097baa3b797a472a4a674)) = box11105_5_gram0_run0 := by decide +kernel

private theorem box11105_5_gram0_run : box11105_5_start.bind (run row11105Orientation.signs 15 0xb3a7a3b7b3a7a3b7b3a7a3b7b3a721404021214097baa3b797a472a4a674) = box11105_5_gram0_run0 :=
  box11105_5_gram0_run0_eq

private def box11105_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram0_run0 0 0 4 5 (114756288986714) false).map Grid.toRows)
private def box11105_5_gram0_left : Option (Grid 12) := box11105_5_gram0_leftRows.map Grid.ofRows
private theorem box11105_5_gram0_left_eq : splitChild? row11105Orientation.signs box11105_5_gram0_run0 0 0 4 5 (114756288986714) false = box11105_5_gram0_left := by decide +kernel

private def box11105_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram0_run0 0 0 4 5 (114756288986714) true).map Grid.toRows)
private def box11105_5_gram0_right : Option (Grid 12) := box11105_5_gram0_rightRows.map Grid.ofRows
private theorem box11105_5_gram0_right_eq : splitChild? row11105Orientation.signs box11105_5_gram0_run0 0 0 4 5 (114756288986714) true = box11105_5_gram0_right := by decide +kernel

private def box11105_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_5_gram1_run0 : Option (Grid 12) := box11105_5_gram1_run0Rows.map Grid.ofRows
private theorem box11105_5_gram1_run0_eq : (box11105_5_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_5_gram1_run0 := by decide +kernel

private theorem box11105_5_gram1_run : box11105_5_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_5_gram1_run0 :=
  box11105_5_gram1_run0_eq

private def box11105_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram1_run0 0 0 6 10 (-111624056570996) false).map Grid.toRows)
private def box11105_5_gram1_left : Option (Grid 12) := box11105_5_gram1_leftRows.map Grid.ofRows
private theorem box11105_5_gram1_left_eq : splitChild? row11105Orientation.signs box11105_5_gram1_run0 0 0 6 10 (-111624056570996) false = box11105_5_gram1_left := by decide +kernel

private def box11105_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram1_run0 0 0 6 10 (-111624056570996) true).map Grid.toRows)
private def box11105_5_gram1_right : Option (Grid 12) := box11105_5_gram1_rightRows.map Grid.ofRows
private theorem box11105_5_gram1_right_eq : splitChild? row11105Orientation.signs box11105_5_gram1_run0 0 0 6 10 (-111624056570996) true = box11105_5_gram1_right := by decide +kernel

private def box11105_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_5_gram2_run0 : Option (Grid 12) := box11105_5_gram2_run0Rows.map Grid.ofRows
private theorem box11105_5_gram2_run0_eq : (box11105_5_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_5_gram2_run0 := by decide +kernel

private theorem box11105_5_gram2_run : box11105_5_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_5_gram2_run0 :=
  box11105_5_gram2_run0_eq

def box11105_5_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_5_gram2_checked : box11105_5_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_5_gram2_run (by decide +kernel)

private def box11105_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6))).map Grid.toRows)
private def box11105_5_gram3_run0 : Option (Grid 12) := box11105_5_gram3_run0Rows.map Grid.ofRows
private theorem box11105_5_gram3_run0_eq : (box11105_5_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6)) = box11105_5_gram3_run0 := by decide +kernel

private theorem box11105_5_gram3_run : box11105_5_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6) = box11105_5_gram3_run0 :=
  box11105_5_gram3_run0_eq

private def box11105_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram3_run0 0 0 4 5 (69132184190016) false).map Grid.toRows)
private def box11105_5_gram3_left : Option (Grid 12) := box11105_5_gram3_leftRows.map Grid.ofRows
private theorem box11105_5_gram3_left_eq : splitChild? row11105Orientation.signs box11105_5_gram3_run0 0 0 4 5 (69132184190016) false = box11105_5_gram3_left := by decide +kernel

private def box11105_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram3_run0 0 0 4 5 (69132184190016) true).map Grid.toRows)
private def box11105_5_gram3_right : Option (Grid 12) := box11105_5_gram3_rightRows.map Grid.ofRows
private theorem box11105_5_gram3_right_eq : splitChild? row11105Orientation.signs box11105_5_gram3_run0 0 0 4 5 (69132184190016) true = box11105_5_gram3_right := by decide +kernel

private def box11105_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram3_left.bind (run row11105Orientation.signs 10 0x213043103210213032102174725472b675a4b254))).map Grid.toRows)
private def box11105_5_gram4_run0 : Option (Grid 12) := box11105_5_gram4_run0Rows.map Grid.ofRows
private theorem box11105_5_gram4_run0_eq : (box11105_5_gram3_left.bind (run row11105Orientation.signs 10 0x213043103210213032102174725472b675a4b254)) = box11105_5_gram4_run0 := by decide +kernel

private theorem box11105_5_gram4_run : box11105_5_gram3_left.bind (run row11105Orientation.signs 10 0x213043103210213032102174725472b675a4b254) = box11105_5_gram4_run0 :=
  box11105_5_gram4_run0_eq

private def box11105_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram4_run0 0 0 6 10 (-80444438876625) false).map Grid.toRows)
private def box11105_5_gram4_left : Option (Grid 12) := box11105_5_gram4_leftRows.map Grid.ofRows
private theorem box11105_5_gram4_left_eq : splitChild? row11105Orientation.signs box11105_5_gram4_run0 0 0 6 10 (-80444438876625) false = box11105_5_gram4_left := by decide +kernel

private def box11105_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram4_run0 0 0 6 10 (-80444438876625) true).map Grid.toRows)
private def box11105_5_gram4_right : Option (Grid 12) := box11105_5_gram4_rightRows.map Grid.ofRows
private theorem box11105_5_gram4_right_eq : splitChild? row11105Orientation.signs box11105_5_gram4_run0 0 0 6 10 (-80444438876625) true = box11105_5_gram4_right := by decide +kernel

private def box11105_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram4_left.bind (run row11105Orientation.signs 31 0x107371637043714270424031632143212130321042762176639461747254637243727542713272617241432121303210217672a46174725476ba74bab4a6))).map Grid.toRows)
private def box11105_5_gram5_run0 : Option (Grid 12) := box11105_5_gram5_run0Rows.map Grid.ofRows
private theorem box11105_5_gram5_run0_eq : (box11105_5_gram4_left.bind (run row11105Orientation.signs 31 0x107371637043714270424031632143212130321042762176639461747254637243727542713272617241432121303210217672a46174725476ba74bab4a6)) = box11105_5_gram5_run0 := by decide +kernel

private theorem box11105_5_gram5_run : box11105_5_gram4_left.bind (run row11105Orientation.signs 31 0x107371637043714270424031632143212130321042762176639461747254637243727542713272617241432121303210217672a46174725476ba74bab4a6) = box11105_5_gram5_run0 :=
  box11105_5_gram5_run0_eq

def box11105_5_gram5 : Tree 12 := .close 31 0x107371637043714270424031632143212130321042762176639461747254637243727542713272617241432121303210217672a46174725476ba74bab4a6
private theorem box11105_5_gram5_checked : box11105_5_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11105_5_gram5_run (by decide +kernel)

private def box11105_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram4_right.bind (run row11105Orientation.signs 32 0x21b5b19591745174b15497839583b263716363725362516253425142b132632187402130321093ba84a963a965a7b3a7a376b27642762176b1a463946174a96493647254637243727542703272617241432140212130321074ba93bab9a6b4a6217676a4))).map Grid.toRows)
private def box11105_5_gram6_run0 : Option (Grid 12) := box11105_5_gram6_run0Rows.map Grid.ofRows
private theorem box11105_5_gram6_run0_eq : (box11105_5_gram4_right.bind (run row11105Orientation.signs 32 0x21b5b19591745174b15497839583b263716363725362516253425142b132632187402130321093ba84a963a965a7b3a7a376b27642762176b1a463946174a96493647254637243727542703272617241432140212130321074ba93bab9a6b4a6217676a4)) = box11105_5_gram6_run0 := by decide +kernel

private def box11105_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram6_run0.bind (run row11105Orientation.signs 18 0x21b5b19591745174b15497839583b263716363725362516253425142b132632187402130))).map Grid.toRows)
private def box11105_5_gram6_run32 : Option (Grid 12) := box11105_5_gram6_run32Rows.map Grid.ofRows
private theorem box11105_5_gram6_run32_eq : (box11105_5_gram6_run0.bind (run row11105Orientation.signs 18 0x21b5b19591745174b15497839583b263716363725362516253425142b132632187402130)) = box11105_5_gram6_run32 := by decide +kernel

private theorem box11105_5_gram6_run : box11105_5_gram4_right.bind (run row11105Orientation.signs 50 0x21b5b19591745174b15497839583b263716363725362516253425142b132632187402130321093ba84a963a965a7b3a7a376b27642762176b1a463946174a96493647254637243727542703272617241432140212130321074ba93bab9a6b4a6217676a4) = box11105_5_gram6_run32 :=
  run_from_eq row11105Orientation.signs 32 18 0x21b5b19591745174b15497839583b263716363725362516253425142b132632187402130321093ba84a963a965a7b3a7a376b27642762176b1a463946174a96493647254637243727542703272617241432140212130321074ba93bab9a6b4a6217676a4 box11105_5_gram6_run0_eq (box11105_5_gram6_run32_eq)

def box11105_5_gram6 : Tree 12 := .close 50 0x21b5b19591745174b15497839583b263716363725362516253425142b132632187402130321093ba84a963a965a7b3a7a376b27642762176b1a463946174a96493647254637243727542703272617241432140212130321074ba93bab9a6b4a6217676a4
private theorem box11105_5_gram6_checked : box11105_5_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11105_5_gram6_run (by decide +kernel)

def box11105_5_gram4 : Tree 12 := .split 10 0x213043103210213032102174725472b675a4b254 6 10 (-80444438876625) box11105_5_gram5 box11105_5_gram6
private theorem box11105_5_gram4_checked : box11105_5_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_5_gram4_run box11105_5_gram4_left_eq box11105_5_gram4_right_eq box11105_5_gram5_checked box11105_5_gram6_checked

private theorem box11105_5_gram7_run : box11105_5_gram3_right.bind (run row11105Orientation.signs 0 0x0) = box11105_5_gram3_right :=
  run_from_zero row11105Orientation.signs 0 box11105_5_gram3_right

private def box11105_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram3_right 0 0 6 10 (-80444438876625) false).map Grid.toRows)
private def box11105_5_gram7_left : Option (Grid 12) := box11105_5_gram7_leftRows.map Grid.ofRows
private theorem box11105_5_gram7_left_eq : splitChild? row11105Orientation.signs box11105_5_gram3_right 0 0 6 10 (-80444438876625) false = box11105_5_gram7_left := by decide +kernel

private def box11105_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram3_right 0 0 6 10 (-80444438876625) true).map Grid.toRows)
private def box11105_5_gram7_right : Option (Grid 12) := box11105_5_gram7_rightRows.map Grid.ofRows
private theorem box11105_5_gram7_right_eq : splitChild? row11105Orientation.signs box11105_5_gram3_right 0 0 6 10 (-80444438876625) true = box11105_5_gram7_right := by decide +kernel

private def box11105_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram7_left.bind (run row11105Orientation.signs 6 0xa176617476ba74bab4a6a964))).map Grid.toRows)
private def box11105_5_gram8_run0 : Option (Grid 12) := box11105_5_gram8_run0Rows.map Grid.ofRows
private theorem box11105_5_gram8_run0_eq : (box11105_5_gram7_left.bind (run row11105Orientation.signs 6 0xa176617476ba74bab4a6a964)) = box11105_5_gram8_run0 := by decide +kernel

private theorem box11105_5_gram8_run : box11105_5_gram7_left.bind (run row11105Orientation.signs 6 0xa176617476ba74bab4a6a964) = box11105_5_gram8_run0 :=
  box11105_5_gram8_run0_eq

private def box11105_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram8_run0 0 0 4 5 (91944236588365) false).map Grid.toRows)
private def box11105_5_gram8_left : Option (Grid 12) := box11105_5_gram8_leftRows.map Grid.ofRows
private theorem box11105_5_gram8_left_eq : splitChild? row11105Orientation.signs box11105_5_gram8_run0 0 0 4 5 (91944236588365) false = box11105_5_gram8_left := by decide +kernel

private def box11105_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram8_run0 0 0 4 5 (91944236588365) true).map Grid.toRows)
private def box11105_5_gram8_right : Option (Grid 12) := box11105_5_gram8_rightRows.map Grid.ofRows
private theorem box11105_5_gram8_right_eq : splitChild? row11105Orientation.signs box11105_5_gram8_run0 0 0 4 5 (91944236588365) true = box11105_5_gram8_right := by decide +kernel

private def box11105_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram8_left.bind (run row11105Orientation.signs 3 0x72a575a4a254))).map Grid.toRows)
private def box11105_5_gram9_run0 : Option (Grid 12) := box11105_5_gram9_run0Rows.map Grid.ofRows
private theorem box11105_5_gram9_run0_eq : (box11105_5_gram8_left.bind (run row11105Orientation.signs 3 0x72a575a4a254)) = box11105_5_gram9_run0 := by decide +kernel

private theorem box11105_5_gram9_run : box11105_5_gram8_left.bind (run row11105Orientation.signs 3 0x72a575a4a254) = box11105_5_gram9_run0 :=
  box11105_5_gram9_run0_eq

private def box11105_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram9_run0 0 0 6 10 (-96034247723811) false).map Grid.toRows)
private def box11105_5_gram9_left : Option (Grid 12) := box11105_5_gram9_leftRows.map Grid.ofRows
private theorem box11105_5_gram9_left_eq : splitChild? row11105Orientation.signs box11105_5_gram9_run0 0 0 6 10 (-96034247723811) false = box11105_5_gram9_left := by decide +kernel

private def box11105_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_5_gram9_run0 0 0 6 10 (-96034247723811) true).map Grid.toRows)
private def box11105_5_gram9_right : Option (Grid 12) := box11105_5_gram9_rightRows.map Grid.ofRows
private theorem box11105_5_gram9_right_eq : splitChild? row11105Orientation.signs box11105_5_gram9_run0 0 0 6 10 (-96034247723811) true = box11105_5_gram9_right := by decide +kernel

private def box11105_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram9_left.bind (run row11105Orientation.signs 18 0x615251422130321042b6b2a6217651a46174725476ba74bab2a9b9a6b4a692a665a4a964))).map Grid.toRows)
private def box11105_5_gram10_run0 : Option (Grid 12) := box11105_5_gram10_run0Rows.map Grid.ofRows
private theorem box11105_5_gram10_run0_eq : (box11105_5_gram9_left.bind (run row11105Orientation.signs 18 0x615251422130321042b6b2a6217651a46174725476ba74bab2a9b9a6b4a692a665a4a964)) = box11105_5_gram10_run0 := by decide +kernel

private theorem box11105_5_gram10_run : box11105_5_gram9_left.bind (run row11105Orientation.signs 18 0x615251422130321042b6b2a6217651a46174725476ba74bab2a9b9a6b4a692a665a4a964) = box11105_5_gram10_run0 :=
  box11105_5_gram10_run0_eq

def box11105_5_gram10 : Tree 12 := .close 18 0x615251422130321042b6b2a6217651a46174725476ba74bab2a9b9a6b4a692a665a4a964
private theorem box11105_5_gram10_checked : box11105_5_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box11105_5_gram10_run (by decide +kernel)

private def box11105_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram9_right.bind (run row11105Orientation.signs 18 0x743243212130321042b621b6b2a672a67296b1a4617497ba76ba74bab2a9b4a692a6a176))).map Grid.toRows)
private def box11105_5_gram11_run0 : Option (Grid 12) := box11105_5_gram11_run0Rows.map Grid.ofRows
private theorem box11105_5_gram11_run0_eq : (box11105_5_gram9_right.bind (run row11105Orientation.signs 18 0x743243212130321042b621b6b2a672a67296b1a4617497ba76ba74bab2a9b4a692a6a176)) = box11105_5_gram11_run0 := by decide +kernel

private theorem box11105_5_gram11_run : box11105_5_gram9_right.bind (run row11105Orientation.signs 18 0x743243212130321042b621b6b2a672a67296b1a4617497ba76ba74bab2a9b4a692a6a176) = box11105_5_gram11_run0 :=
  box11105_5_gram11_run0_eq

def box11105_5_gram11 : Tree 12 := .close 18 0x743243212130321042b621b6b2a672a67296b1a4617497ba76ba74bab2a9b4a692a6a176
private theorem box11105_5_gram11_checked : box11105_5_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11105_5_gram11_run (by decide +kernel)

def box11105_5_gram9 : Tree 12 := .split 3 0x72a575a4a254 6 10 (-96034247723811) box11105_5_gram10 box11105_5_gram11
private theorem box11105_5_gram9_checked : box11105_5_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box11105_5_gram9_run box11105_5_gram9_left_eq box11105_5_gram9_right_eq box11105_5_gram10_checked box11105_5_gram11_checked

private def box11105_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram8_right.bind (run row11105Orientation.signs 19 0x64979783876193baa3b7b39581528671534181b595a4b1a451a421a48694b854a25482548452))).map Grid.toRows)
private def box11105_5_gram12_run0 : Option (Grid 12) := box11105_5_gram12_run0Rows.map Grid.ofRows
private theorem box11105_5_gram12_run0_eq : (box11105_5_gram8_right.bind (run row11105Orientation.signs 19 0x64979783876193baa3b7b39581528671534181b595a4b1a451a421a48694b854a25482548452)) = box11105_5_gram12_run0 := by decide +kernel

private theorem box11105_5_gram12_run : box11105_5_gram8_right.bind (run row11105Orientation.signs 19 0x64979783876193baa3b7b39581528671534181b595a4b1a451a421a48694b854a25482548452) = box11105_5_gram12_run0 :=
  box11105_5_gram12_run0_eq

def box11105_5_gram12 : Tree 12 := .close 19 0x64979783876193baa3b7b39581528671534181b595a4b1a451a421a48694b854a25482548452
private theorem box11105_5_gram12_checked : box11105_5_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box11105_5_gram12_run (by decide +kernel)

def box11105_5_gram8 : Tree 12 := .split 6 0xa176617476ba74bab4a6a964 4 5 (91944236588365) box11105_5_gram9 box11105_5_gram12
private theorem box11105_5_gram8_checked : box11105_5_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box11105_5_gram8_run box11105_5_gram8_left_eq box11105_5_gram8_right_eq box11105_5_gram9_checked box11105_5_gram12_checked

private def box11105_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram7_right.bind (run row11105Orientation.signs 32 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761a361849693b581b58694b85486718761b8a963b7b3a7a896849681b595a475a4b1a451a48694a674a1746174a96486718761a361534197ba76ba74bab8a963b7b4a6a896849681b5b1a451a4a674a1746174a9648671876176ba74bab8a9b4a681b5b1a451a4a674a1746174a964b85474baa6b9b8a9b9a6b4a676a4a964a164))).map Grid.toRows)
private def box11105_5_gram13_run0 : Option (Grid 12) := box11105_5_gram13_run0Rows.map Grid.ofRows
private theorem box11105_5_gram13_run0_eq : (box11105_5_gram7_right.bind (run row11105Orientation.signs 32 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761a361849693b581b58694b85486718761b8a963b7b3a7a896849681b595a475a4b1a451a48694a674a1746174a96486718761a361534197ba76ba74bab8a963b7b4a6a896849681b5b1a451a4a674a1746174a9648671876176ba74bab8a9b4a681b5b1a451a4a674a1746174a964b85474baa6b9b8a9b9a6b4a676a4a964a164)) = box11105_5_gram13_run0 := by decide +kernel

private def box11105_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram13_run0.bind (run row11105Orientation.signs 32 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761a361849693b581b58694b85486718761b8a963b7b3a7a896849681b595a475a4b1a451a48694a674a1746174a96486718761a361534197ba76ba74bab8a963b7))).map Grid.toRows)
private def box11105_5_gram13_run32 : Option (Grid 12) := box11105_5_gram13_run32Rows.map Grid.ofRows
private theorem box11105_5_gram13_run32_eq : (box11105_5_gram13_run0.bind (run row11105Orientation.signs 32 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761a361849693b581b58694b85486718761b8a963b7b3a7a896849681b595a475a4b1a451a48694a674a1746174a96486718761a361534197ba76ba74bab8a963b7)) = box11105_5_gram13_run32 := by decide +kernel

private def box11105_5_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram13_run32.bind (run row11105Orientation.signs 32 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761))).map Grid.toRows)
private def box11105_5_gram13_run64 : Option (Grid 12) := box11105_5_gram13_run64Rows.map Grid.ofRows
private theorem box11105_5_gram13_run64_eq : (box11105_5_gram13_run32.bind (run row11105Orientation.signs 32 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761)) = box11105_5_gram13_run64 := by decide +kernel

private def box11105_5_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram13_run64.bind (run row11105Orientation.signs 8 0x94767694978393bab3a7a376639893b5))).map Grid.toRows)
private def box11105_5_gram13_run96 : Option (Grid 12) := box11105_5_gram13_run96Rows.map Grid.ofRows
private theorem box11105_5_gram13_run96_eq : (box11105_5_gram13_run64.bind (run row11105Orientation.signs 8 0x94767694978393bab3a7a376639893b5)) = box11105_5_gram13_run96 := by decide +kernel

private theorem box11105_5_gram13_run : box11105_5_gram7_right.bind (run row11105Orientation.signs 104 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761a361849693b581b58694b85486718761b8a963b7b3a7a896849681b595a475a4b1a451a48694a674a1746174a96486718761a361534197ba76ba74bab8a963b7b4a6a896849681b5b1a451a4a674a1746174a9648671876176ba74bab8a9b4a681b5b1a451a4a674a1746174a964b85474baa6b9b8a9b9a6b4a676a4a964a164) = box11105_5_gram13_run96 :=
  run_from_eq row11105Orientation.signs 32 72 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761a361849693b581b58694b85486718761b8a963b7b3a7a896849681b595a475a4b1a451a48694a674a1746174a96486718761a361534197ba76ba74bab8a963b7b4a6a896849681b5b1a451a4a674a1746174a9648671876176ba74bab8a9b4a681b5b1a451a4a674a1746174a964b85474baa6b9b8a9b9a6b4a676a4a964a164 box11105_5_gram13_run0_eq (run_from_eq row11105Orientation.signs 32 40 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761a361849693b581b58694b85486718761b8a963b7b3a7a896849681b595a475a4b1a451a48694a674a1746174a96486718761a361534197ba76ba74bab8a963b7 box11105_5_gram13_run32_eq (run_from_eq row11105Orientation.signs 32 8 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761 box11105_5_gram13_run64_eq (box11105_5_gram13_run96_eq)))

def box11105_5_gram13 : Tree 12 := .close 104 0x94767694978393bab3a7a376639893b58694867463b795a7b3a784968694978386718761a36197ba849693b581b58694a964b85486718761534176ba63b795a7b3a7849681b58694b854978386718761a361849693b581b58694b85486718761b8a963b7b3a7a896849681b595a475a4b1a451a48694a674a1746174a96486718761a361534197ba76ba74bab8a963b7b4a6a896849681b5b1a451a4a674a1746174a9648671876176ba74bab8a9b4a681b5b1a451a4a674a1746174a964b85474baa6b9b8a9b9a6b4a676a4a964a164
private theorem box11105_5_gram13_checked : box11105_5_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box11105_5_gram13_run (by decide +kernel)

def box11105_5_gram7 : Tree 12 := .split 0 0x0 6 10 (-80444438876625) box11105_5_gram8 box11105_5_gram13
private theorem box11105_5_gram7_checked : box11105_5_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_5_gram7_run box11105_5_gram7_left_eq box11105_5_gram7_right_eq box11105_5_gram8_checked box11105_5_gram13_checked

def box11105_5_gram3 : Tree 12 := .split 1 0xb4a6 4 5 (69132184190016) box11105_5_gram4 box11105_5_gram7
private theorem box11105_5_gram3_checked : box11105_5_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_5_gram3_run box11105_5_gram3_left_eq box11105_5_gram3_right_eq box11105_5_gram4_checked box11105_5_gram7_checked

def box11105_5_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-111624056570996) box11105_5_gram2 box11105_5_gram3
private theorem box11105_5_gram1_checked : box11105_5_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_5_gram1_run box11105_5_gram1_left_eq box11105_5_gram1_right_eq box11105_5_gram2_checked box11105_5_gram3_checked

private def box11105_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram0_right.bind (run row11105Orientation.signs 32 0xa694a6b9a9b7a6b7b9a776949783874272412130321097ba76baa6b9a9b7a6b7b9a793b5b39595a49783874272412130321097ba76baa9b7b9a7b3a793b597838742724121303210a3b7b3a7b39521303210a3b793b5b395726421648452534293b542a595a482545342))).map Grid.toRows)
private def box11105_5_gram14_run0 : Option (Grid 12) := box11105_5_gram14_run0Rows.map Grid.ofRows
private theorem box11105_5_gram14_run0_eq : (box11105_5_gram0_right.bind (run row11105Orientation.signs 32 0xa694a6b9a9b7a6b7b9a776949783874272412130321097ba76baa6b9a9b7a6b7b9a793b5b39595a49783874272412130321097ba76baa9b7b9a7b3a793b597838742724121303210a3b7b3a7b39521303210a3b793b5b395726421648452534293b542a595a482545342)) = box11105_5_gram14_run0 := by decide +kernel

private def box11105_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_5_gram14_run0.bind (run row11105Orientation.signs 21 0xa694a6b9a9b7a6b7b9a776949783874272412130321097ba76baa6b9a9b7a6b7b9a793b5b39595a49783))).map Grid.toRows)
private def box11105_5_gram14_run32 : Option (Grid 12) := box11105_5_gram14_run32Rows.map Grid.ofRows
private theorem box11105_5_gram14_run32_eq : (box11105_5_gram14_run0.bind (run row11105Orientation.signs 21 0xa694a6b9a9b7a6b7b9a776949783874272412130321097ba76baa6b9a9b7a6b7b9a793b5b39595a49783)) = box11105_5_gram14_run32 := by decide +kernel

private theorem box11105_5_gram14_run : box11105_5_gram0_right.bind (run row11105Orientation.signs 53 0xa694a6b9a9b7a6b7b9a776949783874272412130321097ba76baa6b9a9b7a6b7b9a793b5b39595a49783874272412130321097ba76baa9b7b9a7b3a793b597838742724121303210a3b7b3a7b39521303210a3b793b5b395726421648452534293b542a595a482545342) = box11105_5_gram14_run32 :=
  run_from_eq row11105Orientation.signs 32 21 0xa694a6b9a9b7a6b7b9a776949783874272412130321097ba76baa6b9a9b7a6b7b9a793b5b39595a49783874272412130321097ba76baa9b7b9a7b3a793b597838742724121303210a3b7b3a7b39521303210a3b793b5b395726421648452534293b542a595a482545342 box11105_5_gram14_run0_eq (box11105_5_gram14_run32_eq)

def box11105_5_gram14 : Tree 12 := .close 53 0xa694a6b9a9b7a6b7b9a776949783874272412130321097ba76baa6b9a9b7a6b7b9a793b5b39595a49783874272412130321097ba76baa9b7b9a7b3a793b597838742724121303210a3b7b3a7b39521303210a3b793b5b395726421648452534293b542a595a482545342
private theorem box11105_5_gram14_checked : box11105_5_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_5_gram14_run (by decide +kernel)

def box11105_5_gram0 : Tree 12 := .split 15 0xb3a7a3b7b3a7a3b7b3a7a3b7b3a721404021214097baa3b797a472a4a674 4 5 (114756288986714) box11105_5_gram1 box11105_5_gram14
private theorem box11105_5_gram0_checked : box11105_5_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_5_start = true :=
  Tree.checkToFrom_split_eq box11105_5_gram0_run box11105_5_gram0_left_eq box11105_5_gram0_right_eq box11105_5_gram1_checked box11105_5_gram14_checked

def box11105_5 : CoherenceTree 12 := .box box11105_5_gram0

theorem box11105_5_checked : box11105_5.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11105_5_gram0)
    box11105_5_start_eq box11105_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
