module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11105_3_start : Option (Grid 12) := box11105_3_startRows.map Grid.ofRows
private theorem box11105_3_start_eq : (some (angleStart row11105Pattern row11105Cuts (204896190859312, 205265626766245))) = box11105_3_start := by decide +kernel

private def box11105_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_start.bind (run row11105Orientation.signs 9 0xb3a72140a3b7b3a7a3b7b3a797a472a4a674))).map Grid.toRows)
private def box11105_3_gram0_run0 : Option (Grid 12) := box11105_3_gram0_run0Rows.map Grid.ofRows
private theorem box11105_3_gram0_run0_eq : (box11105_3_start.bind (run row11105Orientation.signs 9 0xb3a72140a3b7b3a7a3b7b3a797a472a4a674)) = box11105_3_gram0_run0 := by decide +kernel

private theorem box11105_3_gram0_run : box11105_3_start.bind (run row11105Orientation.signs 9 0xb3a72140a3b7b3a7a3b7b3a797a472a4a674) = box11105_3_gram0_run0 :=
  box11105_3_gram0_run0_eq

private def box11105_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram0_run0 0 0 4 5 (113378073571005) false).map Grid.toRows)
private def box11105_3_gram0_left : Option (Grid 12) := box11105_3_gram0_leftRows.map Grid.ofRows
private theorem box11105_3_gram0_left_eq : splitChild? row11105Orientation.signs box11105_3_gram0_run0 0 0 4 5 (113378073571005) false = box11105_3_gram0_left := by decide +kernel

private def box11105_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram0_run0 0 0 4 5 (113378073571005) true).map Grid.toRows)
private def box11105_3_gram0_right : Option (Grid 12) := box11105_3_gram0_rightRows.map Grid.ofRows
private theorem box11105_3_gram0_right_eq : splitChild? row11105Orientation.signs box11105_3_gram0_run0 0 0 4 5 (113378073571005) true = box11105_3_gram0_right := by decide +kernel

private def box11105_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_3_gram1_run0 : Option (Grid 12) := box11105_3_gram1_run0Rows.map Grid.ofRows
private theorem box11105_3_gram1_run0_eq : (box11105_3_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_3_gram1_run0 := by decide +kernel

private theorem box11105_3_gram1_run : box11105_3_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_3_gram1_run0 :=
  box11105_3_gram1_run0_eq

private def box11105_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram1_run0 0 0 6 10 (-109722042123727) false).map Grid.toRows)
private def box11105_3_gram1_left : Option (Grid 12) := box11105_3_gram1_leftRows.map Grid.ofRows
private theorem box11105_3_gram1_left_eq : splitChild? row11105Orientation.signs box11105_3_gram1_run0 0 0 6 10 (-109722042123727) false = box11105_3_gram1_left := by decide +kernel

private def box11105_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram1_run0 0 0 6 10 (-109722042123727) true).map Grid.toRows)
private def box11105_3_gram1_right : Option (Grid 12) := box11105_3_gram1_rightRows.map Grid.ofRows
private theorem box11105_3_gram1_right_eq : splitChild? row11105Orientation.signs box11105_3_gram1_run0 0 0 6 10 (-109722042123727) true = box11105_3_gram1_right := by decide +kernel

private def box11105_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_3_gram2_run0 : Option (Grid 12) := box11105_3_gram2_run0Rows.map Grid.ofRows
private theorem box11105_3_gram2_run0_eq : (box11105_3_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_3_gram2_run0 := by decide +kernel

private theorem box11105_3_gram2_run : box11105_3_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_3_gram2_run0 :=
  box11105_3_gram2_run0_eq

def box11105_3_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_3_gram2_checked : box11105_3_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_3_gram2_run (by decide +kernel)

private def box11105_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram1_right.bind (run row11105Orientation.signs 3 0x51a4a17676ba))).map Grid.toRows)
private def box11105_3_gram3_run0 : Option (Grid 12) := box11105_3_gram3_run0Rows.map Grid.ofRows
private theorem box11105_3_gram3_run0_eq : (box11105_3_gram1_right.bind (run row11105Orientation.signs 3 0x51a4a17676ba)) = box11105_3_gram3_run0 := by decide +kernel

private theorem box11105_3_gram3_run : box11105_3_gram1_right.bind (run row11105Orientation.signs 3 0x51a4a17676ba) = box11105_3_gram3_run0 :=
  box11105_3_gram3_run0_eq

private def box11105_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram3_run0 0 0 4 5 (67434296973385) false).map Grid.toRows)
private def box11105_3_gram3_left : Option (Grid 12) := box11105_3_gram3_leftRows.map Grid.ofRows
private theorem box11105_3_gram3_left_eq : splitChild? row11105Orientation.signs box11105_3_gram3_run0 0 0 4 5 (67434296973385) false = box11105_3_gram3_left := by decide +kernel

private def box11105_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram3_run0 0 0 4 5 (67434296973385) true).map Grid.toRows)
private def box11105_3_gram3_right : Option (Grid 12) := box11105_3_gram3_rightRows.map Grid.ofRows
private theorem box11105_3_gram3_right_eq : splitChild? row11105Orientation.signs box11105_3_gram3_run0 0 0 4 5 (67434296973385) true = box11105_3_gram3_right := by decide +kernel

private def box11105_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram3_left.bind (run row11105Orientation.signs 10 0x514221303210213032102174725472b675a4b254))).map Grid.toRows)
private def box11105_3_gram4_run0 : Option (Grid 12) := box11105_3_gram4_run0Rows.map Grid.ofRows
private theorem box11105_3_gram4_run0_eq : (box11105_3_gram3_left.bind (run row11105Orientation.signs 10 0x514221303210213032102174725472b675a4b254)) = box11105_3_gram4_run0 := by decide +kernel

private theorem box11105_3_gram4_run : box11105_3_gram3_left.bind (run row11105Orientation.signs 10 0x514221303210213032102174725472b675a4b254) = box11105_3_gram4_run0 :=
  box11105_3_gram4_run0_eq

private def box11105_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram4_run0 0 0 6 10 (-78612013791254) false).map Grid.toRows)
private def box11105_3_gram4_left : Option (Grid 12) := box11105_3_gram4_leftRows.map Grid.ofRows
private theorem box11105_3_gram4_left_eq : splitChild? row11105Orientation.signs box11105_3_gram4_run0 0 0 6 10 (-78612013791254) false = box11105_3_gram4_left := by decide +kernel

private def box11105_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram4_run0 0 0 6 10 (-78612013791254) true).map Grid.toRows)
private def box11105_3_gram4_right : Option (Grid 12) := box11105_3_gram4_rightRows.map Grid.ofRows
private theorem box11105_3_gram4_right_eq : splitChild? row11105Orientation.signs box11105_3_gram4_run0 0 0 6 10 (-78612013791254) true = box11105_3_gram4_right := by decide +kernel

private def box11105_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram4_left.bind (run row11105Orientation.signs 24 0x2176217561745164657261725172754251427132726165212130321065a7217675a472a461745174725476ba74bab4a6))).map Grid.toRows)
private def box11105_3_gram5_run0 : Option (Grid 12) := box11105_3_gram5_run0Rows.map Grid.ofRows
private theorem box11105_3_gram5_run0_eq : (box11105_3_gram4_left.bind (run row11105Orientation.signs 24 0x2176217561745164657261725172754251427132726165212130321065a7217675a472a461745174725476ba74bab4a6)) = box11105_3_gram5_run0 := by decide +kernel

private theorem box11105_3_gram5_run : box11105_3_gram4_left.bind (run row11105Orientation.signs 24 0x2176217561745164657261725172754251427132726165212130321065a7217675a472a461745174725476ba74bab4a6) = box11105_3_gram5_run0 :=
  box11105_3_gram5_run0_eq

def box11105_3_gram5 : Tree 12 := .close 24 0x2176217561745164657261725172754251427132726165212130321065a7217675a472a461745174725476ba74bab4a6
private theorem box11105_3_gram5_checked : box11105_3_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11105_3_gram5_run (by decide +kernel)

private def box11105_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram4_right.bind (run row11105Orientation.signs 31 0x643232414231632143212130321043baa3b9b3a9b3a7b9a693a6a376427621766374617472546372437271327261724143212130321074bab4a6217676a4))).map Grid.toRows)
private def box11105_3_gram6_run0 : Option (Grid 12) := box11105_3_gram6_run0Rows.map Grid.ofRows
private theorem box11105_3_gram6_run0_eq : (box11105_3_gram4_right.bind (run row11105Orientation.signs 31 0x643232414231632143212130321043baa3b9b3a9b3a7b9a693a6a376427621766374617472546372437271327261724143212130321074bab4a6217676a4)) = box11105_3_gram6_run0 := by decide +kernel

private theorem box11105_3_gram6_run : box11105_3_gram4_right.bind (run row11105Orientation.signs 31 0x643232414231632143212130321043baa3b9b3a9b3a7b9a693a6a376427621766374617472546372437271327261724143212130321074bab4a6217676a4) = box11105_3_gram6_run0 :=
  box11105_3_gram6_run0_eq

def box11105_3_gram6 : Tree 12 := .close 31 0x643232414231632143212130321043baa3b9b3a9b3a7b9a693a6a376427621766374617472546372437271327261724143212130321074bab4a6217676a4
private theorem box11105_3_gram6_checked : box11105_3_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11105_3_gram6_run (by decide +kernel)

def box11105_3_gram4 : Tree 12 := .split 10 0x514221303210213032102174725472b675a4b254 6 10 (-78612013791254) box11105_3_gram5 box11105_3_gram6
private theorem box11105_3_gram4_checked : box11105_3_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_3_gram4_run box11105_3_gram4_left_eq box11105_3_gram4_right_eq box11105_3_gram5_checked box11105_3_gram6_checked

private def box11105_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram3_right.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_3_gram7_run0 : Option (Grid 12) := box11105_3_gram7_run0Rows.map Grid.ofRows
private theorem box11105_3_gram7_run0_eq : (box11105_3_gram3_right.bind (run row11105Orientation.signs 1 0xa254)) = box11105_3_gram7_run0 := by decide +kernel

private theorem box11105_3_gram7_run : box11105_3_gram3_right.bind (run row11105Orientation.signs 1 0xa254) = box11105_3_gram7_run0 :=
  box11105_3_gram7_run0_eq

private def box11105_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram7_run0 0 0 6 10 (-78612013791254) false).map Grid.toRows)
private def box11105_3_gram7_left : Option (Grid 12) := box11105_3_gram7_leftRows.map Grid.ofRows
private theorem box11105_3_gram7_left_eq : splitChild? row11105Orientation.signs box11105_3_gram7_run0 0 0 6 10 (-78612013791254) false = box11105_3_gram7_left := by decide +kernel

private def box11105_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram7_run0 0 0 6 10 (-78612013791254) true).map Grid.toRows)
private def box11105_3_gram7_right : Option (Grid 12) := box11105_3_gram7_rightRows.map Grid.ofRows
private theorem box11105_3_gram7_right_eq : splitChild? row11105Orientation.signs box11105_3_gram7_run0 0 0 6 10 (-78612013791254) true = box11105_3_gram7_right := by decide +kernel

private def box11105_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram7_left.bind (run row11105Orientation.signs 7 0xa176617497ba76ba74bab4a6a964))).map Grid.toRows)
private def box11105_3_gram8_run0 : Option (Grid 12) := box11105_3_gram8_run0Rows.map Grid.ofRows
private theorem box11105_3_gram8_run0_eq : (box11105_3_gram7_left.bind (run row11105Orientation.signs 7 0xa176617497ba76ba74bab4a6a964)) = box11105_3_gram8_run0 := by decide +kernel

private theorem box11105_3_gram8_run : box11105_3_gram7_left.bind (run row11105Orientation.signs 7 0xa176617497ba76ba74bab4a6a964) = box11105_3_gram8_run0 :=
  box11105_3_gram8_run0_eq

private def box11105_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram8_run0 0 0 4 5 (90406185272195) false).map Grid.toRows)
private def box11105_3_gram8_left : Option (Grid 12) := box11105_3_gram8_leftRows.map Grid.ofRows
private theorem box11105_3_gram8_left_eq : splitChild? row11105Orientation.signs box11105_3_gram8_run0 0 0 4 5 (90406185272195) false = box11105_3_gram8_left := by decide +kernel

private def box11105_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram8_run0 0 0 4 5 (90406185272195) true).map Grid.toRows)
private def box11105_3_gram8_right : Option (Grid 12) := box11105_3_gram8_rightRows.map Grid.ofRows
private theorem box11105_3_gram8_right_eq : splitChild? row11105Orientation.signs box11105_3_gram8_run0 0 0 4 5 (90406185272195) true = box11105_3_gram8_right := by decide +kernel

private def box11105_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram8_left.bind (run row11105Orientation.signs 24 0x21a5a164a273a3725162615251427261724121303210217651a47254a15451422130321072b675a465a421a4b254a254))).map Grid.toRows)
private def box11105_3_gram9_run0 : Option (Grid 12) := box11105_3_gram9_run0Rows.map Grid.ofRows
private theorem box11105_3_gram9_run0_eq : (box11105_3_gram8_left.bind (run row11105Orientation.signs 24 0x21a5a164a273a3725162615251427261724121303210217651a47254a15451422130321072b675a465a421a4b254a254)) = box11105_3_gram9_run0 := by decide +kernel

private theorem box11105_3_gram9_run : box11105_3_gram8_left.bind (run row11105Orientation.signs 24 0x21a5a164a273a3725162615251427261724121303210217651a47254a15451422130321072b675a465a421a4b254a254) = box11105_3_gram9_run0 :=
  box11105_3_gram9_run0_eq

def box11105_3_gram9 : Tree 12 := .close 24 0x21a5a164a273a3725162615251427261724121303210217651a47254a15451422130321072b675a465a421a4b254a254
private theorem box11105_3_gram9_checked : box11105_3_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box11105_3_gram9_run (by decide +kernel)

private def box11105_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram8_right.bind (run row11105Orientation.signs 11 0x9783876193b5815253412130321095a451a421a4a254))).map Grid.toRows)
private def box11105_3_gram10_run0 : Option (Grid 12) := box11105_3_gram10_run0Rows.map Grid.ofRows
private theorem box11105_3_gram10_run0_eq : (box11105_3_gram8_right.bind (run row11105Orientation.signs 11 0x9783876193b5815253412130321095a451a421a4a254)) = box11105_3_gram10_run0 := by decide +kernel

private theorem box11105_3_gram10_run : box11105_3_gram8_right.bind (run row11105Orientation.signs 11 0x9783876193b5815253412130321095a451a421a4a254) = box11105_3_gram10_run0 :=
  box11105_3_gram10_run0_eq

def box11105_3_gram10 : Tree 12 := .close 11 0x9783876193b5815253412130321095a451a421a4a254
private theorem box11105_3_gram10_checked : box11105_3_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box11105_3_gram10_run (by decide +kernel)

def box11105_3_gram8 : Tree 12 := .split 7 0xa176617497ba76ba74bab4a6a964 4 5 (90406185272195) box11105_3_gram9 box11105_3_gram10
private theorem box11105_3_gram8_checked : box11105_3_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box11105_3_gram8_run box11105_3_gram8_left_eq box11105_3_gram8_right_eq box11105_3_gram9_checked box11105_3_gram10_checked

private def box11105_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram7_right.bind (run row11105Orientation.signs 32 0x9783876197ba76ba93bab3a7a37681b58694a674a964b85463414321213043103210b8a963b7b3a7a8968496217672a575a4514286718761a36140212130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174a964b85474bab8a963b7b4a6a17676a4))).map Grid.toRows)
private def box11105_3_gram11_run0 : Option (Grid 12) := box11105_3_gram11_run0Rows.map Grid.ofRows
private theorem box11105_3_gram11_run0_eq : (box11105_3_gram7_right.bind (run row11105Orientation.signs 32 0x9783876197ba76ba93bab3a7a37681b58694a674a964b85463414321213043103210b8a963b7b3a7a8968496217672a575a4514286718761a36140212130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174a964b85474bab8a963b7b4a6a17676a4)) = box11105_3_gram11_run0 := by decide +kernel

private def box11105_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram11_run0.bind (run row11105Orientation.signs 20 0x9783876197ba76ba93bab3a7a37681b58694a674a964b85463414321213043103210b8a963b7b3a7))).map Grid.toRows)
private def box11105_3_gram11_run32 : Option (Grid 12) := box11105_3_gram11_run32Rows.map Grid.ofRows
private theorem box11105_3_gram11_run32_eq : (box11105_3_gram11_run0.bind (run row11105Orientation.signs 20 0x9783876197ba76ba93bab3a7a37681b58694a674a964b85463414321213043103210b8a963b7b3a7)) = box11105_3_gram11_run32 := by decide +kernel

private theorem box11105_3_gram11_run : box11105_3_gram7_right.bind (run row11105Orientation.signs 52 0x9783876197ba76ba93bab3a7a37681b58694a674a964b85463414321213043103210b8a963b7b3a7a8968496217672a575a4514286718761a36140212130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174a964b85474bab8a963b7b4a6a17676a4) = box11105_3_gram11_run32 :=
  run_from_eq row11105Orientation.signs 32 20 0x9783876197ba76ba93bab3a7a37681b58694a674a964b85463414321213043103210b8a963b7b3a7a8968496217672a575a4514286718761a36140212130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174a964b85474bab8a963b7b4a6a17676a4 box11105_3_gram11_run0_eq (box11105_3_gram11_run32_eq)

def box11105_3_gram11 : Tree 12 := .close 52 0x9783876197ba76ba93bab3a7a37681b58694a674a964b85463414321213043103210b8a963b7b3a7a8968496217672a575a4514286718761a36140212130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174a964b85474bab8a963b7b4a6a17676a4
private theorem box11105_3_gram11_checked : box11105_3_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11105_3_gram11_run (by decide +kernel)

def box11105_3_gram7 : Tree 12 := .split 1 0xa254 6 10 (-78612013791254) box11105_3_gram8 box11105_3_gram11
private theorem box11105_3_gram7_checked : box11105_3_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_3_gram7_run box11105_3_gram7_left_eq box11105_3_gram7_right_eq box11105_3_gram8_checked box11105_3_gram11_checked

def box11105_3_gram3 : Tree 12 := .split 3 0x51a4a17676ba 4 5 (67434296973385) box11105_3_gram4 box11105_3_gram7
private theorem box11105_3_gram3_checked : box11105_3_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_3_gram3_run box11105_3_gram3_left_eq box11105_3_gram3_right_eq box11105_3_gram4_checked box11105_3_gram7_checked

def box11105_3_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-109722042123727) box11105_3_gram2 box11105_3_gram3
private theorem box11105_3_gram1_checked : box11105_3_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_3_gram1_run box11105_3_gram1_left_eq box11105_3_gram1_right_eq box11105_3_gram2_checked box11105_3_gram3_checked

private def box11105_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram0_right.bind (run row11105Orientation.signs 25 0x76baa6b776baa6b72130321076baa6b72130321076baa6b776baa6b7549693b58694216484526542534276ba42a595a48254))).map Grid.toRows)
private def box11105_3_gram12_run0 : Option (Grid 12) := box11105_3_gram12_run0Rows.map Grid.ofRows
private theorem box11105_3_gram12_run0_eq : (box11105_3_gram0_right.bind (run row11105Orientation.signs 25 0x76baa6b776baa6b72130321076baa6b72130321076baa6b776baa6b7549693b58694216484526542534276ba42a595a48254)) = box11105_3_gram12_run0 := by decide +kernel

private theorem box11105_3_gram12_run : box11105_3_gram0_right.bind (run row11105Orientation.signs 25 0x76baa6b776baa6b72130321076baa6b72130321076baa6b776baa6b7549693b58694216484526542534276ba42a595a48254) = box11105_3_gram12_run0 :=
  box11105_3_gram12_run0_eq

private def box11105_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram12_run0 0 0 6 10 (-109722042123727) false).map Grid.toRows)
private def box11105_3_gram12_left : Option (Grid 12) := box11105_3_gram12_leftRows.map Grid.ofRows
private theorem box11105_3_gram12_left_eq : splitChild? row11105Orientation.signs box11105_3_gram12_run0 0 0 6 10 (-109722042123727) false = box11105_3_gram12_left := by decide +kernel

private def box11105_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_3_gram12_run0 0 0 6 10 (-109722042123727) true).map Grid.toRows)
private def box11105_3_gram12_right : Option (Grid 12) := box11105_3_gram12_rightRows.map Grid.ofRows
private theorem box11105_3_gram12_right_eq : splitChild? row11105Orientation.signs box11105_3_gram12_run0 0 0 6 10 (-109722042123727) true = box11105_3_gram12_right := by decide +kernel

private def box11105_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram12_left.bind (run row11105Orientation.signs 18 0xa67376ba63ba63a9a6b7a3b763b7b3a7a96476ba93bab3a9a6b7a3b793b5b39595a4a964))).map Grid.toRows)
private def box11105_3_gram13_run0 : Option (Grid 12) := box11105_3_gram13_run0Rows.map Grid.ofRows
private theorem box11105_3_gram13_run0_eq : (box11105_3_gram12_left.bind (run row11105Orientation.signs 18 0xa67376ba63ba63a9a6b7a3b763b7b3a7a96476ba93bab3a9a6b7a3b793b5b39595a4a964)) = box11105_3_gram13_run0 := by decide +kernel

private theorem box11105_3_gram13_run : box11105_3_gram12_left.bind (run row11105Orientation.signs 18 0xa67376ba63ba63a9a6b7a3b763b7b3a7a96476ba93bab3a9a6b7a3b793b5b39595a4a964) = box11105_3_gram13_run0 :=
  box11105_3_gram13_run0_eq

def box11105_3_gram13 : Tree 12 := .close 18 0xa67376ba63ba63a9a6b7a3b763b7b3a7a96476ba93bab3a9a6b7a3b793b5b39595a4a964
private theorem box11105_3_gram13_checked : box11105_3_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box11105_3_gram13_run (by decide +kernel)

private def box11105_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_3_gram12_right.bind (run row11105Orientation.signs 15 0xa7b676949783876176baa674815274bab4a693b5b39595a451a4a964a164))).map Grid.toRows)
private def box11105_3_gram14_run0 : Option (Grid 12) := box11105_3_gram14_run0Rows.map Grid.ofRows
private theorem box11105_3_gram14_run0_eq : (box11105_3_gram12_right.bind (run row11105Orientation.signs 15 0xa7b676949783876176baa674815274bab4a693b5b39595a451a4a964a164)) = box11105_3_gram14_run0 := by decide +kernel

private theorem box11105_3_gram14_run : box11105_3_gram12_right.bind (run row11105Orientation.signs 15 0xa7b676949783876176baa674815274bab4a693b5b39595a451a4a964a164) = box11105_3_gram14_run0 :=
  box11105_3_gram14_run0_eq

def box11105_3_gram14 : Tree 12 := .close 15 0xa7b676949783876176baa674815274bab4a693b5b39595a451a4a964a164
private theorem box11105_3_gram14_checked : box11105_3_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box11105_3_gram14_run (by decide +kernel)

def box11105_3_gram12 : Tree 12 := .split 25 0x76baa6b776baa6b72130321076baa6b72130321076baa6b776baa6b7549693b58694216484526542534276ba42a595a48254 6 10 (-109722042123727) box11105_3_gram13 box11105_3_gram14
private theorem box11105_3_gram12_checked : box11105_3_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11105_3_gram12_run box11105_3_gram12_left_eq box11105_3_gram12_right_eq box11105_3_gram13_checked box11105_3_gram14_checked

def box11105_3_gram0 : Tree 12 := .split 9 0xb3a72140a3b7b3a7a3b7b3a797a472a4a674 4 5 (113378073571005) box11105_3_gram1 box11105_3_gram12
private theorem box11105_3_gram0_checked : box11105_3_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_3_start = true :=
  Tree.checkToFrom_split_eq box11105_3_gram0_run box11105_3_gram0_left_eq box11105_3_gram0_right_eq box11105_3_gram1_checked box11105_3_gram12_checked

def box11105_3 : CoherenceTree 12 := .box box11105_3_gram0

theorem box11105_3_checked : box11105_3.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11105_3_gram0)
    box11105_3_start_eq box11105_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
