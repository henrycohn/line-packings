module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11105_4_start : Option (Grid 12) := box11105_4_startRows.map Grid.ofRows
private theorem box11105_4_start_eq : (some (angleStart row11105Pattern row11105Cuts (205265626766245, 205635062673177))) = box11105_4_start := by decide +kernel

private def box11105_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_start.bind (run row11105Orientation.signs 10 0xb3a7a3b7b3a7a3b7b3a797baa3b797a472a4a674))).map Grid.toRows)
private def box11105_4_gram0_run0 : Option (Grid 12) := box11105_4_gram0_run0Rows.map Grid.ofRows
private theorem box11105_4_gram0_run0_eq : (box11105_4_start.bind (run row11105Orientation.signs 10 0xb3a7a3b7b3a7a3b7b3a797baa3b797a472a4a674)) = box11105_4_gram0_run0 := by decide +kernel

private theorem box11105_4_gram0_run : box11105_4_start.bind (run row11105Orientation.signs 10 0xb3a7a3b7b3a7a3b7b3a797baa3b797a472a4a674) = box11105_4_gram0_run0 :=
  box11105_4_gram0_run0_eq

private def box11105_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram0_run0 0 0 4 5 (114066519206825) false).map Grid.toRows)
private def box11105_4_gram0_left : Option (Grid 12) := box11105_4_gram0_leftRows.map Grid.ofRows
private theorem box11105_4_gram0_left_eq : splitChild? row11105Orientation.signs box11105_4_gram0_run0 0 0 4 5 (114066519206825) false = box11105_4_gram0_left := by decide +kernel

private def box11105_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram0_run0 0 0 4 5 (114066519206825) true).map Grid.toRows)
private def box11105_4_gram0_right : Option (Grid 12) := box11105_4_gram0_rightRows.map Grid.ofRows
private theorem box11105_4_gram0_right_eq : splitChild? row11105Orientation.signs box11105_4_gram0_run0 0 0 4 5 (114066519206825) true = box11105_4_gram0_right := by decide +kernel

private def box11105_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_4_gram1_run0 : Option (Grid 12) := box11105_4_gram1_run0Rows.map Grid.ofRows
private theorem box11105_4_gram1_run0_eq : (box11105_4_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_4_gram1_run0 := by decide +kernel

private theorem box11105_4_gram1_run : box11105_4_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_4_gram1_run0 :=
  box11105_4_gram1_run0_eq

private def box11105_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram1_run0 0 0 6 10 (-110671564710929) false).map Grid.toRows)
private def box11105_4_gram1_left : Option (Grid 12) := box11105_4_gram1_leftRows.map Grid.ofRows
private theorem box11105_4_gram1_left_eq : splitChild? row11105Orientation.signs box11105_4_gram1_run0 0 0 6 10 (-110671564710929) false = box11105_4_gram1_left := by decide +kernel

private def box11105_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram1_run0 0 0 6 10 (-110671564710929) true).map Grid.toRows)
private def box11105_4_gram1_right : Option (Grid 12) := box11105_4_gram1_rightRows.map Grid.ofRows
private theorem box11105_4_gram1_right_eq : splitChild? row11105Orientation.signs box11105_4_gram1_run0 0 0 6 10 (-110671564710929) true = box11105_4_gram1_right := by decide +kernel

private def box11105_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_4_gram2_run0 : Option (Grid 12) := box11105_4_gram2_run0Rows.map Grid.ofRows
private theorem box11105_4_gram2_run0_eq : (box11105_4_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_4_gram2_run0 := by decide +kernel

private theorem box11105_4_gram2_run : box11105_4_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_4_gram2_run0 :=
  box11105_4_gram2_run0_eq

def box11105_4_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_4_gram2_checked : box11105_4_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_4_gram2_run (by decide +kernel)

private def box11105_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6))).map Grid.toRows)
private def box11105_4_gram3_run0 : Option (Grid 12) := box11105_4_gram3_run0Rows.map Grid.ofRows
private theorem box11105_4_gram3_run0_eq : (box11105_4_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6)) = box11105_4_gram3_run0 := by decide +kernel

private theorem box11105_4_gram3_run : box11105_4_gram1_right.bind (run row11105Orientation.signs 1 0xb4a6) = box11105_4_gram3_run0 :=
  box11105_4_gram3_run0_eq

private def box11105_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram3_run0 0 0 4 5 (68282247473649) false).map Grid.toRows)
private def box11105_4_gram3_left : Option (Grid 12) := box11105_4_gram3_leftRows.map Grid.ofRows
private theorem box11105_4_gram3_left_eq : splitChild? row11105Orientation.signs box11105_4_gram3_run0 0 0 4 5 (68282247473649) false = box11105_4_gram3_left := by decide +kernel

private def box11105_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram3_run0 0 0 4 5 (68282247473649) true).map Grid.toRows)
private def box11105_4_gram3_right : Option (Grid 12) := box11105_4_gram3_rightRows.map Grid.ofRows
private theorem box11105_4_gram3_right_eq : splitChild? row11105Orientation.signs box11105_4_gram3_run0 0 0 4 5 (68282247473649) true = box11105_4_gram3_right := by decide +kernel

private def box11105_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram3_left.bind (run row11105Orientation.signs 11 0x2130321021303210213032102174725472b675a4b254))).map Grid.toRows)
private def box11105_4_gram4_run0 : Option (Grid 12) := box11105_4_gram4_run0Rows.map Grid.ofRows
private theorem box11105_4_gram4_run0_eq : (box11105_4_gram3_left.bind (run row11105Orientation.signs 11 0x2130321021303210213032102174725472b675a4b254)) = box11105_4_gram4_run0 := by decide +kernel

private theorem box11105_4_gram4_run : box11105_4_gram3_left.bind (run row11105Orientation.signs 11 0x2130321021303210213032102174725472b675a4b254) = box11105_4_gram4_run0 :=
  box11105_4_gram4_run0_eq

private def box11105_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram4_run0 0 0 6 10 (-79527447398960) false).map Grid.toRows)
private def box11105_4_gram4_left : Option (Grid 12) := box11105_4_gram4_leftRows.map Grid.ofRows
private theorem box11105_4_gram4_left_eq : splitChild? row11105Orientation.signs box11105_4_gram4_run0 0 0 6 10 (-79527447398960) false = box11105_4_gram4_left := by decide +kernel

private def box11105_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram4_run0 0 0 6 10 (-79527447398960) true).map Grid.toRows)
private def box11105_4_gram4_right : Option (Grid 12) := box11105_4_gram4_rightRows.map Grid.ofRows
private theorem box11105_4_gram4_right_eq : splitChild? row11105Orientation.signs box11105_4_gram4_run0 0 0 6 10 (-79527447398960) true = box11105_4_gram4_right := by decide +kernel

private def box11105_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram4_left.bind (run row11105Orientation.signs 25 0x63212130321063baa3b7b3a7b3a6a37621766374617463724372713272617241432121303210217672a4617476ba74bab4a6))).map Grid.toRows)
private def box11105_4_gram5_run0 : Option (Grid 12) := box11105_4_gram5_run0Rows.map Grid.ofRows
private theorem box11105_4_gram5_run0_eq : (box11105_4_gram4_left.bind (run row11105Orientation.signs 25 0x63212130321063baa3b7b3a7b3a6a37621766374617463724372713272617241432121303210217672a4617476ba74bab4a6)) = box11105_4_gram5_run0 := by decide +kernel

private theorem box11105_4_gram5_run : box11105_4_gram4_left.bind (run row11105Orientation.signs 25 0x63212130321063baa3b7b3a7b3a6a37621766374617463724372713272617241432121303210217672a4617476ba74bab4a6) = box11105_4_gram5_run0 :=
  box11105_4_gram5_run0_eq

def box11105_4_gram5 : Tree 12 := .close 25 0x63212130321063baa3b7b3a7b3a6a37621766374617463724372713272617241432121303210217672a4617476ba74bab4a6
private theorem box11105_4_gram5_checked : box11105_4_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11105_4_gram5_run (by decide +kernel)

private def box11105_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram4_right.bind (run row11105Orientation.signs 21 0x7143437271427432432121303210427621766174725475427132726172412130321074bab4a6217676a4))).map Grid.toRows)
private def box11105_4_gram6_run0 : Option (Grid 12) := box11105_4_gram6_run0Rows.map Grid.ofRows
private theorem box11105_4_gram6_run0_eq : (box11105_4_gram4_right.bind (run row11105Orientation.signs 21 0x7143437271427432432121303210427621766174725475427132726172412130321074bab4a6217676a4)) = box11105_4_gram6_run0 := by decide +kernel

private theorem box11105_4_gram6_run : box11105_4_gram4_right.bind (run row11105Orientation.signs 21 0x7143437271427432432121303210427621766174725475427132726172412130321074bab4a6217676a4) = box11105_4_gram6_run0 :=
  box11105_4_gram6_run0_eq

def box11105_4_gram6 : Tree 12 := .close 21 0x7143437271427432432121303210427621766174725475427132726172412130321074bab4a6217676a4
private theorem box11105_4_gram6_checked : box11105_4_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11105_4_gram6_run (by decide +kernel)

def box11105_4_gram4 : Tree 12 := .split 11 0x2130321021303210213032102174725472b675a4b254 6 10 (-79527447398960) box11105_4_gram5 box11105_4_gram6
private theorem box11105_4_gram4_checked : box11105_4_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_4_gram4_run box11105_4_gram4_left_eq box11105_4_gram4_right_eq box11105_4_gram5_checked box11105_4_gram6_checked

private def box11105_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram3_right.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_4_gram7_run0 : Option (Grid 12) := box11105_4_gram7_run0Rows.map Grid.ofRows
private theorem box11105_4_gram7_run0_eq : (box11105_4_gram3_right.bind (run row11105Orientation.signs 1 0xa254)) = box11105_4_gram7_run0 := by decide +kernel

private theorem box11105_4_gram7_run : box11105_4_gram3_right.bind (run row11105Orientation.signs 1 0xa254) = box11105_4_gram7_run0 :=
  box11105_4_gram7_run0_eq

private def box11105_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram7_run0 0 0 6 10 (-79527447398960) false).map Grid.toRows)
private def box11105_4_gram7_left : Option (Grid 12) := box11105_4_gram7_leftRows.map Grid.ofRows
private theorem box11105_4_gram7_left_eq : splitChild? row11105Orientation.signs box11105_4_gram7_run0 0 0 6 10 (-79527447398960) false = box11105_4_gram7_left := by decide +kernel

private def box11105_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram7_run0 0 0 6 10 (-79527447398960) true).map Grid.toRows)
private def box11105_4_gram7_right : Option (Grid 12) := box11105_4_gram7_rightRows.map Grid.ofRows
private theorem box11105_4_gram7_right_eq : splitChild? row11105Orientation.signs box11105_4_gram7_run0 0 0 6 10 (-79527447398960) true = box11105_4_gram7_right := by decide +kernel

private def box11105_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram7_left.bind (run row11105Orientation.signs 9 0x72a6a176617497ba76ba74ba84a9b4a6a964))).map Grid.toRows)
private def box11105_4_gram8_run0 : Option (Grid 12) := box11105_4_gram8_run0Rows.map Grid.ofRows
private theorem box11105_4_gram8_run0_eq : (box11105_4_gram7_left.bind (run row11105Orientation.signs 9 0x72a6a176617497ba76ba74ba84a9b4a6a964)) = box11105_4_gram8_run0 := by decide +kernel

private theorem box11105_4_gram8_run : box11105_4_gram7_left.bind (run row11105Orientation.signs 9 0x72a6a176617497ba76ba74ba84a9b4a6a964) = box11105_4_gram8_run0 :=
  box11105_4_gram8_run0_eq

private def box11105_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram8_run0 0 0 4 5 (91174383340237) false).map Grid.toRows)
private def box11105_4_gram8_left : Option (Grid 12) := box11105_4_gram8_leftRows.map Grid.ofRows
private theorem box11105_4_gram8_left_eq : splitChild? row11105Orientation.signs box11105_4_gram8_run0 0 0 4 5 (91174383340237) false = box11105_4_gram8_left := by decide +kernel

private def box11105_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram8_run0 0 0 4 5 (91174383340237) true).map Grid.toRows)
private def box11105_4_gram8_right : Option (Grid 12) := box11105_4_gram8_rightRows.map Grid.ofRows
private theorem box11105_4_gram8_right_eq : splitChild? row11105Orientation.signs box11105_4_gram8_run0 0 0 4 5 (91174383340237) true = box11105_4_gram8_right := by decide +kernel

private def box11105_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram8_left.bind (run row11105Orientation.signs 19 0x9783874093bab3a7a37270327261402121303210217672542130321072b675a421a4b254a254))).map Grid.toRows)
private def box11105_4_gram9_run0 : Option (Grid 12) := box11105_4_gram9_run0Rows.map Grid.ofRows
private theorem box11105_4_gram9_run0_eq : (box11105_4_gram8_left.bind (run row11105Orientation.signs 19 0x9783874093bab3a7a37270327261402121303210217672542130321072b675a421a4b254a254)) = box11105_4_gram9_run0 := by decide +kernel

private theorem box11105_4_gram9_run : box11105_4_gram8_left.bind (run row11105Orientation.signs 19 0x9783874093bab3a7a37270327261402121303210217672542130321072b675a421a4b254a254) = box11105_4_gram9_run0 :=
  box11105_4_gram9_run0_eq

def box11105_4_gram9 : Tree 12 := .close 19 0x9783874093bab3a7a37270327261402121303210217672542130321072b675a421a4b254a254
private theorem box11105_4_gram9_checked : box11105_4_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box11105_4_gram9_run (by decide +kernel)

private def box11105_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram8_right.bind (run row11105Orientation.signs 16 0x9783876193baa3b7b395815253412130321095a451a421a48694a25482548452))).map Grid.toRows)
private def box11105_4_gram10_run0 : Option (Grid 12) := box11105_4_gram10_run0Rows.map Grid.ofRows
private theorem box11105_4_gram10_run0_eq : (box11105_4_gram8_right.bind (run row11105Orientation.signs 16 0x9783876193baa3b7b395815253412130321095a451a421a48694a25482548452)) = box11105_4_gram10_run0 := by decide +kernel

private theorem box11105_4_gram10_run : box11105_4_gram8_right.bind (run row11105Orientation.signs 16 0x9783876193baa3b7b395815253412130321095a451a421a48694a25482548452) = box11105_4_gram10_run0 :=
  box11105_4_gram10_run0_eq

def box11105_4_gram10 : Tree 12 := .close 16 0x9783876193baa3b7b395815253412130321095a451a421a48694a25482548452
private theorem box11105_4_gram10_checked : box11105_4_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box11105_4_gram10_run (by decide +kernel)

def box11105_4_gram8 : Tree 12 := .split 9 0x72a6a176617497ba76ba74ba84a9b4a6a964 4 5 (91174383340237) box11105_4_gram9 box11105_4_gram10
private theorem box11105_4_gram8_checked : box11105_4_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box11105_4_gram8_run box11105_4_gram8_left_eq box11105_4_gram8_right_eq box11105_4_gram9_checked box11105_4_gram10_checked

private def box11105_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram7_right.bind (run row11105Orientation.signs 32 0xba979783876193b5869453212130321095a7b3a78496978386718761a3612130321097ba63b7b3a7217693b581b572a595a475a4b1a451a48694a1746174a964a36153412130321076ba74bab8a963b7b3a7b4a6a8968496217651a4a674a174a964b85486718761a3612130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174b85474bab8a963b7b4a676a4a964a164))).map Grid.toRows)
private def box11105_4_gram11_run0 : Option (Grid 12) := box11105_4_gram11_run0Rows.map Grid.ofRows
private theorem box11105_4_gram11_run0_eq : (box11105_4_gram7_right.bind (run row11105Orientation.signs 32 0xba979783876193b5869453212130321095a7b3a78496978386718761a3612130321097ba63b7b3a7217693b581b572a595a475a4b1a451a48694a1746174a964a36153412130321076ba74bab8a963b7b3a7b4a6a8968496217651a4a674a174a964b85486718761a3612130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174b85474bab8a963b7b4a676a4a964a164)) = box11105_4_gram11_run0 := by decide +kernel

private def box11105_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram11_run0.bind (run row11105Orientation.signs 32 0xba979783876193b5869453212130321095a7b3a78496978386718761a3612130321097ba63b7b3a7217693b581b572a595a475a4b1a451a48694a1746174a964a36153412130321076ba74bab8a963b7b3a7b4a6a896))).map Grid.toRows)
private def box11105_4_gram11_run32 : Option (Grid 12) := box11105_4_gram11_run32Rows.map Grid.ofRows
private theorem box11105_4_gram11_run32_eq : (box11105_4_gram11_run0.bind (run row11105Orientation.signs 32 0xba979783876193b5869453212130321095a7b3a78496978386718761a3612130321097ba63b7b3a7217693b581b572a595a475a4b1a451a48694a1746174a964a36153412130321076ba74bab8a963b7b3a7b4a6a896)) = box11105_4_gram11_run32 := by decide +kernel

private def box11105_4_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram11_run32.bind (run row11105Orientation.signs 11 0xba979783876193b5869453212130321095a7b3a78496))).map Grid.toRows)
private def box11105_4_gram11_run64 : Option (Grid 12) := box11105_4_gram11_run64Rows.map Grid.ofRows
private theorem box11105_4_gram11_run64_eq : (box11105_4_gram11_run32.bind (run row11105Orientation.signs 11 0xba979783876193b5869453212130321095a7b3a78496)) = box11105_4_gram11_run64 := by decide +kernel

private theorem box11105_4_gram11_run : box11105_4_gram7_right.bind (run row11105Orientation.signs 75 0xba979783876193b5869453212130321095a7b3a78496978386718761a3612130321097ba63b7b3a7217693b581b572a595a475a4b1a451a48694a1746174a964a36153412130321076ba74bab8a963b7b3a7b4a6a8968496217651a4a674a174a964b85486718761a3612130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174b85474bab8a963b7b4a676a4a964a164) = box11105_4_gram11_run64 :=
  run_from_eq row11105Orientation.signs 32 43 0xba979783876193b5869453212130321095a7b3a78496978386718761a3612130321097ba63b7b3a7217693b581b572a595a475a4b1a451a48694a1746174a964a36153412130321076ba74bab8a963b7b3a7b4a6a8968496217651a4a674a174a964b85486718761a3612130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174b85474bab8a963b7b4a676a4a964a164 box11105_4_gram11_run0_eq (run_from_eq row11105Orientation.signs 32 11 0xba979783876193b5869453212130321095a7b3a78496978386718761a3612130321097ba63b7b3a7217693b581b572a595a475a4b1a451a48694a1746174a964a36153412130321076ba74bab8a963b7b3a7b4a6a896 box11105_4_gram11_run32_eq (box11105_4_gram11_run64_eq))

def box11105_4_gram11 : Tree 12 := .close 75 0xba979783876193b5869453212130321095a7b3a78496978386718761a3612130321097ba63b7b3a7217693b581b572a595a475a4b1a451a48694a1746174a964a36153412130321076ba74bab8a963b7b3a7b4a6a8968496217651a4a674a174a964b85486718761a3612130321076ba74bab4a6217681b572a575a4b1a451a4a674a1746174b85474bab8a963b7b4a676a4a964a164
private theorem box11105_4_gram11_checked : box11105_4_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box11105_4_gram11_run (by decide +kernel)

def box11105_4_gram7 : Tree 12 := .split 1 0xa254 6 10 (-79527447398960) box11105_4_gram8 box11105_4_gram11
private theorem box11105_4_gram7_checked : box11105_4_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_4_gram7_run box11105_4_gram7_left_eq box11105_4_gram7_right_eq box11105_4_gram8_checked box11105_4_gram11_checked

def box11105_4_gram3 : Tree 12 := .split 1 0xb4a6 4 5 (68282247473649) box11105_4_gram4 box11105_4_gram7
private theorem box11105_4_gram3_checked : box11105_4_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_4_gram3_run box11105_4_gram3_left_eq box11105_4_gram3_right_eq box11105_4_gram4_checked box11105_4_gram7_checked

def box11105_4_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-110671564710929) box11105_4_gram2 box11105_4_gram3
private theorem box11105_4_gram1_checked : box11105_4_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_4_gram1_run box11105_4_gram1_left_eq box11105_4_gram1_right_eq box11105_4_gram2_checked box11105_4_gram3_checked

private def box11105_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram0_right.bind (run row11105Orientation.signs 32 0xa6b776baa6b79783874272412130321076baa6b72130321076baa6b72130321076baa6b72130321076baa6b72130549693b572a4869472642164845265425342328076ba42a595a48254))).map Grid.toRows)
private def box11105_4_gram12_run0 : Option (Grid 12) := box11105_4_gram12_run0Rows.map Grid.ofRows
private theorem box11105_4_gram12_run0_eq : (box11105_4_gram0_right.bind (run row11105Orientation.signs 32 0xa6b776baa6b79783874272412130321076baa6b72130321076baa6b72130321076baa6b72130321076baa6b72130549693b572a4869472642164845265425342328076ba42a595a48254)) = box11105_4_gram12_run0 := by decide +kernel

private def box11105_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram12_run0.bind (run row11105Orientation.signs 5 0xa6b776baa6b797838742))).map Grid.toRows)
private def box11105_4_gram12_run32 : Option (Grid 12) := box11105_4_gram12_run32Rows.map Grid.ofRows
private theorem box11105_4_gram12_run32_eq : (box11105_4_gram12_run0.bind (run row11105Orientation.signs 5 0xa6b776baa6b797838742)) = box11105_4_gram12_run32 := by decide +kernel

private theorem box11105_4_gram12_run : box11105_4_gram0_right.bind (run row11105Orientation.signs 37 0xa6b776baa6b79783874272412130321076baa6b72130321076baa6b72130321076baa6b72130321076baa6b72130549693b572a4869472642164845265425342328076ba42a595a48254) = box11105_4_gram12_run32 :=
  run_from_eq row11105Orientation.signs 32 5 0xa6b776baa6b79783874272412130321076baa6b72130321076baa6b72130321076baa6b72130321076baa6b72130549693b572a4869472642164845265425342328076ba42a595a48254 box11105_4_gram12_run0_eq (box11105_4_gram12_run32_eq)

private def box11105_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram12_run32 0 0 6 10 (-110671564710929) false).map Grid.toRows)
private def box11105_4_gram12_left : Option (Grid 12) := box11105_4_gram12_leftRows.map Grid.ofRows
private theorem box11105_4_gram12_left_eq : splitChild? row11105Orientation.signs box11105_4_gram12_run32 0 0 6 10 (-110671564710929) false = box11105_4_gram12_left := by decide +kernel

private def box11105_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_4_gram12_run32 0 0 6 10 (-110671564710929) true).map Grid.toRows)
private def box11105_4_gram12_right : Option (Grid 12) := box11105_4_gram12_rightRows.map Grid.ofRows
private theorem box11105_4_gram12_right_eq : splitChild? row11105Orientation.signs box11105_4_gram12_run32 0 0 6 10 (-110671564710929) true = box11105_4_gram12_right := by decide +kernel

private def box11105_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram12_left.bind (run row11105Orientation.signs 19 0x74b6b4a6b4967496a69476949783874276ba93bab4a9a9b7a3b7b9a772a5b39595a4a964a264))).map Grid.toRows)
private def box11105_4_gram13_run0 : Option (Grid 12) := box11105_4_gram13_run0Rows.map Grid.ofRows
private theorem box11105_4_gram13_run0_eq : (box11105_4_gram12_left.bind (run row11105Orientation.signs 19 0x74b6b4a6b4967496a69476949783874276ba93bab4a9a9b7a3b7b9a772a5b39595a4a964a264)) = box11105_4_gram13_run0 := by decide +kernel

private theorem box11105_4_gram13_run : box11105_4_gram12_left.bind (run row11105Orientation.signs 19 0x74b6b4a6b4967496a69476949783874276ba93bab4a9a9b7a3b7b9a772a5b39595a4a964a264) = box11105_4_gram13_run0 :=
  box11105_4_gram13_run0_eq

def box11105_4_gram13 : Tree 12 := .close 19 0x74b6b4a6b4967496a69476949783874276ba93bab4a9a9b7a3b7b9a772a5b39595a4a964a264
private theorem box11105_4_gram13_checked : box11105_4_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box11105_4_gram13_run (by decide +kernel)

private def box11105_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_4_gram12_right.bind (run row11105Orientation.signs 25 0x947676a4a69476949783876176ba74ba93baa6b9a9b7a3b7b9a7b3a7b4a69783815297baa3b793b5b39595a451a4a964a164))).map Grid.toRows)
private def box11105_4_gram14_run0 : Option (Grid 12) := box11105_4_gram14_run0Rows.map Grid.ofRows
private theorem box11105_4_gram14_run0_eq : (box11105_4_gram12_right.bind (run row11105Orientation.signs 25 0x947676a4a69476949783876176ba74ba93baa6b9a9b7a3b7b9a7b3a7b4a69783815297baa3b793b5b39595a451a4a964a164)) = box11105_4_gram14_run0 := by decide +kernel

private theorem box11105_4_gram14_run : box11105_4_gram12_right.bind (run row11105Orientation.signs 25 0x947676a4a69476949783876176ba74ba93baa6b9a9b7a3b7b9a7b3a7b4a69783815297baa3b793b5b39595a451a4a964a164) = box11105_4_gram14_run0 :=
  box11105_4_gram14_run0_eq

def box11105_4_gram14 : Tree 12 := .close 25 0x947676a4a69476949783876176ba74ba93baa6b9a9b7a3b7b9a7b3a7b4a69783815297baa3b793b5b39595a451a4a964a164
private theorem box11105_4_gram14_checked : box11105_4_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box11105_4_gram14_run (by decide +kernel)

def box11105_4_gram12 : Tree 12 := .split 37 0xa6b776baa6b79783874272412130321076baa6b72130321076baa6b72130321076baa6b72130321076baa6b72130549693b572a4869472642164845265425342328076ba42a595a48254 6 10 (-110671564710929) box11105_4_gram13 box11105_4_gram14
private theorem box11105_4_gram12_checked : box11105_4_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11105_4_gram12_run box11105_4_gram12_left_eq box11105_4_gram12_right_eq box11105_4_gram13_checked box11105_4_gram14_checked

def box11105_4_gram0 : Tree 12 := .split 10 0xb3a7a3b7b3a7a3b7b3a797baa3b797a472a4a674 4 5 (114066519206825) box11105_4_gram1 box11105_4_gram12
private theorem box11105_4_gram0_checked : box11105_4_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_4_start = true :=
  Tree.checkToFrom_split_eq box11105_4_gram0_run box11105_4_gram0_left_eq box11105_4_gram0_right_eq box11105_4_gram1_checked box11105_4_gram12_checked

def box11105_4 : CoherenceTree 12 := .box box11105_4_gram0

theorem box11105_4_checked : box11105_4.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11105_4_gram0)
    box11105_4_start_eq box11105_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
