module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30308_2_start : Option (Grid 12) := box30308_2_startRows.map Grid.ofRows
private theorem box30308_2_start_eq : (some (angleStart row30308Pattern row30308Cuts (204526754952379, 204896190859312))) = box30308_2_start := by decide +kernel

private def box30308_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_start.bind (run row30308Orientation.signs 3 0xb19491a46572))).map Grid.toRows)
private def box30308_2_gram0_run0 : Option (Grid 12) := box30308_2_gram0_run0Rows.map Grid.ofRows
private theorem box30308_2_gram0_run0_eq : (box30308_2_start.bind (run row30308Orientation.signs 3 0xb19491a46572)) = box30308_2_gram0_run0 := by decide +kernel

private theorem box30308_2_gram0_run : box30308_2_start.bind (run row30308Orientation.signs 3 0xb19491a46572) = box30308_2_gram0_run0 :=
  box30308_2_gram0_run0_eq

private def box30308_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram0_run0 0 0 7 11 (110324860391599) false).map Grid.toRows)
private def box30308_2_gram0_left : Option (Grid 12) := box30308_2_gram0_leftRows.map Grid.ofRows
private theorem box30308_2_gram0_left_eq : splitChild? row30308Orientation.signs box30308_2_gram0_run0 0 0 7 11 (110324860391599) false = box30308_2_gram0_left := by decide +kernel

private def box30308_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram0_run0 0 0 7 11 (110324860391599) true).map Grid.toRows)
private def box30308_2_gram0_right : Option (Grid 12) := box30308_2_gram0_rightRows.map Grid.ofRows
private theorem box30308_2_gram0_right_eq : splitChild? row30308Orientation.signs box30308_2_gram0_run0 0 0 7 11 (110324860391599) true = box30308_2_gram0_right := by decide +kernel

private def box30308_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram0_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_2_gram1_run0 : Option (Grid 12) := box30308_2_gram1_run0Rows.map Grid.ofRows
private theorem box30308_2_gram1_run0_eq : (box30308_2_gram0_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_2_gram1_run0 := by decide +kernel

private theorem box30308_2_gram1_run : box30308_2_gram0_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_2_gram1_run0 :=
  box30308_2_gram1_run0_eq

private def box30308_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram1_run0 0 0 10 11 (112690954108126) false).map Grid.toRows)
private def box30308_2_gram1_left : Option (Grid 12) := box30308_2_gram1_leftRows.map Grid.ofRows
private theorem box30308_2_gram1_left_eq : splitChild? row30308Orientation.signs box30308_2_gram1_run0 0 0 10 11 (112690954108126) false = box30308_2_gram1_left := by decide +kernel

private def box30308_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram1_run0 0 0 10 11 (112690954108126) true).map Grid.toRows)
private def box30308_2_gram1_right : Option (Grid 12) := box30308_2_gram1_rightRows.map Grid.ofRows
private theorem box30308_2_gram1_right_eq : splitChild? row30308Orientation.signs box30308_2_gram1_run0 0 0 10 11 (112690954108126) true = box30308_2_gram1_right := by decide +kernel

private def box30308_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram1_left.bind (run row30308Orientation.signs 14 0x425331bab1a9a3b4b1a4b194548386ba43ba43b9b4a9a3b8b4a8b1a8))).map Grid.toRows)
private def box30308_2_gram2_run0 : Option (Grid 12) := box30308_2_gram2_run0Rows.map Grid.ofRows
private theorem box30308_2_gram2_run0_eq : (box30308_2_gram1_left.bind (run row30308Orientation.signs 14 0x425331bab1a9a3b4b1a4b194548386ba43ba43b9b4a9a3b8b4a8b1a8)) = box30308_2_gram2_run0 := by decide +kernel

private theorem box30308_2_gram2_run : box30308_2_gram1_left.bind (run row30308Orientation.signs 14 0x425331bab1a9a3b4b1a4b194548386ba43ba43b9b4a9a3b8b4a8b1a8) = box30308_2_gram2_run0 :=
  box30308_2_gram2_run0_eq

private def box30308_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram2_run0 0 0 7 11 (63039195157742) false).map Grid.toRows)
private def box30308_2_gram2_left : Option (Grid 12) := box30308_2_gram2_leftRows.map Grid.ofRows
private theorem box30308_2_gram2_left_eq : splitChild? row30308Orientation.signs box30308_2_gram2_run0 0 0 7 11 (63039195157742) false = box30308_2_gram2_left := by decide +kernel

private def box30308_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram2_run0 0 0 7 11 (63039195157742) true).map Grid.toRows)
private def box30308_2_gram2_right : Option (Grid 12) := box30308_2_gram2_rightRows.map Grid.ofRows
private theorem box30308_2_gram2_right_eq : splitChild? row30308Orientation.signs box30308_2_gram2_run0 0 0 7 11 (63039195157742) true = box30308_2_gram2_right := by decide +kernel

private def box30308_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram2_left.bind (run row30308Orientation.signs 9 0xb32121303120321031ba21baa3b732b7b276))).map Grid.toRows)
private def box30308_2_gram3_run0 : Option (Grid 12) := box30308_2_gram3_run0Rows.map Grid.ofRows
private theorem box30308_2_gram3_run0_eq : (box30308_2_gram2_left.bind (run row30308Orientation.signs 9 0xb32121303120321031ba21baa3b732b7b276)) = box30308_2_gram3_run0 := by decide +kernel

private theorem box30308_2_gram3_run : box30308_2_gram2_left.bind (run row30308Orientation.signs 9 0xb32121303120321031ba21baa3b732b7b276) = box30308_2_gram3_run0 :=
  box30308_2_gram3_run0_eq

def box30308_2_gram3 : Tree 12 := .close 9 0xb32121303120321031ba21baa3b732b7b276
private theorem box30308_2_gram3_checked : box30308_2_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box30308_2_gram3_run (by decide +kernel)

private def box30308_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram2_right.bind (run row30308Orientation.signs 26 0xb4727462b7424251724121ba74b964b854b842b771b3ba935483b472b172425143ba21ba74b9a3b943b931a993b7b18571b3b573))).map Grid.toRows)
private def box30308_2_gram4_run0 : Option (Grid 12) := box30308_2_gram4_run0Rows.map Grid.ofRows
private theorem box30308_2_gram4_run0_eq : (box30308_2_gram2_right.bind (run row30308Orientation.signs 26 0xb4727462b7424251724121ba74b964b854b842b771b3ba935483b472b172425143ba21ba74b9a3b943b931a993b7b18571b3b573)) = box30308_2_gram4_run0 := by decide +kernel

private theorem box30308_2_gram4_run : box30308_2_gram2_right.bind (run row30308Orientation.signs 26 0xb4727462b7424251724121ba74b964b854b842b771b3ba935483b472b172425143ba21ba74b9a3b943b931a993b7b18571b3b573) = box30308_2_gram4_run0 :=
  box30308_2_gram4_run0_eq

def box30308_2_gram4 : Tree 12 := .close 26 0xb4727462b7424251724121ba74b964b854b842b771b3ba935483b472b172425143ba21ba74b9a3b943b931a993b7b18571b3b573
private theorem box30308_2_gram4_checked : box30308_2_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box30308_2_gram4_run (by decide +kernel)

def box30308_2_gram2 : Tree 12 := .split 14 0x425331bab1a9a3b4b1a4b194548386ba43ba43b9b4a9a3b8b4a8b1a8 7 11 (63039195157742) box30308_2_gram3 box30308_2_gram4
private theorem box30308_2_gram2_checked : box30308_2_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_2_gram2_run box30308_2_gram2_left_eq box30308_2_gram2_right_eq box30308_2_gram3_checked box30308_2_gram4_checked

private def box30308_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6))).map Grid.toRows)
private def box30308_2_gram5_run0 : Option (Grid 12) := box30308_2_gram5_run0Rows.map Grid.ofRows
private theorem box30308_2_gram5_run0_eq : (box30308_2_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6)) = box30308_2_gram5_run0 := by decide +kernel

private theorem box30308_2_gram5_run : box30308_2_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6) = box30308_2_gram5_run0 :=
  box30308_2_gram5_run0_eq

private def box30308_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram5_run0 0 0 7 11 (63039195157742) false).map Grid.toRows)
private def box30308_2_gram5_left : Option (Grid 12) := box30308_2_gram5_leftRows.map Grid.ofRows
private theorem box30308_2_gram5_left_eq : splitChild? row30308Orientation.signs box30308_2_gram5_run0 0 0 7 11 (63039195157742) false = box30308_2_gram5_left := by decide +kernel

private def box30308_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram5_run0 0 0 7 11 (63039195157742) true).map Grid.toRows)
private def box30308_2_gram5_right : Option (Grid 12) := box30308_2_gram5_rightRows.map Grid.ofRows
private theorem box30308_2_gram5_right_eq : splitChild? row30308Orientation.signs box30308_2_gram5_run0 0 0 7 11 (63039195157742) true = box30308_2_gram5_right := by decide +kernel

private def box30308_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram5_left.bind (run row30308Orientation.signs 10 0x7032327070323270927696b793b792b732b7b276))).map Grid.toRows)
private def box30308_2_gram6_run0 : Option (Grid 12) := box30308_2_gram6_run0Rows.map Grid.ofRows
private theorem box30308_2_gram6_run0_eq : (box30308_2_gram5_left.bind (run row30308Orientation.signs 10 0x7032327070323270927696b793b792b732b7b276)) = box30308_2_gram6_run0 := by decide +kernel

private theorem box30308_2_gram6_run : box30308_2_gram5_left.bind (run row30308Orientation.signs 10 0x7032327070323270927696b793b792b732b7b276) = box30308_2_gram6_run0 :=
  box30308_2_gram6_run0_eq

private def box30308_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram6_run0 0 0 10 11 (158793572483719) false).map Grid.toRows)
private def box30308_2_gram6_left : Option (Grid 12) := box30308_2_gram6_leftRows.map Grid.ofRows
private theorem box30308_2_gram6_left_eq : splitChild? row30308Orientation.signs box30308_2_gram6_run0 0 0 10 11 (158793572483719) false = box30308_2_gram6_left := by decide +kernel

private def box30308_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram6_run0 0 0 10 11 (158793572483719) true).map Grid.toRows)
private def box30308_2_gram6_right : Option (Grid 12) := box30308_2_gram6_rightRows.map Grid.ofRows
private theorem box30308_2_gram6_right_eq : splitChild? row30308Orientation.signs box30308_2_gram6_run0 0 0 10 11 (158793572483719) true = box30308_2_gram6_right := by decide +kernel

private def box30308_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram6_left.bind (run row30308Orientation.signs 5 0xb1a5b062b5a660723270))).map Grid.toRows)
private def box30308_2_gram7_run0 : Option (Grid 12) := box30308_2_gram7_run0Rows.map Grid.ofRows
private theorem box30308_2_gram7_run0_eq : (box30308_2_gram6_left.bind (run row30308Orientation.signs 5 0xb1a5b062b5a660723270)) = box30308_2_gram7_run0 := by decide +kernel

private theorem box30308_2_gram7_run : box30308_2_gram6_left.bind (run row30308Orientation.signs 5 0xb1a5b062b5a660723270) = box30308_2_gram7_run0 :=
  box30308_2_gram7_run0_eq

private def box30308_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram7_run0 0 0 7 11 (39396362540814) false).map Grid.toRows)
private def box30308_2_gram7_left : Option (Grid 12) := box30308_2_gram7_leftRows.map Grid.ofRows
private theorem box30308_2_gram7_left_eq : splitChild? row30308Orientation.signs box30308_2_gram7_run0 0 0 7 11 (39396362540814) false = box30308_2_gram7_left := by decide +kernel

private def box30308_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_2_gram7_run0 0 0 7 11 (39396362540814) true).map Grid.toRows)
private def box30308_2_gram7_right : Option (Grid 12) := box30308_2_gram7_rightRows.map Grid.ofRows
private theorem box30308_2_gram7_right_eq : splitChild? row30308Orientation.signs box30308_2_gram7_run0 0 0 7 11 (39396362540814) true = box30308_2_gram7_right := by decide +kernel

private def box30308_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram7_left.bind (run row30308Orientation.signs 12 0x31b22130b120312031a921a9a3b793b792b732b7b276b073))).map Grid.toRows)
private def box30308_2_gram8_run0 : Option (Grid 12) := box30308_2_gram8_run0Rows.map Grid.ofRows
private theorem box30308_2_gram8_run0_eq : (box30308_2_gram7_left.bind (run row30308Orientation.signs 12 0x31b22130b120312031a921a9a3b793b792b732b7b276b073)) = box30308_2_gram8_run0 := by decide +kernel

private theorem box30308_2_gram8_run : box30308_2_gram7_left.bind (run row30308Orientation.signs 12 0x31b22130b120312031a921a9a3b793b792b732b7b276b073) = box30308_2_gram8_run0 :=
  box30308_2_gram8_run0_eq

def box30308_2_gram8 : Tree 12 := .close 12 0x31b22130b120312031a921a9a3b793b792b732b7b276b073
private theorem box30308_2_gram8_checked : box30308_2_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box30308_2_gram8_run (by decide +kernel)

private def box30308_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram7_right.bind (run row30308Orientation.signs 6 0x107371b231b2213031a993b7))).map Grid.toRows)
private def box30308_2_gram9_run0 : Option (Grid 12) := box30308_2_gram9_run0Rows.map Grid.ofRows
private theorem box30308_2_gram9_run0_eq : (box30308_2_gram7_right.bind (run row30308Orientation.signs 6 0x107371b231b2213031a993b7)) = box30308_2_gram9_run0 := by decide +kernel

private theorem box30308_2_gram9_run : box30308_2_gram7_right.bind (run row30308Orientation.signs 6 0x107371b231b2213031a993b7) = box30308_2_gram9_run0 :=
  box30308_2_gram9_run0_eq

def box30308_2_gram9 : Tree 12 := .close 6 0x107371b231b2213031a993b7
private theorem box30308_2_gram9_checked : box30308_2_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box30308_2_gram9_run (by decide +kernel)

def box30308_2_gram7 : Tree 12 := .split 5 0xb1a5b062b5a660723270 7 11 (39396362540814) box30308_2_gram8 box30308_2_gram9
private theorem box30308_2_gram7_checked : box30308_2_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box30308_2_gram7_run box30308_2_gram7_left_eq box30308_2_gram7_right_eq box30308_2_gram8_checked box30308_2_gram9_checked

private def box30308_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram6_right.bind (run row30308Orientation.signs 32 0xb132325121303120321031a991a4b18421b391a3b183815393a1a391a93121303120321031a953a7b18421b3b183815393a1a3912130312031a921b393a1a39121303120b4a9b1a931a921a9a3b7a2b6))).map Grid.toRows)
private def box30308_2_gram10_run0 : Option (Grid 12) := box30308_2_gram10_run0Rows.map Grid.ofRows
private theorem box30308_2_gram10_run0_eq : (box30308_2_gram6_right.bind (run row30308Orientation.signs 32 0xb132325121303120321031a991a4b18421b391a3b183815393a1a391a93121303120321031a953a7b18421b3b183815393a1a3912130312031a921b393a1a39121303120b4a9b1a931a921a9a3b7a2b6)) = box30308_2_gram10_run0 := by decide +kernel

private def box30308_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram10_run0.bind (run row30308Orientation.signs 8 0xb132325121303120321031a991a4b184))).map Grid.toRows)
private def box30308_2_gram10_run32 : Option (Grid 12) := box30308_2_gram10_run32Rows.map Grid.ofRows
private theorem box30308_2_gram10_run32_eq : (box30308_2_gram10_run0.bind (run row30308Orientation.signs 8 0xb132325121303120321031a991a4b184)) = box30308_2_gram10_run32 := by decide +kernel

private theorem box30308_2_gram10_run : box30308_2_gram6_right.bind (run row30308Orientation.signs 40 0xb132325121303120321031a991a4b18421b391a3b183815393a1a391a93121303120321031a953a7b18421b3b183815393a1a3912130312031a921b393a1a39121303120b4a9b1a931a921a9a3b7a2b6) = box30308_2_gram10_run32 :=
  run_from_eq row30308Orientation.signs 32 8 0xb132325121303120321031a991a4b18421b391a3b183815393a1a391a93121303120321031a953a7b18421b3b183815393a1a3912130312031a921b393a1a39121303120b4a9b1a931a921a9a3b7a2b6 box30308_2_gram10_run0_eq (box30308_2_gram10_run32_eq)

def box30308_2_gram10 : Tree 12 := .close 40 0xb132325121303120321031a991a4b18421b391a3b183815393a1a391a93121303120321031a953a7b18421b3b183815393a1a3912130312031a921b393a1a39121303120b4a9b1a931a921a9a3b7a2b6
private theorem box30308_2_gram10_checked : box30308_2_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box30308_2_gram10_run (by decide +kernel)

def box30308_2_gram6 : Tree 12 := .split 10 0x7032327070323270927696b793b792b732b7b276 10 11 (158793572483719) box30308_2_gram7 box30308_2_gram10
private theorem box30308_2_gram6_checked : box30308_2_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box30308_2_gram6_run box30308_2_gram6_left_eq box30308_2_gram6_right_eq box30308_2_gram7_checked box30308_2_gram10_checked

private def box30308_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram5_right.bind (run row30308Orientation.signs 19 0x312021a992b732a7a2b6b253321031a921a993b7b5979276b5739573b3a896b7a3b793b7ba76))).map Grid.toRows)
private def box30308_2_gram11_run0 : Option (Grid 12) := box30308_2_gram11_run0Rows.map Grid.ofRows
private theorem box30308_2_gram11_run0_eq : (box30308_2_gram5_right.bind (run row30308Orientation.signs 19 0x312021a992b732a7a2b6b253321031a921a993b7b5979276b5739573b3a896b7a3b793b7ba76)) = box30308_2_gram11_run0 := by decide +kernel

private theorem box30308_2_gram11_run : box30308_2_gram5_right.bind (run row30308Orientation.signs 19 0x312021a992b732a7a2b6b253321031a921a993b7b5979276b5739573b3a896b7a3b793b7ba76) = box30308_2_gram11_run0 :=
  box30308_2_gram11_run0_eq

def box30308_2_gram11 : Tree 12 := .close 19 0x312021a992b732a7a2b6b253321031a921a993b7b5979276b5739573b3a896b7a3b793b7ba76
private theorem box30308_2_gram11_checked : box30308_2_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box30308_2_gram11_run (by decide +kernel)

def box30308_2_gram5 : Tree 12 := .split 1 0xa2b6 7 11 (63039195157742) box30308_2_gram6 box30308_2_gram11
private theorem box30308_2_gram5_checked : box30308_2_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_2_gram5_run box30308_2_gram5_left_eq box30308_2_gram5_right_eq box30308_2_gram6_checked box30308_2_gram11_checked

def box30308_2_gram1 : Tree 12 := .split 1 0xb276 10 11 (112690954108126) box30308_2_gram2 box30308_2_gram5
private theorem box30308_2_gram1_checked : box30308_2_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_2_gram1_run box30308_2_gram1_left_eq box30308_2_gram1_right_eq box30308_2_gram2_checked box30308_2_gram5_checked

private def box30308_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_2_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_2_gram12_run0 : Option (Grid 12) := box30308_2_gram12_run0Rows.map Grid.ofRows
private theorem box30308_2_gram12_run0_eq : (box30308_2_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_2_gram12_run0 := by decide +kernel

private theorem box30308_2_gram12_run : box30308_2_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_2_gram12_run0 :=
  box30308_2_gram12_run0_eq

def box30308_2_gram12 : Tree 12 := .close 1 0xb397
private theorem box30308_2_gram12_checked : box30308_2_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_2_gram12_run (by decide +kernel)

def box30308_2_gram0 : Tree 12 := .split 3 0xb19491a46572 7 11 (110324860391599) box30308_2_gram1 box30308_2_gram12
private theorem box30308_2_gram0_checked : box30308_2_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_2_start = true :=
  Tree.checkToFrom_split_eq box30308_2_gram0_run box30308_2_gram0_left_eq box30308_2_gram0_right_eq box30308_2_gram1_checked box30308_2_gram12_checked

def box30308_2 : CoherenceTree 12 := .box box30308_2_gram0

theorem box30308_2_checked : box30308_2.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30308_2_gram0)
    box30308_2_start_eq box30308_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
