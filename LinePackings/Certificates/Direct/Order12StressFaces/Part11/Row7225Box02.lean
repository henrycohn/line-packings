module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7225_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box7225_2_start : Option (Grid 12) := box7225_2_startRows.map Grid.ofRows
private theorem box7225_2_start_eq : (some (angleStart row7225Pattern row7225Cuts (204526754952379, 204896190859312))) = box7225_2_start := by decide +kernel

private def box7225_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_start.bind (run row7225Orientation.signs 9 0x21303210506232612130b586726332614031))).map Grid.toRows)
private def box7225_2_gram0_run0 : Option (Grid 12) := box7225_2_gram0_run0Rows.map Grid.ofRows
private theorem box7225_2_gram0_run0_eq : (box7225_2_start.bind (run row7225Orientation.signs 9 0x21303210506232612130b586726332614031)) = box7225_2_gram0_run0 := by decide +kernel

private theorem box7225_2_gram0_run : box7225_2_start.bind (run row7225Orientation.signs 9 0x21303210506232612130b586726332614031) = box7225_2_gram0_run0 :=
  box7225_2_gram0_run0_eq

private def box7225_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram0_run0 0 0 3 5 (-110324860391599) false).map Grid.toRows)
private def box7225_2_gram0_left : Option (Grid 12) := box7225_2_gram0_leftRows.map Grid.ofRows
private theorem box7225_2_gram0_left_eq : splitChild? row7225Orientation.signs box7225_2_gram0_run0 0 0 3 5 (-110324860391599) false = box7225_2_gram0_left := by decide +kernel

private def box7225_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram0_run0 0 0 3 5 (-110324860391599) true).map Grid.toRows)
private def box7225_2_gram0_right : Option (Grid 12) := box7225_2_gram0_rightRows.map Grid.ofRows
private theorem box7225_2_gram0_right_eq : splitChild? row7225Orientation.signs box7225_2_gram0_run0 0 0 3 5 (-110324860391599) true = box7225_2_gram0_right := by decide +kernel

private def box7225_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram0_left.bind (run row7225Orientation.signs 13 0x5183516353615186618586738753536165315183536151835163))).map Grid.toRows)
private def box7225_2_gram1_run0 : Option (Grid 12) := box7225_2_gram1_run0Rows.map Grid.ofRows
private theorem box7225_2_gram1_run0_eq : (box7225_2_gram0_left.bind (run row7225Orientation.signs 13 0x5183516353615186618586738753536165315183536151835163)) = box7225_2_gram1_run0 := by decide +kernel

private theorem box7225_2_gram1_run : box7225_2_gram0_left.bind (run row7225Orientation.signs 13 0x5183516353615186618586738753536165315183536151835163) = box7225_2_gram1_run0 :=
  box7225_2_gram1_run0_eq

def box7225_2_gram1 : Tree 12 := .close 13 0x5183516353615186618586738753536165315183536151835163
private theorem box7225_2_gram1_checked : box7225_2_gram1.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram1_run (by decide +kernel)

private def box7225_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram0_right.bind (run row7225Orientation.signs 22 0x826121303261a32121303210b286213032107261326121303210826565828261326121303210326121303210))).map Grid.toRows)
private def box7225_2_gram2_run0 : Option (Grid 12) := box7225_2_gram2_run0Rows.map Grid.ofRows
private theorem box7225_2_gram2_run0_eq : (box7225_2_gram0_right.bind (run row7225Orientation.signs 22 0x826121303261a32121303210b286213032107261326121303210826565828261326121303210326121303210)) = box7225_2_gram2_run0 := by decide +kernel

private theorem box7225_2_gram2_run : box7225_2_gram0_right.bind (run row7225Orientation.signs 22 0x826121303261a32121303210b286213032107261326121303210826565828261326121303210326121303210) = box7225_2_gram2_run0 :=
  box7225_2_gram2_run0_eq

private def box7225_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram2_run0 0 0 3 10 (-109512001932725) false).map Grid.toRows)
private def box7225_2_gram2_left : Option (Grid 12) := box7225_2_gram2_leftRows.map Grid.ofRows
private theorem box7225_2_gram2_left_eq : splitChild? row7225Orientation.signs box7225_2_gram2_run0 0 0 3 10 (-109512001932725) false = box7225_2_gram2_left := by decide +kernel

private def box7225_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram2_run0 0 0 3 10 (-109512001932725) true).map Grid.toRows)
private def box7225_2_gram2_right : Option (Grid 12) := box7225_2_gram2_rightRows.map Grid.ofRows
private theorem box7225_2_gram2_right_eq : splitChild? row7225Orientation.signs box7225_2_gram2_run0 0 0 3 10 (-109512001932725) true = box7225_2_gram2_right := by decide +kernel

private def box7225_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram2_left.bind (run row7225Orientation.signs 11 0x7162713272a1a2617261321021a6a285a183a873a673))).map Grid.toRows)
private def box7225_2_gram3_run0 : Option (Grid 12) := box7225_2_gram3_run0Rows.map Grid.ofRows
private theorem box7225_2_gram3_run0_eq : (box7225_2_gram2_left.bind (run row7225Orientation.signs 11 0x7162713272a1a2617261321021a6a285a183a873a673)) = box7225_2_gram3_run0 := by decide +kernel

private theorem box7225_2_gram3_run : box7225_2_gram2_left.bind (run row7225Orientation.signs 11 0x7162713272a1a2617261321021a6a285a183a873a673) = box7225_2_gram3_run0 :=
  box7225_2_gram3_run0_eq

def box7225_2_gram3 : Tree 12 := .close 11 0x7162713272a1a2617261321021a6a285a183a873a673
private theorem box7225_2_gram3_checked : box7225_2_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram3_run (by decide +kernel)

private theorem box7225_2_gram4_run : box7225_2_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_2_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_2_gram2_right

private def box7225_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram2_right 0 0 0 5 (93833581701091) false).map Grid.toRows)
private def box7225_2_gram4_left : Option (Grid 12) := box7225_2_gram4_leftRows.map Grid.ofRows
private theorem box7225_2_gram4_left_eq : splitChild? row7225Orientation.signs box7225_2_gram2_right 0 0 0 5 (93833581701091) false = box7225_2_gram4_left := by decide +kernel

private def box7225_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram2_right 0 0 0 5 (93833581701091) true).map Grid.toRows)
private def box7225_2_gram4_right : Option (Grid 12) := box7225_2_gram4_rightRows.map Grid.ofRows
private theorem box7225_2_gram4_right_eq : splitChild? row7225Orientation.signs box7225_2_gram2_right 0 0 0 5 (93833581701091) true = box7225_2_gram4_right := by decide +kernel

private def box7225_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram4_left.bind (run row7225Orientation.signs 3 0x516265805120))).map Grid.toRows)
private def box7225_2_gram5_run0 : Option (Grid 12) := box7225_2_gram5_run0Rows.map Grid.ofRows
private theorem box7225_2_gram5_run0_eq : (box7225_2_gram4_left.bind (run row7225Orientation.signs 3 0x516265805120)) = box7225_2_gram5_run0 := by decide +kernel

private theorem box7225_2_gram5_run : box7225_2_gram4_left.bind (run row7225Orientation.signs 3 0x516265805120) = box7225_2_gram5_run0 :=
  box7225_2_gram5_run0_eq

private def box7225_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram5_run0 0 0 3 5 (-63039195157743) false).map Grid.toRows)
private def box7225_2_gram5_left : Option (Grid 12) := box7225_2_gram5_leftRows.map Grid.ofRows
private theorem box7225_2_gram5_left_eq : splitChild? row7225Orientation.signs box7225_2_gram5_run0 0 0 3 5 (-63039195157743) false = box7225_2_gram5_left := by decide +kernel

private def box7225_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram5_run0 0 0 3 5 (-63039195157743) true).map Grid.toRows)
private def box7225_2_gram5_right : Option (Grid 12) := box7225_2_gram5_rightRows.map Grid.ofRows
private theorem box7225_2_gram5_right_eq : splitChild? row7225Orientation.signs box7225_2_gram5_run0 0 0 3 5 (-63039195157743) true = box7225_2_gram5_right := by decide +kernel

private def box7225_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram5_left.bind (run row7225Orientation.signs 4 0x6052605150315183))).map Grid.toRows)
private def box7225_2_gram6_run0 : Option (Grid 12) := box7225_2_gram6_run0Rows.map Grid.ofRows
private theorem box7225_2_gram6_run0_eq : (box7225_2_gram5_left.bind (run row7225Orientation.signs 4 0x6052605150315183)) = box7225_2_gram6_run0 := by decide +kernel

private theorem box7225_2_gram6_run : box7225_2_gram5_left.bind (run row7225Orientation.signs 4 0x6052605150315183) = box7225_2_gram6_run0 :=
  box7225_2_gram6_run0_eq

def box7225_2_gram6 : Tree 12 := .close 4 0x6052605150315183
private theorem box7225_2_gram6_checked : box7225_2_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram6_run (by decide +kernel)

private def box7225_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram5_right.bind (run row7225Orientation.signs 9 0x531051835341513043104051503151835130))).map Grid.toRows)
private def box7225_2_gram7_run0 : Option (Grid 12) := box7225_2_gram7_run0Rows.map Grid.ofRows
private theorem box7225_2_gram7_run0_eq : (box7225_2_gram5_right.bind (run row7225Orientation.signs 9 0x531051835341513043104051503151835130)) = box7225_2_gram7_run0 := by decide +kernel

private theorem box7225_2_gram7_run : box7225_2_gram5_right.bind (run row7225Orientation.signs 9 0x531051835341513043104051503151835130) = box7225_2_gram7_run0 :=
  box7225_2_gram7_run0_eq

def box7225_2_gram7 : Tree 12 := .close 9 0x531051835341513043104051503151835130
private theorem box7225_2_gram7_checked : box7225_2_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box7225_2_gram7_run (by decide +kernel)

def box7225_2_gram5 : Tree 12 := .split 3 0x516265805120 3 5 (-63039195157743) box7225_2_gram6 box7225_2_gram7
private theorem box7225_2_gram5_checked : box7225_2_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_2_gram5_run box7225_2_gram5_left_eq box7225_2_gram5_right_eq box7225_2_gram6_checked box7225_2_gram7_checked

private def box7225_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram4_right.bind (run row7225Orientation.signs 4 0x5186652151865120))).map Grid.toRows)
private def box7225_2_gram8_run0 : Option (Grid 12) := box7225_2_gram8_run0Rows.map Grid.ofRows
private theorem box7225_2_gram8_run0_eq : (box7225_2_gram4_right.bind (run row7225Orientation.signs 4 0x5186652151865120)) = box7225_2_gram8_run0 := by decide +kernel

private theorem box7225_2_gram8_run : box7225_2_gram4_right.bind (run row7225Orientation.signs 4 0x5186652151865120) = box7225_2_gram8_run0 :=
  box7225_2_gram8_run0_eq

private def box7225_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram8_run0 0 0 3 5 (-63039195157743) false).map Grid.toRows)
private def box7225_2_gram8_left : Option (Grid 12) := box7225_2_gram8_leftRows.map Grid.ofRows
private theorem box7225_2_gram8_left_eq : splitChild? row7225Orientation.signs box7225_2_gram8_run0 0 0 3 5 (-63039195157743) false = box7225_2_gram8_left := by decide +kernel

private def box7225_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram8_run0 0 0 3 5 (-63039195157743) true).map Grid.toRows)
private def box7225_2_gram8_right : Option (Grid 12) := box7225_2_gram8_rightRows.map Grid.ofRows
private theorem box7225_2_gram8_right_eq : splitChild? row7225Orientation.signs box7225_2_gram8_run0 0 0 3 5 (-63039195157743) true = box7225_2_gram8_right := by decide +kernel

private def box7225_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram8_left.bind (run row7225Orientation.signs 4 0x6521758351835163))).map Grid.toRows)
private def box7225_2_gram9_run0 : Option (Grid 12) := box7225_2_gram9_run0Rows.map Grid.ofRows
private theorem box7225_2_gram9_run0_eq : (box7225_2_gram8_left.bind (run row7225Orientation.signs 4 0x6521758351835163)) = box7225_2_gram9_run0 := by decide +kernel

private theorem box7225_2_gram9_run : box7225_2_gram8_left.bind (run row7225Orientation.signs 4 0x6521758351835163) = box7225_2_gram9_run0 :=
  box7225_2_gram9_run0_eq

private def box7225_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram9_run0 0 0 3 10 (-62632765928306) false).map Grid.toRows)
private def box7225_2_gram9_left : Option (Grid 12) := box7225_2_gram9_leftRows.map Grid.ofRows
private theorem box7225_2_gram9_left_eq : splitChild? row7225Orientation.signs box7225_2_gram9_run0 0 0 3 10 (-62632765928306) false = box7225_2_gram9_left := by decide +kernel

private def box7225_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram9_run0 0 0 3 10 (-62632765928306) true).map Grid.toRows)
private def box7225_2_gram9_right : Option (Grid 12) := box7225_2_gram9_rightRows.map Grid.ofRows
private theorem box7225_2_gram9_right_eq : splitChild? row7225Orientation.signs box7225_2_gram9_run0 0 0 3 10 (-62632765928306) true = box7225_2_gram9_right := by decide +kernel

private def box7225_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram9_left.bind (run row7225Orientation.signs 10 0x738687a586a576a5a68587a375a3a873a673a853))).map Grid.toRows)
private def box7225_2_gram10_run0 : Option (Grid 12) := box7225_2_gram10_run0Rows.map Grid.ofRows
private theorem box7225_2_gram10_run0_eq : (box7225_2_gram9_left.bind (run row7225Orientation.signs 10 0x738687a586a576a5a68587a375a3a873a673a853)) = box7225_2_gram10_run0 := by decide +kernel

private theorem box7225_2_gram10_run : box7225_2_gram9_left.bind (run row7225Orientation.signs 10 0x738687a586a576a5a68587a375a3a873a673a853) = box7225_2_gram10_run0 :=
  box7225_2_gram10_run0_eq

def box7225_2_gram10 : Tree 12 := .close 10 0x738687a586a576a5a68587a375a3a873a673a853
private theorem box7225_2_gram10_checked : box7225_2_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram10_run (by decide +kernel)

private def box7225_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram9_right.bind (run row7225Orientation.signs 1 0xa073))).map Grid.toRows)
private def box7225_2_gram11_run0 : Option (Grid 12) := box7225_2_gram11_run0Rows.map Grid.ofRows
private theorem box7225_2_gram11_run0_eq : (box7225_2_gram9_right.bind (run row7225Orientation.signs 1 0xa073)) = box7225_2_gram11_run0 := by decide +kernel

private theorem box7225_2_gram11_run : box7225_2_gram9_right.bind (run row7225Orientation.signs 1 0xa073) = box7225_2_gram11_run0 :=
  box7225_2_gram11_run0_eq

private def box7225_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram11_run0 0 0 0 5 (132873607589694) false).map Grid.toRows)
private def box7225_2_gram11_left : Option (Grid 12) := box7225_2_gram11_leftRows.map Grid.ofRows
private theorem box7225_2_gram11_left_eq : splitChild? row7225Orientation.signs box7225_2_gram11_run0 0 0 0 5 (132873607589694) false = box7225_2_gram11_left := by decide +kernel

private def box7225_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram11_run0 0 0 0 5 (132873607589694) true).map Grid.toRows)
private def box7225_2_gram11_right : Option (Grid 12) := box7225_2_gram11_rightRows.map Grid.ofRows
private theorem box7225_2_gram11_right_eq : splitChild? row7225Orientation.signs box7225_2_gram11_run0 0 0 0 5 (132873607589694) true = box7225_2_gram11_right := by decide +kernel

private theorem box7225_2_gram12_run : box7225_2_gram11_left.bind (run row7225Orientation.signs 0 0x0) = box7225_2_gram11_left :=
  run_from_zero row7225Orientation.signs 0 box7225_2_gram11_left

private def box7225_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram11_left 0 0 3 5 (-86682027774671) false).map Grid.toRows)
private def box7225_2_gram12_left : Option (Grid 12) := box7225_2_gram12_leftRows.map Grid.ofRows
private theorem box7225_2_gram12_left_eq : splitChild? row7225Orientation.signs box7225_2_gram11_left 0 0 3 5 (-86682027774671) false = box7225_2_gram12_left := by decide +kernel

private def box7225_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram11_left 0 0 3 5 (-86682027774671) true).map Grid.toRows)
private def box7225_2_gram12_right : Option (Grid 12) := box7225_2_gram12_rightRows.map Grid.ofRows
private theorem box7225_2_gram12_right_eq : splitChild? row7225Orientation.signs box7225_2_gram11_left 0 0 3 5 (-86682027774671) true = box7225_2_gram12_right := by decide +kernel

private def box7225_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram12_left.bind (run row7225Orientation.signs 32 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7b5a7b165a165a15454a1ba716431403176216521432121704210a6b7b165a1657251403176216521432121703210a6b7b5a7ba717621b165a154a183725165212170b5a7a865ba71b371b165a65372514251652121704310b18781536153a65254a1b571a25172514051b586a1547583a1837183518386735163a85387536453))).map Grid.toRows)
private def box7225_2_gram13_run0 : Option (Grid 12) := box7225_2_gram13_run0Rows.map Grid.ofRows
private theorem box7225_2_gram13_run0_eq : (box7225_2_gram12_left.bind (run row7225Orientation.signs 32 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7b5a7b165a165a15454a1ba716431403176216521432121704210a6b7b165a1657251403176216521432121703210a6b7b5a7ba717621b165a154a183725165212170b5a7a865ba71b371b165a65372514251652121704310b18781536153a65254a1b571a25172514051b586a1547583a1837183518386735163a85387536453)) = box7225_2_gram13_run0 := by decide +kernel

private def box7225_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram13_run0.bind (run row7225Orientation.signs 32 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7b5a7b165a165a15454a1ba716431403176216521432121704210a6b7b165a1657251403176216521432121703210a6b7b5a7ba717621b165a154a18372516521))).map Grid.toRows)
private def box7225_2_gram13_run32 : Option (Grid 12) := box7225_2_gram13_run32Rows.map Grid.ofRows
private theorem box7225_2_gram13_run32_eq : (box7225_2_gram13_run0.bind (run row7225Orientation.signs 32 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7b5a7b165a165a15454a1ba716431403176216521432121704210a6b7b165a1657251403176216521432121703210a6b7b5a7ba717621b165a154a18372516521)) = box7225_2_gram13_run32 := by decide +kernel

private def box7225_2_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram13_run32.bind (run row7225Orientation.signs 32 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7))).map Grid.toRows)
private def box7225_2_gram13_run64 : Option (Grid 12) := box7225_2_gram13_run64Rows.map Grid.ofRows
private theorem box7225_2_gram13_run64_eq : (box7225_2_gram13_run32.bind (run row7225Orientation.signs 32 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7)) = box7225_2_gram13_run64 := by decide +kernel

private def box7225_2_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram13_run64.bind (run row7225Orientation.signs 2 0x54b6b465))).map Grid.toRows)
private def box7225_2_gram13_run96 : Option (Grid 12) := box7225_2_gram13_run96Rows.map Grid.ofRows
private theorem box7225_2_gram13_run96_eq : (box7225_2_gram13_run64.bind (run row7225Orientation.signs 2 0x54b6b465)) = box7225_2_gram13_run96 := by decide +kernel

private theorem box7225_2_gram13_run : box7225_2_gram12_left.bind (run row7225Orientation.signs 98 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7b5a7b165a165a15454a1ba716431403176216521432121704210a6b7b165a1657251403176216521432121703210a6b7b5a7ba717621b165a154a183725165212170b5a7a865ba71b371b165a65372514251652121704310b18781536153a65254a1b571a25172514051b586a1547583a1837183518386735163a85387536453) = box7225_2_gram13_run96 :=
  run_from_eq row7225Orientation.signs 32 66 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7b5a7b165a165a15454a1ba716431403176216521432121704210a6b7b165a1657251403176216521432121703210a6b7b5a7ba717621b165a154a183725165212170b5a7a865ba71b371b165a65372514251652121704310b18781536153a65254a1b571a25172514051b586a1547583a1837183518386735163a85387536453 box7225_2_gram13_run0_eq (run_from_eq row7225Orientation.signs 32 34 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7b5a7b165a165a15454a1ba716431403176216521432121704210a6b7b165a1657251403176216521432121703210a6b7b5a7ba717621b165a154a18372516521 box7225_2_gram13_run32_eq (run_from_eq row7225Orientation.signs 32 2 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7 box7225_2_gram13_run64_eq (box7225_2_gram13_run96_eq)))

private def box7225_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram13_run96 0 0 3 10 (-39193147926096) false).map Grid.toRows)
private def box7225_2_gram13_left : Option (Grid 12) := box7225_2_gram13_leftRows.map Grid.ofRows
private theorem box7225_2_gram13_left_eq : splitChild? row7225Orientation.signs box7225_2_gram13_run96 0 0 3 10 (-39193147926096) false = box7225_2_gram13_left := by decide +kernel

private def box7225_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram13_run96 0 0 3 10 (-39193147926096) true).map Grid.toRows)
private def box7225_2_gram13_right : Option (Grid 12) := box7225_2_gram13_rightRows.map Grid.ofRows
private theorem box7225_2_gram13_right_eq : splitChild? row7225Orientation.signs box7225_2_gram13_run96 0 0 3 10 (-39193147926096) true = box7225_2_gram13_right := by decide +kernel

private def box7225_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram13_left.bind (run row7225Orientation.signs 6 0xa15454a3a183a873a8534351))).map Grid.toRows)
private def box7225_2_gram14_run0 : Option (Grid 12) := box7225_2_gram14_run0Rows.map Grid.ofRows
private theorem box7225_2_gram14_run0_eq : (box7225_2_gram13_left.bind (run row7225Orientation.signs 6 0xa15454a3a183a873a8534351)) = box7225_2_gram14_run0 := by decide +kernel

private theorem box7225_2_gram14_run : box7225_2_gram13_left.bind (run row7225Orientation.signs 6 0xa15454a3a183a873a8534351) = box7225_2_gram14_run0 :=
  box7225_2_gram14_run0_eq

def box7225_2_gram14 : Tree 12 := .close 6 0xa15454a3a183a873a8534351
private theorem box7225_2_gram14_checked : box7225_2_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram14_run (by decide +kernel)

private def box7225_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram13_right.bind (run row7225Orientation.signs 3 0xa154a183a853))).map Grid.toRows)
private def box7225_2_gram15_run0 : Option (Grid 12) := box7225_2_gram15_run0Rows.map Grid.ofRows
private theorem box7225_2_gram15_run0_eq : (box7225_2_gram13_right.bind (run row7225Orientation.signs 3 0xa154a183a853)) = box7225_2_gram15_run0 := by decide +kernel

private theorem box7225_2_gram15_run : box7225_2_gram13_right.bind (run row7225Orientation.signs 3 0xa154a183a853) = box7225_2_gram15_run0 :=
  box7225_2_gram15_run0_eq

def box7225_2_gram15 : Tree 12 := .close 3 0xa154a183a853
private theorem box7225_2_gram15_checked : box7225_2_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box7225_2_gram15_run (by decide +kernel)

def box7225_2_gram13 : Tree 12 := .split 98 0x54b6b46554a3b453b57164514351b5a7b16554a3ba71b571435165214321217042103210b5a7b365b165a165b1a454a1ba71a6b7b5a7b165a165a15454a1ba717251a6b7b5a7b165a165a15454a1ba716431403176216521432121704210a6b7b165a1657251403176216521432121703210a6b7b5a7ba717621b165a154a183725165212170b5a7a865ba71b371b165a65372514251652121704310b18781536153a65254a1b571a25172514051b586a1547583a1837183518386735163a85387536453 3 10 (-39193147926096) box7225_2_gram14 box7225_2_gram15
private theorem box7225_2_gram13_checked : box7225_2_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box7225_2_gram13_run box7225_2_gram13_left_eq box7225_2_gram13_right_eq box7225_2_gram14_checked box7225_2_gram15_checked

private def box7225_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram12_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853))).map Grid.toRows)
private def box7225_2_gram16_run0 : Option (Grid 12) := box7225_2_gram16_run0Rows.map Grid.ofRows
private theorem box7225_2_gram16_run0_eq : (box7225_2_gram12_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853)) = box7225_2_gram16_run0 := by decide +kernel

private theorem box7225_2_gram16_run : box7225_2_gram12_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853) = box7225_2_gram16_run0 :=
  box7225_2_gram16_run0_eq

private def box7225_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram16_run0 0 0 3 10 (-39193147926096) false).map Grid.toRows)
private def box7225_2_gram16_left : Option (Grid 12) := box7225_2_gram16_leftRows.map Grid.ofRows
private theorem box7225_2_gram16_left_eq : splitChild? row7225Orientation.signs box7225_2_gram16_run0 0 0 3 10 (-39193147926096) false = box7225_2_gram16_left := by decide +kernel

private def box7225_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram16_run0 0 0 3 10 (-39193147926096) true).map Grid.toRows)
private def box7225_2_gram16_right : Option (Grid 12) := box7225_2_gram16_rightRows.map Grid.ofRows
private theorem box7225_2_gram16_right_eq : splitChild? row7225Orientation.signs box7225_2_gram16_run0 0 0 3 10 (-39193147926096) true = box7225_2_gram16_right := by decide +kernel

private def box7225_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram16_left.bind (run row7225Orientation.signs 10 0x3210218632a5a285826586a365a3a673a653a631))).map Grid.toRows)
private def box7225_2_gram17_run0 : Option (Grid 12) := box7225_2_gram17_run0Rows.map Grid.ofRows
private theorem box7225_2_gram17_run0_eq : (box7225_2_gram16_left.bind (run row7225Orientation.signs 10 0x3210218632a5a285826586a365a3a673a653a631)) = box7225_2_gram17_run0 := by decide +kernel

private theorem box7225_2_gram17_run : box7225_2_gram16_left.bind (run row7225Orientation.signs 10 0x3210218632a5a285826586a365a3a673a653a631) = box7225_2_gram17_run0 :=
  box7225_2_gram17_run0_eq

def box7225_2_gram17 : Tree 12 := .close 10 0x3210218632a5a285826586a365a3a673a653a631
private theorem box7225_2_gram17_checked : box7225_2_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram17_run (by decide +kernel)

private def box7225_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram16_right.bind (run row7225Orientation.signs 2 0xa653a631))).map Grid.toRows)
private def box7225_2_gram18_run0 : Option (Grid 12) := box7225_2_gram18_run0Rows.map Grid.ofRows
private theorem box7225_2_gram18_run0_eq : (box7225_2_gram16_right.bind (run row7225Orientation.signs 2 0xa653a631)) = box7225_2_gram18_run0 := by decide +kernel

private theorem box7225_2_gram18_run : box7225_2_gram16_right.bind (run row7225Orientation.signs 2 0xa653a631) = box7225_2_gram18_run0 :=
  box7225_2_gram18_run0_eq

private def box7225_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram18_run0 0 0 0 5 (113353594645392) false).map Grid.toRows)
private def box7225_2_gram18_left : Option (Grid 12) := box7225_2_gram18_leftRows.map Grid.ofRows
private theorem box7225_2_gram18_left_eq : splitChild? row7225Orientation.signs box7225_2_gram18_run0 0 0 0 5 (113353594645392) false = box7225_2_gram18_left := by decide +kernel

private def box7225_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram18_run0 0 0 0 5 (113353594645392) true).map Grid.toRows)
private def box7225_2_gram18_right : Option (Grid 12) := box7225_2_gram18_rightRows.map Grid.ofRows
private theorem box7225_2_gram18_right_eq : splitChild? row7225Orientation.signs box7225_2_gram18_run0 0 0 0 5 (113353594645392) true = box7225_2_gram18_right := by decide +kernel

private def box7225_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram18_left.bind (run row7225Orientation.signs 15 0x865165808650513053105186816560535031658086505130608565215170))).map Grid.toRows)
private def box7225_2_gram19_run0 : Option (Grid 12) := box7225_2_gram19_run0Rows.map Grid.ofRows
private theorem box7225_2_gram19_run0_eq : (box7225_2_gram18_left.bind (run row7225Orientation.signs 15 0x865165808650513053105186816560535031658086505130608565215170)) = box7225_2_gram19_run0 := by decide +kernel

private theorem box7225_2_gram19_run : box7225_2_gram18_left.bind (run row7225Orientation.signs 15 0x865165808650513053105186816560535031658086505130608565215170) = box7225_2_gram19_run0 :=
  box7225_2_gram19_run0_eq

def box7225_2_gram19 : Tree 12 := .close 15 0x865165808650513053105186816560535031658086505130608565215170
private theorem box7225_2_gram19_checked : box7225_2_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram19_run (by decide +kernel)

private def box7225_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram18_right.bind (run row7225Orientation.signs 9 0x3210652121707251a2508730a06370636052))).map Grid.toRows)
private def box7225_2_gram20_run0 : Option (Grid 12) := box7225_2_gram20_run0Rows.map Grid.ofRows
private theorem box7225_2_gram20_run0_eq : (box7225_2_gram18_right.bind (run row7225Orientation.signs 9 0x3210652121707251a2508730a06370636052)) = box7225_2_gram20_run0 := by decide +kernel

private theorem box7225_2_gram20_run : box7225_2_gram18_right.bind (run row7225Orientation.signs 9 0x3210652121707251a2508730a06370636052) = box7225_2_gram20_run0 :=
  box7225_2_gram20_run0_eq

private def box7225_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram20_run0 0 0 3 5 (-74860611466207) false).map Grid.toRows)
private def box7225_2_gram20_left : Option (Grid 12) := box7225_2_gram20_leftRows.map Grid.ofRows
private theorem box7225_2_gram20_left_eq : splitChild? row7225Orientation.signs box7225_2_gram20_run0 0 0 3 5 (-74860611466207) false = box7225_2_gram20_left := by decide +kernel

private def box7225_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram20_run0 0 0 3 5 (-74860611466207) true).map Grid.toRows)
private def box7225_2_gram20_right : Option (Grid 12) := box7225_2_gram20_rightRows.map Grid.ofRows
private theorem box7225_2_gram20_right_eq : splitChild? row7225Orientation.signs box7225_2_gram20_run0 0 0 3 5 (-74860611466207) true = box7225_2_gram20_right := by decide +kernel

private def box7225_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram20_left.bind (run row7225Orientation.signs 32 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0b870b27021708730613043103210b5a7ba86608375635163a0638063a65386537653a2533261725140316521b8702170613043103210a6b7b187ba86b086a2858265a183718360838063a6538653765381536153b0627261725142514051652121707250b8a7b28687a375a382a37583718351835163a85387538653a2536153))).map Grid.toRows)
private def box7225_2_gram21_run0 : Option (Grid 12) := box7225_2_gram21_run0Rows.map Grid.ofRows
private theorem box7225_2_gram21_run0_eq : (box7225_2_gram20_left.bind (run row7225Orientation.signs 32 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0b870b27021708730613043103210b5a7ba86608375635163a0638063a65386537653a2533261725140316521b8702170613043103210a6b7b187ba86b086a2858265a183718360838063a6538653765381536153b0627261725142514051652121707250b8a7b28687a375a382a37583718351835163a85387538653a2536153)) = box7225_2_gram21_run0 := by decide +kernel

private def box7225_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram21_run0.bind (run row7225Orientation.signs 32 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0b870b27021708730613043103210b5a7ba86608375635163a0638063a65386537653a2533261725140316521b8702170613043103210a6b7b187ba86b086a285))).map Grid.toRows)
private def box7225_2_gram21_run32 : Option (Grid 12) := box7225_2_gram21_run32Rows.map Grid.ofRows
private theorem box7225_2_gram21_run32_eq : (box7225_2_gram21_run0.bind (run row7225Orientation.signs 32 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0b870b27021708730613043103210b5a7ba86608375635163a0638063a65386537653a2533261725140316521b8702170613043103210a6b7b187ba86b086a285)) = box7225_2_gram21_run32 := by decide +kernel

private def box7225_2_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram21_run32.bind (run row7225Orientation.signs 32 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0))).map Grid.toRows)
private def box7225_2_gram21_run64 : Option (Grid 12) := box7225_2_gram21_run64Rows.map Grid.ofRows
private theorem box7225_2_gram21_run64_eq : (box7225_2_gram21_run32.bind (run row7225Orientation.signs 32 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0)) = box7225_2_gram21_run64 := by decide +kernel

private def box7225_2_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram21_run64.bind (run row7225Orientation.signs 9 0xb541b450b1a4b154a154b5a354a35163b432))).map Grid.toRows)
private def box7225_2_gram21_run96 : Option (Grid 12) := box7225_2_gram21_run96Rows.map Grid.ofRows
private theorem box7225_2_gram21_run96_eq : (box7225_2_gram21_run64.bind (run row7225Orientation.signs 9 0xb541b450b1a4b154a154b5a354a35163b432)) = box7225_2_gram21_run96 := by decide +kernel

private theorem box7225_2_gram21_run : box7225_2_gram20_left.bind (run row7225Orientation.signs 105 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0b870b27021708730613043103210b5a7ba86608375635163a0638063a65386537653a2533261725140316521b8702170613043103210a6b7b187ba86b086a2858265a183718360838063a6538653765381536153b0627261725142514051652121707250b8a7b28687a375a382a37583718351835163a85387538653a2536153) = box7225_2_gram21_run96 :=
  run_from_eq row7225Orientation.signs 32 73 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0b870b27021708730613043103210b5a7ba86608375635163a0638063a65386537653a2533261725140316521b8702170613043103210a6b7b187ba86b086a2858265a183718360838063a6538653765381536153b0627261725142514051652121707250b8a7b28687a375a382a37583718351835163a85387538653a2536153 box7225_2_gram21_run0_eq (run_from_eq row7225Orientation.signs 32 41 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0b870b27021708730613043103210b5a7ba86608375635163a0638063a65386537653a2533261725140316521b8702170613043103210a6b7b187ba86b086a285 box7225_2_gram21_run32_eq (run_from_eq row7225Orientation.signs 32 9 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0 box7225_2_gram21_run64_eq (box7225_2_gram21_run96_eq)))

def box7225_2_gram21 : Tree 12 := .close 105 0xb541b450b1a4b154a154b5a354a35163b43242a1ba71b571326142514321b270217061303210b286b086b365b165a15442a360837563516380638653a253b172826172613261725142516521432154a042a0b870b27021708730613043103210b5a7ba86608375635163a0638063a65386537653a2533261725140316521b8702170613043103210a6b7b187ba86b086a2858265a183718360838063a6538653765381536153b0627261725142514051652121707250b8a7b28687a375a382a37583718351835163a85387538653a2536153
private theorem box7225_2_gram21_checked : box7225_2_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram21_run (by decide +kernel)

private def box7225_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram20_right.bind (run row7225Orientation.signs 32 0x51a454b1b165b1a4b5a3b4a7ba76ba73b573a65376536521742142a02170a6b7b365b5a3ba73b365b5a3a183ba7372514251652151702170b3657183b5737563a0638753a6537653a25381536153b152726172516521517021707250b37675a35183a8537653))).map Grid.toRows)
private def box7225_2_gram22_run0 : Option (Grid 12) := box7225_2_gram22_run0Rows.map Grid.ofRows
private theorem box7225_2_gram22_run0_eq : (box7225_2_gram20_right.bind (run row7225Orientation.signs 32 0x51a454b1b165b1a4b5a3b4a7ba76ba73b573a65376536521742142a02170a6b7b365b5a3ba73b365b5a3a183ba7372514251652151702170b3657183b5737563a0638753a6537653a25381536153b152726172516521517021707250b37675a35183a8537653)) = box7225_2_gram22_run0 := by decide +kernel

private def box7225_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram22_run0.bind (run row7225Orientation.signs 19 0x51a454b1b165b1a4b5a3b4a7ba76ba73b573a65376536521742142a02170a6b7b365b5a3ba73))).map Grid.toRows)
private def box7225_2_gram22_run32 : Option (Grid 12) := box7225_2_gram22_run32Rows.map Grid.ofRows
private theorem box7225_2_gram22_run32_eq : (box7225_2_gram22_run0.bind (run row7225Orientation.signs 19 0x51a454b1b165b1a4b5a3b4a7ba76ba73b573a65376536521742142a02170a6b7b365b5a3ba73)) = box7225_2_gram22_run32 := by decide +kernel

private theorem box7225_2_gram22_run : box7225_2_gram20_right.bind (run row7225Orientation.signs 51 0x51a454b1b165b1a4b5a3b4a7ba76ba73b573a65376536521742142a02170a6b7b365b5a3ba73b365b5a3a183ba7372514251652151702170b3657183b5737563a0638753a6537653a25381536153b152726172516521517021707250b37675a35183a8537653) = box7225_2_gram22_run32 :=
  run_from_eq row7225Orientation.signs 32 19 0x51a454b1b165b1a4b5a3b4a7ba76ba73b573a65376536521742142a02170a6b7b365b5a3ba73b365b5a3a183ba7372514251652151702170b3657183b5737563a0638753a6537653a25381536153b152726172516521517021707250b37675a35183a8537653 box7225_2_gram22_run0_eq (box7225_2_gram22_run32_eq)

def box7225_2_gram22 : Tree 12 := .close 51 0x51a454b1b165b1a4b5a3b4a7ba76ba73b573a65376536521742142a02170a6b7b365b5a3ba73b365b5a3a183ba7372514251652151702170b3657183b5737563a0638753a6537653a25381536153b152726172516521517021707250b37675a35183a8537653
private theorem box7225_2_gram22_checked : box7225_2_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box7225_2_gram22_run (by decide +kernel)

def box7225_2_gram20 : Tree 12 := .split 9 0x3210652121707251a2508730a06370636052 3 5 (-74860611466207) box7225_2_gram21 box7225_2_gram22
private theorem box7225_2_gram20_checked : box7225_2_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box7225_2_gram20_run box7225_2_gram20_left_eq box7225_2_gram20_right_eq box7225_2_gram21_checked box7225_2_gram22_checked

def box7225_2_gram18 : Tree 12 := .split 2 0xa653a631 0 5 (113353594645392) box7225_2_gram19 box7225_2_gram20
private theorem box7225_2_gram18_checked : box7225_2_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box7225_2_gram18_run box7225_2_gram18_left_eq box7225_2_gram18_right_eq box7225_2_gram19_checked box7225_2_gram20_checked

def box7225_2_gram16 : Tree 12 := .split 4 0x6521a1835183a853 3 10 (-39193147926096) box7225_2_gram17 box7225_2_gram18
private theorem box7225_2_gram16_checked : box7225_2_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_2_gram16_run box7225_2_gram16_left_eq box7225_2_gram16_right_eq box7225_2_gram17_checked box7225_2_gram18_checked

def box7225_2_gram12 : Tree 12 := .split 0 0x0 3 5 (-86682027774671) box7225_2_gram13 box7225_2_gram16
private theorem box7225_2_gram12_checked : box7225_2_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box7225_2_gram12_run box7225_2_gram12_left_eq box7225_2_gram12_right_eq box7225_2_gram13_checked box7225_2_gram16_checked

private def box7225_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram11_right.bind (run row7225Orientation.signs 32 0xb165b1a4ba53b453a15254a1b5717561a2617651b3516521432121305320431042103210a6b7b5a7ba86b165a15451635063a853a6534253a153a652b152536140516521b870b570217032605160a250873076307530713061307610b086806370635063a0536053b0626052725165215120))).map Grid.toRows)
private def box7225_2_gram23_run0 : Option (Grid 12) := box7225_2_gram23_run0Rows.map Grid.ofRows
private theorem box7225_2_gram23_run0_eq : (box7225_2_gram11_right.bind (run row7225Orientation.signs 32 0xb165b1a4ba53b453a15254a1b5717561a2617651b3516521432121305320431042103210a6b7b5a7ba86b165a15451635063a853a6534253a153a652b152536140516521b870b570217032605160a250873076307530713061307610b086806370635063a0536053b0626052725165215120)) = box7225_2_gram23_run0 := by decide +kernel

private def box7225_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram23_run0.bind (run row7225Orientation.signs 25 0xb165b1a4ba53b453a15254a1b5717561a2617651b3516521432121305320431042103210a6b7b5a7ba86b165a15451635063))).map Grid.toRows)
private def box7225_2_gram23_run32 : Option (Grid 12) := box7225_2_gram23_run32Rows.map Grid.ofRows
private theorem box7225_2_gram23_run32_eq : (box7225_2_gram23_run0.bind (run row7225Orientation.signs 25 0xb165b1a4ba53b453a15254a1b5717561a2617651b3516521432121305320431042103210a6b7b5a7ba86b165a15451635063)) = box7225_2_gram23_run32 := by decide +kernel

private theorem box7225_2_gram23_run : box7225_2_gram11_right.bind (run row7225Orientation.signs 57 0xb165b1a4ba53b453a15254a1b5717561a2617651b3516521432121305320431042103210a6b7b5a7ba86b165a15451635063a853a6534253a153a652b152536140516521b870b570217032605160a250873076307530713061307610b086806370635063a0536053b0626052725165215120) = box7225_2_gram23_run32 :=
  run_from_eq row7225Orientation.signs 32 25 0xb165b1a4ba53b453a15254a1b5717561a2617651b3516521432121305320431042103210a6b7b5a7ba86b165a15451635063a853a6534253a153a652b152536140516521b870b570217032605160a250873076307530713061307610b086806370635063a0536053b0626052725165215120 box7225_2_gram23_run0_eq (box7225_2_gram23_run32_eq)

def box7225_2_gram23 : Tree 12 := .close 57 0xb165b1a4ba53b453a15254a1b5717561a2617651b3516521432121305320431042103210a6b7b5a7ba86b165a15451635063a853a6534253a153a652b152536140516521b870b570217032605160a250873076307530713061307610b086806370635063a0536053b0626052725165215120
private theorem box7225_2_gram23_checked : box7225_2_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box7225_2_gram23_run (by decide +kernel)

def box7225_2_gram11 : Tree 12 := .split 1 0xa073 0 5 (132873607589694) box7225_2_gram12 box7225_2_gram23
private theorem box7225_2_gram11_checked : box7225_2_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box7225_2_gram11_run box7225_2_gram11_left_eq box7225_2_gram11_right_eq box7225_2_gram12_checked box7225_2_gram23_checked

def box7225_2_gram9 : Tree 12 := .split 4 0x6521758351835163 3 10 (-62632765928306) box7225_2_gram10 box7225_2_gram11
private theorem box7225_2_gram9_checked : box7225_2_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box7225_2_gram9_run box7225_2_gram9_left_eq box7225_2_gram9_right_eq box7225_2_gram10_checked box7225_2_gram11_checked

private theorem box7225_2_gram24_run : box7225_2_gram8_right.bind (run row7225Orientation.signs 0 0x0) = box7225_2_gram8_right :=
  run_from_zero row7225Orientation.signs 0 box7225_2_gram8_right

private def box7225_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram8_right 0 0 3 10 (-62632765928306) false).map Grid.toRows)
private def box7225_2_gram24_left : Option (Grid 12) := box7225_2_gram24_leftRows.map Grid.ofRows
private theorem box7225_2_gram24_left_eq : splitChild? row7225Orientation.signs box7225_2_gram8_right 0 0 3 10 (-62632765928306) false = box7225_2_gram24_left := by decide +kernel

private def box7225_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram8_right 0 0 3 10 (-62632765928306) true).map Grid.toRows)
private def box7225_2_gram24_right : Option (Grid 12) := box7225_2_gram24_rightRows.map Grid.ofRows
private theorem box7225_2_gram24_right_eq : splitChild? row7225Orientation.signs box7225_2_gram8_right 0 0 3 10 (-62632765928306) true = box7225_2_gram24_right := by decide +kernel

private def box7225_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram24_left.bind (run row7225Orientation.signs 4 0x70527251517075a3))).map Grid.toRows)
private def box7225_2_gram25_run0 : Option (Grid 12) := box7225_2_gram25_run0Rows.map Grid.ofRows
private theorem box7225_2_gram25_run0_eq : (box7225_2_gram24_left.bind (run row7225Orientation.signs 4 0x70527251517075a3)) = box7225_2_gram25_run0 := by decide +kernel

private theorem box7225_2_gram25_run : box7225_2_gram24_left.bind (run row7225Orientation.signs 4 0x70527251517075a3) = box7225_2_gram25_run0 :=
  box7225_2_gram25_run0_eq

def box7225_2_gram25 : Tree 12 := .close 4 0x70527251517075a3
private theorem box7225_2_gram25_checked : box7225_2_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram25_run (by decide +kernel)

private def box7225_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram24_right.bind (run row7225Orientation.signs 2 0xa673a853))).map Grid.toRows)
private def box7225_2_gram26_run0 : Option (Grid 12) := box7225_2_gram26_run0Rows.map Grid.ofRows
private theorem box7225_2_gram26_run0_eq : (box7225_2_gram24_right.bind (run row7225Orientation.signs 2 0xa673a853)) = box7225_2_gram26_run0 := by decide +kernel

private theorem box7225_2_gram26_run : box7225_2_gram24_right.bind (run row7225Orientation.signs 2 0xa673a853) = box7225_2_gram26_run0 :=
  box7225_2_gram26_run0_eq

private def box7225_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram26_run0 0 0 0 5 (132873607589694) false).map Grid.toRows)
private def box7225_2_gram26_left : Option (Grid 12) := box7225_2_gram26_leftRows.map Grid.ofRows
private theorem box7225_2_gram26_left_eq : splitChild? row7225Orientation.signs box7225_2_gram26_run0 0 0 0 5 (132873607589694) false = box7225_2_gram26_left := by decide +kernel

private def box7225_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram26_run0 0 0 0 5 (132873607589694) true).map Grid.toRows)
private def box7225_2_gram26_right : Option (Grid 12) := box7225_2_gram26_rightRows.map Grid.ofRows
private theorem box7225_2_gram26_right_eq : splitChild? row7225Orientation.signs box7225_2_gram26_run0 0 0 0 5 (132873607589694) true = box7225_2_gram26_right := by decide +kernel

private theorem box7225_2_gram27_run : box7225_2_gram26_left.bind (run row7225Orientation.signs 0 0x0) = box7225_2_gram26_left :=
  run_from_zero row7225Orientation.signs 0 box7225_2_gram26_left

private def box7225_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram26_left 0 0 3 5 (-39396362540815) false).map Grid.toRows)
private def box7225_2_gram27_left : Option (Grid 12) := box7225_2_gram27_leftRows.map Grid.ofRows
private theorem box7225_2_gram27_left_eq : splitChild? row7225Orientation.signs box7225_2_gram26_left 0 0 3 5 (-39396362540815) false = box7225_2_gram27_left := by decide +kernel

private def box7225_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram26_left 0 0 3 5 (-39396362540815) true).map Grid.toRows)
private def box7225_2_gram27_right : Option (Grid 12) := box7225_2_gram27_rightRows.map Grid.ofRows
private theorem box7225_2_gram27_right_eq : splitChild? row7225Orientation.signs box7225_2_gram26_left 0 0 3 5 (-39396362540815) true = box7225_2_gram27_right := by decide +kernel

private def box7225_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram27_left.bind (run row7225Orientation.signs 32 0xb365725165212170b5737563513232617251652121703210725121705132725121703210b3767653513272516521217032105132725121703210513272512170321072512170a685513272516521517075a351835163))).map Grid.toRows)
private def box7225_2_gram28_run0 : Option (Grid 12) := box7225_2_gram28_run0Rows.map Grid.ofRows
private theorem box7225_2_gram28_run0_eq : (box7225_2_gram27_left.bind (run row7225Orientation.signs 32 0xb365725165212170b5737563513232617251652121703210725121705132725121703210b3767653513272516521217032105132725121703210513272512170321072512170a685513272516521517075a351835163)) = box7225_2_gram28_run0 := by decide +kernel

private def box7225_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram28_run0.bind (run row7225Orientation.signs 11 0xb365725165212170b573756351323261725165212170))).map Grid.toRows)
private def box7225_2_gram28_run32 : Option (Grid 12) := box7225_2_gram28_run32Rows.map Grid.ofRows
private theorem box7225_2_gram28_run32_eq : (box7225_2_gram28_run0.bind (run row7225Orientation.signs 11 0xb365725165212170b573756351323261725165212170)) = box7225_2_gram28_run32 := by decide +kernel

private theorem box7225_2_gram28_run : box7225_2_gram27_left.bind (run row7225Orientation.signs 43 0xb365725165212170b5737563513232617251652121703210725121705132725121703210b3767653513272516521217032105132725121703210513272512170321072512170a685513272516521517075a351835163) = box7225_2_gram28_run32 :=
  run_from_eq row7225Orientation.signs 32 11 0xb365725165212170b5737563513232617251652121703210725121705132725121703210b3767653513272516521217032105132725121703210513272512170321072512170a685513272516521517075a351835163 box7225_2_gram28_run0_eq (box7225_2_gram28_run32_eq)

private def box7225_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram28_run32 0 0 3 10 (-39193147926096) false).map Grid.toRows)
private def box7225_2_gram28_left : Option (Grid 12) := box7225_2_gram28_leftRows.map Grid.ofRows
private theorem box7225_2_gram28_left_eq : splitChild? row7225Orientation.signs box7225_2_gram28_run32 0 0 3 10 (-39193147926096) false = box7225_2_gram28_left := by decide +kernel

private def box7225_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_2_gram28_run32 0 0 3 10 (-39193147926096) true).map Grid.toRows)
private def box7225_2_gram28_right : Option (Grid 12) := box7225_2_gram28_rightRows.map Grid.ofRows
private theorem box7225_2_gram28_right_eq : splitChild? row7225Orientation.signs box7225_2_gram28_run32 0 0 3 10 (-39193147926096) true = box7225_2_gram28_right := by decide +kernel

private def box7225_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram28_left.bind (run row7225Orientation.signs 2 0xa673a653))).map Grid.toRows)
private def box7225_2_gram29_run0 : Option (Grid 12) := box7225_2_gram29_run0Rows.map Grid.ofRows
private theorem box7225_2_gram29_run0_eq : (box7225_2_gram28_left.bind (run row7225Orientation.signs 2 0xa673a653)) = box7225_2_gram29_run0 := by decide +kernel

private theorem box7225_2_gram29_run : box7225_2_gram28_left.bind (run row7225Orientation.signs 2 0xa673a653) = box7225_2_gram29_run0 :=
  box7225_2_gram29_run0_eq

def box7225_2_gram29 : Tree 12 := .close 2 0xa673a653
private theorem box7225_2_gram29_checked : box7225_2_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box7225_2_gram29_run (by decide +kernel)

private def box7225_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram28_right.bind (run row7225Orientation.signs 32 0x105353625162506261526052513260325032652132506130513021305320321065a32153605351326032325150316521217051303210a6b7ba73a6537653513272516521517021703210b3a7b365b5a375a3ba7351327251652121703210))).map Grid.toRows)
private def box7225_2_gram30_run0 : Option (Grid 12) := box7225_2_gram30_run0Rows.map Grid.ofRows
private theorem box7225_2_gram30_run0_eq : (box7225_2_gram28_right.bind (run row7225Orientation.signs 32 0x105353625162506261526052513260325032652132506130513021305320321065a32153605351326032325150316521217051303210a6b7ba73a6537653513272516521517021703210b3a7b365b5a375a3ba7351327251652121703210)) = box7225_2_gram30_run0 := by decide +kernel

private def box7225_2_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram30_run0.bind (run row7225Orientation.signs 15 0x105353625162506261526052513260325032652132506130513021305320))).map Grid.toRows)
private def box7225_2_gram30_run32 : Option (Grid 12) := box7225_2_gram30_run32Rows.map Grid.ofRows
private theorem box7225_2_gram30_run32_eq : (box7225_2_gram30_run0.bind (run row7225Orientation.signs 15 0x105353625162506261526052513260325032652132506130513021305320)) = box7225_2_gram30_run32 := by decide +kernel

private theorem box7225_2_gram30_run : box7225_2_gram28_right.bind (run row7225Orientation.signs 47 0x105353625162506261526052513260325032652132506130513021305320321065a32153605351326032325150316521217051303210a6b7ba73a6537653513272516521517021703210b3a7b365b5a375a3ba7351327251652121703210) = box7225_2_gram30_run32 :=
  run_from_eq row7225Orientation.signs 32 15 0x105353625162506261526052513260325032652132506130513021305320321065a32153605351326032325150316521217051303210a6b7ba73a6537653513272516521517021703210b3a7b365b5a375a3ba7351327251652121703210 box7225_2_gram30_run0_eq (box7225_2_gram30_run32_eq)

def box7225_2_gram30 : Tree 12 := .close 47 0x105353625162506261526052513260325032652132506130513021305320321065a32153605351326032325150316521217051303210a6b7ba73a6537653513272516521517021703210b3a7b365b5a375a3ba7351327251652121703210
private theorem box7225_2_gram30_checked : box7225_2_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box7225_2_gram30_run (by decide +kernel)

def box7225_2_gram28 : Tree 12 := .split 43 0xb365725165212170b5737563513232617251652121703210725121705132725121703210b3767653513272516521217032105132725121703210513272512170321072512170a685513272516521517075a351835163 3 10 (-39193147926096) box7225_2_gram29 box7225_2_gram30
private theorem box7225_2_gram28_checked : box7225_2_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box7225_2_gram28_run box7225_2_gram28_left_eq box7225_2_gram28_right_eq box7225_2_gram29_checked box7225_2_gram30_checked

private def box7225_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram27_right.bind (run row7225Orientation.signs 4 0x5032325151305183))).map Grid.toRows)
private def box7225_2_gram31_run0 : Option (Grid 12) := box7225_2_gram31_run0Rows.map Grid.ofRows
private theorem box7225_2_gram31_run0_eq : (box7225_2_gram27_right.bind (run row7225Orientation.signs 4 0x5032325151305183)) = box7225_2_gram31_run0 := by decide +kernel

private theorem box7225_2_gram31_run : box7225_2_gram27_right.bind (run row7225Orientation.signs 4 0x5032325151305183) = box7225_2_gram31_run0 :=
  box7225_2_gram31_run0_eq

def box7225_2_gram31 : Tree 12 := .close 4 0x5032325151305183
private theorem box7225_2_gram31_checked : box7225_2_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box7225_2_gram31_run (by decide +kernel)

def box7225_2_gram27 : Tree 12 := .split 0 0x0 3 5 (-39396362540815) box7225_2_gram28 box7225_2_gram31
private theorem box7225_2_gram27_checked : box7225_2_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box7225_2_gram27_run box7225_2_gram27_left_eq box7225_2_gram27_right_eq box7225_2_gram28_checked box7225_2_gram31_checked

private def box7225_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram26_right.bind (run row7225Orientation.signs 32 0x32a882a632a6a285a865a365a265826586a365a3a853a6536521516061302130a6b753a676a5a865a36575a3ba53a653a2535362506260327521652132605160613021303210a6b7ba86b586a285a865b36550626032826132616521b87021303210a6b7ba86b586b086a865a6536521b87021303210b0867680b87021703260516087306130a68580637063b062605265215120))).map Grid.toRows)
private def box7225_2_gram32_run0 : Option (Grid 12) := box7225_2_gram32_run0Rows.map Grid.ofRows
private theorem box7225_2_gram32_run0_eq : (box7225_2_gram26_right.bind (run row7225Orientation.signs 32 0x32a882a632a6a285a865a365a265826586a365a3a853a6536521516061302130a6b753a676a5a865a36575a3ba53a653a2535362506260327521652132605160613021303210a6b7ba86b586a285a865b36550626032826132616521b87021303210a6b7ba86b586b086a865a6536521b87021303210b0867680b87021703260516087306130a68580637063b062605265215120)) = box7225_2_gram32_run0 := by decide +kernel

private def box7225_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram32_run0.bind (run row7225Orientation.signs 32 0x32a882a632a6a285a865a365a265826586a365a3a853a6536521516061302130a6b753a676a5a865a36575a3ba53a653a2535362506260327521652132605160613021303210a6b7ba86b586a285a865b3655062))).map Grid.toRows)
private def box7225_2_gram32_run32 : Option (Grid 12) := box7225_2_gram32_run32Rows.map Grid.ofRows
private theorem box7225_2_gram32_run32_eq : (box7225_2_gram32_run0.bind (run row7225Orientation.signs 32 0x32a882a632a6a285a865a365a265826586a365a3a853a6536521516061302130a6b753a676a5a865a36575a3ba53a653a2535362506260327521652132605160613021303210a6b7ba86b586a285a865b3655062)) = box7225_2_gram32_run32 := by decide +kernel

private def box7225_2_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_2_gram32_run32.bind (run row7225Orientation.signs 10 0x32a882a632a6a285a865a365a265826586a365a3))).map Grid.toRows)
private def box7225_2_gram32_run64 : Option (Grid 12) := box7225_2_gram32_run64Rows.map Grid.ofRows
private theorem box7225_2_gram32_run64_eq : (box7225_2_gram32_run32.bind (run row7225Orientation.signs 10 0x32a882a632a6a285a865a365a265826586a365a3)) = box7225_2_gram32_run64 := by decide +kernel

private theorem box7225_2_gram32_run : box7225_2_gram26_right.bind (run row7225Orientation.signs 74 0x32a882a632a6a285a865a365a265826586a365a3a853a6536521516061302130a6b753a676a5a865a36575a3ba53a653a2535362506260327521652132605160613021303210a6b7ba86b586a285a865b36550626032826132616521b87021303210a6b7ba86b586b086a865a6536521b87021303210b0867680b87021703260516087306130a68580637063b062605265215120) = box7225_2_gram32_run64 :=
  run_from_eq row7225Orientation.signs 32 42 0x32a882a632a6a285a865a365a265826586a365a3a853a6536521516061302130a6b753a676a5a865a36575a3ba53a653a2535362506260327521652132605160613021303210a6b7ba86b586a285a865b36550626032826132616521b87021303210a6b7ba86b586b086a865a6536521b87021303210b0867680b87021703260516087306130a68580637063b062605265215120 box7225_2_gram32_run0_eq (run_from_eq row7225Orientation.signs 32 10 0x32a882a632a6a285a865a365a265826586a365a3a853a6536521516061302130a6b753a676a5a865a36575a3ba53a653a2535362506260327521652132605160613021303210a6b7ba86b586a285a865b3655062 box7225_2_gram32_run32_eq (box7225_2_gram32_run64_eq))

def box7225_2_gram32 : Tree 12 := .close 74 0x32a882a632a6a285a865a365a265826586a365a3a853a6536521516061302130a6b753a676a5a865a36575a3ba53a653a2535362506260327521652132605160613021303210a6b7ba86b586a285a865b36550626032826132616521b87021303210a6b7ba86b586b086a865a6536521b87021303210b0867680b87021703260516087306130a68580637063b062605265215120
private theorem box7225_2_gram32_checked : box7225_2_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box7225_2_gram32_run (by decide +kernel)

def box7225_2_gram26 : Tree 12 := .split 2 0xa673a853 0 5 (132873607589694) box7225_2_gram27 box7225_2_gram32
private theorem box7225_2_gram26_checked : box7225_2_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box7225_2_gram26_run box7225_2_gram26_left_eq box7225_2_gram26_right_eq box7225_2_gram27_checked box7225_2_gram32_checked

def box7225_2_gram24 : Tree 12 := .split 0 0x0 3 10 (-62632765928306) box7225_2_gram25 box7225_2_gram26
private theorem box7225_2_gram24_checked : box7225_2_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box7225_2_gram24_run box7225_2_gram24_left_eq box7225_2_gram24_right_eq box7225_2_gram25_checked box7225_2_gram26_checked

def box7225_2_gram8 : Tree 12 := .split 4 0x5186652151865120 3 5 (-63039195157743) box7225_2_gram9 box7225_2_gram24
private theorem box7225_2_gram8_checked : box7225_2_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_2_gram8_run box7225_2_gram8_left_eq box7225_2_gram8_right_eq box7225_2_gram9_checked box7225_2_gram24_checked

def box7225_2_gram4 : Tree 12 := .split 0 0x0 0 5 (93833581701091) box7225_2_gram5 box7225_2_gram8
private theorem box7225_2_gram4_checked : box7225_2_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_2_gram4_run box7225_2_gram4_left_eq box7225_2_gram4_right_eq box7225_2_gram5_checked box7225_2_gram8_checked

def box7225_2_gram2 : Tree 12 := .split 22 0x826121303261a32121303210b286213032107261326121303210826565828261326121303210326121303210 3 10 (-109512001932725) box7225_2_gram3 box7225_2_gram4
private theorem box7225_2_gram2_checked : box7225_2_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_2_gram2_run box7225_2_gram2_left_eq box7225_2_gram2_right_eq box7225_2_gram3_checked box7225_2_gram4_checked

def box7225_2_gram0 : Tree 12 := .split 9 0x21303210506232612130b586726332614031 3 5 (-110324860391599) box7225_2_gram1 box7225_2_gram2
private theorem box7225_2_gram0_checked : box7225_2_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_2_start = true :=
  Tree.checkToFrom_split_eq box7225_2_gram0_run box7225_2_gram0_left_eq box7225_2_gram0_right_eq box7225_2_gram1_checked box7225_2_gram2_checked

def box7225_2 : CoherenceTree 12 := .box box7225_2_gram0

theorem box7225_2_checked : box7225_2.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box7225_2_gram0)
    box7225_2_start_eq box7225_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
