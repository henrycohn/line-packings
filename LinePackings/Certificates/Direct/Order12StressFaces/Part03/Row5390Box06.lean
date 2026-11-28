module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box5390_6_start : Option (Grid 12) := box5390_6_startRows.map Grid.ofRows
private theorem box5390_6_start_eq : (some (angleStart row5390Pattern row5390Cuts (207482242207841, 207851678114774))) = box5390_6_start := by decide +kernel

private def box5390_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_start.bind (run row5390Orientation.signs 8 0x32612130321065a776b3326121303210b7a8b163516332612130))).map Grid.toRows)
private def box5390_6_gram0_run0 : Option (Grid 12) := box5390_6_gram0_run0Rows.map Grid.ofRows
private theorem box5390_6_gram0_run0_eq : (box5390_6_start.bind (run row5390Orientation.signs 8 0x32612130321065a776b3326121303210b7a8b163516332612130)) = box5390_6_gram0_run0 := by decide +kernel

private def box5390_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram0_run0.bind (run row5390Orientation.signs 5 0x32612130321065a776b3))).map Grid.toRows)
private def box5390_6_gram0_run8 : Option (Grid 12) := box5390_6_gram0_run8Rows.map Grid.ofRows
private theorem box5390_6_gram0_run8_eq : (box5390_6_gram0_run0.bind (run row5390Orientation.signs 5 0x32612130321065a776b3)) = box5390_6_gram0_run8 := by decide +kernel

private theorem box5390_6_gram0_run : box5390_6_start.bind (run row5390Orientation.signs 13 0x32612130321065a776b3326121303210b7a8b163516332612130) = box5390_6_gram0_run8 :=
  run_from_eq row5390Orientation.signs 8 5 0x32612130321065a776b3326121303210b7a8b163516332612130 box5390_6_gram0_run0_eq (box5390_6_gram0_run8_eq)

private def box5390_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_6_gram0_run8 0 0 5 6 (111903146075163) false).map Grid.toRows)
private def box5390_6_gram0_left : Option (Grid 12) := box5390_6_gram0_leftRows.map Grid.ofRows
private theorem box5390_6_gram0_left_eq : splitChild? row5390Orientation.signs box5390_6_gram0_run8 0 0 5 6 (111903146075163) false = box5390_6_gram0_left := by decide +kernel

private def box5390_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_6_gram0_run8 0 0 5 6 (111903146075163) true).map Grid.toRows)
private def box5390_6_gram0_right : Option (Grid 12) := box5390_6_gram0_rightRows.map Grid.ofRows
private theorem box5390_6_gram0_right_eq : splitChild? row5390Orientation.signs box5390_6_gram0_run8 0 0 5 6 (111903146075163) true = box5390_6_gram0_right := by decide +kernel

private def box5390_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram0_left.bind (run row5390Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box5390_6_gram1_run0 : Option (Grid 12) := box5390_6_gram1_run0Rows.map Grid.ofRows
private theorem box5390_6_gram1_run0_eq : (box5390_6_gram0_left.bind (run row5390Orientation.signs 3 0x321021303210)) = box5390_6_gram1_run0 := by decide +kernel

private theorem box5390_6_gram1_run : box5390_6_gram0_left.bind (run row5390Orientation.signs 3 0x321021303210) = box5390_6_gram1_run0 :=
  box5390_6_gram1_run0_eq

private def box5390_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_6_gram1_run0 0 0 6 7 (106630245710070) false).map Grid.toRows)
private def box5390_6_gram1_left : Option (Grid 12) := box5390_6_gram1_leftRows.map Grid.ofRows
private theorem box5390_6_gram1_left_eq : splitChild? row5390Orientation.signs box5390_6_gram1_run0 0 0 6 7 (106630245710070) false = box5390_6_gram1_left := by decide +kernel

private def box5390_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_6_gram1_run0 0 0 6 7 (106630245710070) true).map Grid.toRows)
private def box5390_6_gram1_right : Option (Grid 12) := box5390_6_gram1_rightRows.map Grid.ofRows
private theorem box5390_6_gram1_right_eq : splitChild? row5390Orientation.signs box5390_6_gram1_run0 0 0 6 7 (106630245710070) true = box5390_6_gram1_right := by decide +kernel

private theorem box5390_6_gram2_run : box5390_6_gram1_left.bind (run row5390Orientation.signs 0 0x0) = box5390_6_gram1_left :=
  run_from_zero row5390Orientation.signs 0 box5390_6_gram1_left

private def box5390_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_6_gram1_left 0 0 5 6 (68154432469706) false).map Grid.toRows)
private def box5390_6_gram2_left : Option (Grid 12) := box5390_6_gram2_leftRows.map Grid.ofRows
private theorem box5390_6_gram2_left_eq : splitChild? row5390Orientation.signs box5390_6_gram1_left 0 0 5 6 (68154432469706) false = box5390_6_gram2_left := by decide +kernel

private def box5390_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_6_gram1_left 0 0 5 6 (68154432469706) true).map Grid.toRows)
private def box5390_6_gram2_right : Option (Grid 12) := box5390_6_gram2_rightRows.map Grid.ofRows
private theorem box5390_6_gram2_right_eq : splitChild? row5390Orientation.signs box5390_6_gram1_left 0 0 5 6 (68154432469706) true = box5390_6_gram2_right := by decide +kernel

private def box5390_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram2_left.bind (run row5390Orientation.signs 8 0xb25353b2b562b362b652b35232b5b265))).map Grid.toRows)
private def box5390_6_gram3_run0 : Option (Grid 12) := box5390_6_gram3_run0Rows.map Grid.ofRows
private theorem box5390_6_gram3_run0_eq : (box5390_6_gram2_left.bind (run row5390Orientation.signs 8 0xb25353b2b562b362b652b35232b5b265)) = box5390_6_gram3_run0 := by decide +kernel

private theorem box5390_6_gram3_run : box5390_6_gram2_left.bind (run row5390Orientation.signs 8 0xb25353b2b562b362b652b35232b5b265) = box5390_6_gram3_run0 :=
  box5390_6_gram3_run0_eq

def box5390_6_gram3 : Tree 12 := .close 8 0xb25353b2b562b362b652b35232b5b265
private theorem box5390_6_gram3_checked : box5390_6_gram3.checkToFrom row5390Orientation.signs (fun _ => false) box5390_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box5390_6_gram3_run (by decide +kernel)

private def box5390_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram2_right.bind (run row5390Orientation.signs 8 0x5162b0625062603232102130321082b52130857632b59365b265))).map Grid.toRows)
private def box5390_6_gram4_run0 : Option (Grid 12) := box5390_6_gram4_run0Rows.map Grid.ofRows
private theorem box5390_6_gram4_run0_eq : (box5390_6_gram2_right.bind (run row5390Orientation.signs 8 0x5162b0625062603232102130321082b52130857632b59365b265)) = box5390_6_gram4_run0 := by decide +kernel

private def box5390_6_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram4_run0.bind (run row5390Orientation.signs 5 0x5162b062506260323210))).map Grid.toRows)
private def box5390_6_gram4_run8 : Option (Grid 12) := box5390_6_gram4_run8Rows.map Grid.ofRows
private theorem box5390_6_gram4_run8_eq : (box5390_6_gram4_run0.bind (run row5390Orientation.signs 5 0x5162b062506260323210)) = box5390_6_gram4_run8 := by decide +kernel

private theorem box5390_6_gram4_run : box5390_6_gram2_right.bind (run row5390Orientation.signs 13 0x5162b0625062603232102130321082b52130857632b59365b265) = box5390_6_gram4_run8 :=
  run_from_eq row5390Orientation.signs 8 5 0x5162b0625062603232102130321082b52130857632b59365b265 box5390_6_gram4_run0_eq (box5390_6_gram4_run8_eq)

private def box5390_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_6_gram4_run8 0 0 6 7 (67614213055206) false).map Grid.toRows)
private def box5390_6_gram4_left : Option (Grid 12) := box5390_6_gram4_leftRows.map Grid.ofRows
private theorem box5390_6_gram4_left_eq : splitChild? row5390Orientation.signs box5390_6_gram4_run8 0 0 6 7 (67614213055206) false = box5390_6_gram4_left := by decide +kernel

private def box5390_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_6_gram4_run8 0 0 6 7 (67614213055206) true).map Grid.toRows)
private def box5390_6_gram4_right : Option (Grid 12) := box5390_6_gram4_rightRows.map Grid.ofRows
private theorem box5390_6_gram4_right_eq : splitChild? row5390Orientation.signs box5390_6_gram4_run8 0 0 6 7 (67614213055206) true = box5390_6_gram4_right := by decide +kernel

private def box5390_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram4_left.bind (run row5390Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5390_6_gram5_run0 : Option (Grid 12) := box5390_6_gram5_run0Rows.map Grid.ofRows
private theorem box5390_6_gram5_run0_eq : (box5390_6_gram4_left.bind (run row5390Orientation.signs 2 0x20636072)) = box5390_6_gram5_run0 := by decide +kernel

private theorem box5390_6_gram5_run : box5390_6_gram4_left.bind (run row5390Orientation.signs 2 0x20636072) = box5390_6_gram5_run0 :=
  box5390_6_gram5_run0_eq

def box5390_6_gram5 : Tree 12 := .close 2 0x20636072
private theorem box5390_6_gram5_checked : box5390_6_gram5.checkToFrom row5390Orientation.signs (fun _ => false) box5390_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box5390_6_gram5_run (by decide +kernel)

private def box5390_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram4_right.bind (run row5390Orientation.signs 8 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165a09290729561b7505130a2b797a5b162b06250629561b7508276b76590636072))).map Grid.toRows)
private def box5390_6_gram6_run0 : Option (Grid 12) := box5390_6_gram6_run0Rows.map Grid.ofRows
private theorem box5390_6_gram6_run0_eq : (box5390_6_gram4_right.bind (run row5390Orientation.signs 8 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165a09290729561b7505130a2b797a5b162b06250629561b7508276b76590636072)) = box5390_6_gram6_run0 := by decide +kernel

private def box5390_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram6_run0.bind (run row5390Orientation.signs 8 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165a09290729561b7505130a2b797a5b162))).map Grid.toRows)
private def box5390_6_gram6_run8 : Option (Grid 12) := box5390_6_gram6_run8Rows.map Grid.ofRows
private theorem box5390_6_gram6_run8_eq : (box5390_6_gram6_run0.bind (run row5390Orientation.signs 8 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165a09290729561b7505130a2b797a5b162)) = box5390_6_gram6_run8 := by decide +kernel

private def box5390_6_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram6_run8.bind (run row5390Orientation.signs 8 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165))).map Grid.toRows)
private def box5390_6_gram6_run16 : Option (Grid 12) := box5390_6_gram6_run16Rows.map Grid.ofRows
private theorem box5390_6_gram6_run16_eq : (box5390_6_gram6_run8.bind (run row5390Orientation.signs 8 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165)) = box5390_6_gram6_run16 := by decide +kernel

private def box5390_6_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram6_run16.bind (run row5390Orientation.signs 8 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b0))).map Grid.toRows)
private def box5390_6_gram6_run24 : Option (Grid 12) := box5390_6_gram6_run24Rows.map Grid.ofRows
private theorem box5390_6_gram6_run24_eq : (box5390_6_gram6_run16.bind (run row5390Orientation.signs 8 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b0)) = box5390_6_gram6_run24 := by decide +kernel

private def box5390_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram6_run24.bind (run row5390Orientation.signs 4 0x51a9a18282a1a250))).map Grid.toRows)
private def box5390_6_gram6_run32 : Option (Grid 12) := box5390_6_gram6_run32Rows.map Grid.ofRows
private theorem box5390_6_gram6_run32_eq : (box5390_6_gram6_run24.bind (run row5390Orientation.signs 4 0x51a9a18282a1a250)) = box5390_6_gram6_run32 := by decide +kernel

private theorem box5390_6_gram6_run : box5390_6_gram4_right.bind (run row5390Orientation.signs 36 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165a09290729561b7505130a2b797a5b162b06250629561b7508276b76590636072) = box5390_6_gram6_run32 :=
  run_from_eq row5390Orientation.signs 8 28 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165a09290729561b7505130a2b797a5b162b06250629561b7508276b76590636072 box5390_6_gram6_run0_eq (run_from_eq row5390Orientation.signs 8 20 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165a09290729561b7505130a2b797a5b162 box5390_6_gram6_run8_eq (run_from_eq row5390Orientation.signs 8 12 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165 box5390_6_gram6_run16_eq (run_from_eq row5390Orientation.signs 8 4 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b0 box5390_6_gram6_run24_eq (box5390_6_gram6_run32_eq))))

def box5390_6_gram6 : Tree 12 := .close 36 0x51a9a18282a1a250a1b8a075a153a3b281929872a052a3b09750a12082baa2b7a0b7a295ba759165a09290729561b7505130a2b797a5b162b06250629561b7508276b76590636072
private theorem box5390_6_gram6_checked : box5390_6_gram6.checkToFrom row5390Orientation.signs (fun _ => false) box5390_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box5390_6_gram6_run (by decide +kernel)

def box5390_6_gram4 : Tree 12 := .split 13 0x5162b0625062603232102130321082b52130857632b59365b265 6 7 (67614213055206) box5390_6_gram5 box5390_6_gram6
private theorem box5390_6_gram4_checked : box5390_6_gram4.checkToFrom row5390Orientation.signs (fun _ => false) box5390_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box5390_6_gram4_run box5390_6_gram4_left_eq box5390_6_gram4_right_eq box5390_6_gram5_checked box5390_6_gram6_checked

def box5390_6_gram2 : Tree 12 := .split 0 0x0 5 6 (68154432469706) box5390_6_gram3 box5390_6_gram4
private theorem box5390_6_gram2_checked : box5390_6_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box5390_6_gram2_run box5390_6_gram2_left_eq box5390_6_gram2_right_eq box5390_6_gram3_checked box5390_6_gram4_checked

private def box5390_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram1_right.bind (run row5390Orientation.signs 8 0x8162826186212130321032b5b2a8a295816282618162213095a732b597638672936282b58576b2768276))).map Grid.toRows)
private def box5390_6_gram7_run0 : Option (Grid 12) := box5390_6_gram7_run0Rows.map Grid.ofRows
private theorem box5390_6_gram7_run0_eq : (box5390_6_gram1_right.bind (run row5390Orientation.signs 8 0x8162826186212130321032b5b2a8a295816282618162213095a732b597638672936282b58576b2768276)) = box5390_6_gram7_run0 := by decide +kernel

private def box5390_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram7_run0.bind (run row5390Orientation.signs 8 0x8162826186212130321032b5b2a8a295816282618162213095a7))).map Grid.toRows)
private def box5390_6_gram7_run8 : Option (Grid 12) := box5390_6_gram7_run8Rows.map Grid.ofRows
private theorem box5390_6_gram7_run8_eq : (box5390_6_gram7_run0.bind (run row5390Orientation.signs 8 0x8162826186212130321032b5b2a8a295816282618162213095a7)) = box5390_6_gram7_run8 := by decide +kernel

private def box5390_6_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram7_run8.bind (run row5390Orientation.signs 5 0x81628261862121303210))).map Grid.toRows)
private def box5390_6_gram7_run16 : Option (Grid 12) := box5390_6_gram7_run16Rows.map Grid.ofRows
private theorem box5390_6_gram7_run16_eq : (box5390_6_gram7_run8.bind (run row5390Orientation.signs 5 0x81628261862121303210)) = box5390_6_gram7_run16 := by decide +kernel

private theorem box5390_6_gram7_run : box5390_6_gram1_right.bind (run row5390Orientation.signs 21 0x8162826186212130321032b5b2a8a295816282618162213095a732b597638672936282b58576b2768276) = box5390_6_gram7_run16 :=
  run_from_eq row5390Orientation.signs 8 13 0x8162826186212130321032b5b2a8a295816282618162213095a732b597638672936282b58576b2768276 box5390_6_gram7_run0_eq (run_from_eq row5390Orientation.signs 8 5 0x8162826186212130321032b5b2a8a295816282618162213095a7 box5390_6_gram7_run8_eq (box5390_6_gram7_run16_eq))

def box5390_6_gram7 : Tree 12 := .close 21 0x8162826186212130321032b5b2a8a295816282618162213095a732b597638672936282b58576b2768276
private theorem box5390_6_gram7_checked : box5390_6_gram7.checkToFrom row5390Orientation.signs (fun _ => false) box5390_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box5390_6_gram7_run (by decide +kernel)

def box5390_6_gram1 : Tree 12 := .split 3 0x321021303210 6 7 (106630245710070) box5390_6_gram2 box5390_6_gram7
private theorem box5390_6_gram1_checked : box5390_6_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5390_6_gram1_run box5390_6_gram1_left_eq box5390_6_gram1_right_eq box5390_6_gram2_checked box5390_6_gram7_checked

private def box5390_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram0_right.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210))).map Grid.toRows)
private def box5390_6_gram8_run0 : Option (Grid 12) := box5390_6_gram8_run0Rows.map Grid.ofRows
private theorem box5390_6_gram8_run0_eq : (box5390_6_gram0_right.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210)) = box5390_6_gram8_run0 := by decide +kernel

private def box5390_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram8_run0.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a295))).map Grid.toRows)
private def box5390_6_gram8_run8 : Option (Grid 12) := box5390_6_gram8_run8Rows.map Grid.ofRows
private theorem box5390_6_gram8_run8_eq : (box5390_6_gram8_run0.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a295)) = box5390_6_gram8_run8 := by decide +kernel

private def box5390_6_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_6_gram8_run8.bind (run row5390Orientation.signs 5 0xa095a075907590635062))).map Grid.toRows)
private def box5390_6_gram8_run16 : Option (Grid 12) := box5390_6_gram8_run16Rows.map Grid.ofRows
private theorem box5390_6_gram8_run16_eq : (box5390_6_gram8_run8.bind (run row5390Orientation.signs 5 0xa095a075907590635062)) = box5390_6_gram8_run16 := by decide +kernel

private theorem box5390_6_gram8_run : box5390_6_gram0_right.bind (run row5390Orientation.signs 21 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210) = box5390_6_gram8_run16 :=
  run_from_eq row5390Orientation.signs 8 13 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210 box5390_6_gram8_run0_eq (run_from_eq row5390Orientation.signs 8 5 0xa095a075907590635062a052603295615130321065a797a5a295 box5390_6_gram8_run8_eq (box5390_6_gram8_run16_eq))

def box5390_6_gram8 : Tree 12 := .close 21 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210
private theorem box5390_6_gram8_checked : box5390_6_gram8.checkToFrom row5390Orientation.signs (fun _ => false) box5390_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_6_gram8_run (by decide +kernel)

def box5390_6_gram0 : Tree 12 := .split 13 0x32612130321065a776b3326121303210b7a8b163516332612130 5 6 (111903146075163) box5390_6_gram1 box5390_6_gram8
private theorem box5390_6_gram0_checked : box5390_6_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_6_start = true :=
  Tree.checkToFrom_split_eq box5390_6_gram0_run box5390_6_gram0_left_eq box5390_6_gram0_right_eq box5390_6_gram1_checked box5390_6_gram8_checked

def box5390_6 : CoherenceTree 12 := .box box5390_6_gram0

theorem box5390_6_checked : box5390_6.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box5390_6_gram0)
    box5390_6_start_eq box5390_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
