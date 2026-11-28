module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box5125_7_start : Option (Grid 12) := box5125_7_startRows.map Grid.ofRows
private theorem box5125_7_start_eq : (some (angleStart row5125Pattern row5125Cuts (206373934487043, 206743370393976))) = box5125_7_start := by decide +kernel

private def box5125_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_start.bind (run row5125Orientation.signs 8 0x4371403121303210714343713261217021303210a17451637143))).map Grid.toRows)
private def box5125_7_gram0_run0 : Option (Grid 12) := box5125_7_gram0_run0Rows.map Grid.ofRows
private theorem box5125_7_gram0_run0_eq : (box5125_7_start.bind (run row5125Orientation.signs 8 0x4371403121303210714343713261217021303210a17451637143)) = box5125_7_gram0_run0 := by decide +kernel

private def box5125_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram0_run0.bind (run row5125Orientation.signs 5 0x43714031213032107143))).map Grid.toRows)
private def box5125_7_gram0_run8 : Option (Grid 12) := box5125_7_gram0_run8Rows.map Grid.ofRows
private theorem box5125_7_gram0_run8_eq : (box5125_7_gram0_run0.bind (run row5125Orientation.signs 5 0x43714031213032107143)) = box5125_7_gram0_run8 := by decide +kernel

private theorem box5125_7_gram0_run : box5125_7_start.bind (run row5125Orientation.signs 13 0x4371403121303210714343713261217021303210a17451637143) = box5125_7_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x4371403121303210714343713261217021303210a17451637143 box5125_7_gram0_run0_eq (box5125_7_gram0_run8_eq)

private def box5125_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram0_run8 0 0 6 9 (-113944985933378) false).map Grid.toRows)
private def box5125_7_gram0_left : Option (Grid 12) := box5125_7_gram0_leftRows.map Grid.ofRows
private theorem box5125_7_gram0_left_eq : splitChild? row5125Orientation.signs box5125_7_gram0_run8 0 0 6 9 (-113944985933378) false = box5125_7_gram0_left := by decide +kernel

private def box5125_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram0_run8 0 0 6 9 (-113944985933378) true).map Grid.toRows)
private def box5125_7_gram0_right : Option (Grid 12) := box5125_7_gram0_rightRows.map Grid.ofRows
private theorem box5125_7_gram0_right_eq : splitChild? row5125Orientation.signs box5125_7_gram0_run8 0 0 6 9 (-113944985933378) true = box5125_7_gram0_right := by decide +kernel

private def box5125_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram0_left.bind (run row5125Orientation.signs 8 0x2130421032105062603232612130321032612130321032612130a695326121303210))).map Grid.toRows)
private def box5125_7_gram1_run0 : Option (Grid 12) := box5125_7_gram1_run0Rows.map Grid.ofRows
private theorem box5125_7_gram1_run0_eq : (box5125_7_gram0_left.bind (run row5125Orientation.signs 8 0x2130421032105062603232612130321032612130321032612130a695326121303210)) = box5125_7_gram1_run0 := by decide +kernel

private def box5125_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram1_run0.bind (run row5125Orientation.signs 8 0x213042103210506260323261213032103261))).map Grid.toRows)
private def box5125_7_gram1_run8 : Option (Grid 12) := box5125_7_gram1_run8Rows.map Grid.ofRows
private theorem box5125_7_gram1_run8_eq : (box5125_7_gram1_run0.bind (run row5125Orientation.signs 8 0x213042103210506260323261213032103261)) = box5125_7_gram1_run8 := by decide +kernel

private def box5125_7_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram1_run8.bind (run row5125Orientation.signs 1 0x2130))).map Grid.toRows)
private def box5125_7_gram1_run16 : Option (Grid 12) := box5125_7_gram1_run16Rows.map Grid.ofRows
private theorem box5125_7_gram1_run16_eq : (box5125_7_gram1_run8.bind (run row5125Orientation.signs 1 0x2130)) = box5125_7_gram1_run16 := by decide +kernel

private theorem box5125_7_gram1_run : box5125_7_gram0_left.bind (run row5125Orientation.signs 17 0x2130421032105062603232612130321032612130321032612130a695326121303210) = box5125_7_gram1_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x2130421032105062603232612130321032612130321032612130a695326121303210 box5125_7_gram1_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x213042103210506260323261213032103261 box5125_7_gram1_run8_eq (box5125_7_gram1_run16_eq))

private def box5125_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram1_run16 0 0 10 11 (95062198068473) false).map Grid.toRows)
private def box5125_7_gram1_left : Option (Grid 12) := box5125_7_gram1_leftRows.map Grid.ofRows
private theorem box5125_7_gram1_left_eq : splitChild? row5125Orientation.signs box5125_7_gram1_run16 0 0 10 11 (95062198068473) false = box5125_7_gram1_left := by decide +kernel

private def box5125_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram1_run16 0 0 10 11 (95062198068473) true).map Grid.toRows)
private def box5125_7_gram1_right : Option (Grid 12) := box5125_7_gram1_rightRows.map Grid.ofRows
private theorem box5125_7_gram1_right_eq : splitChild? row5125Orientation.signs box5125_7_gram1_run16 0 0 10 11 (95062198068473) true = box5125_7_gram1_right := by decide +kernel

private def box5125_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram1_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_7_gram2_run0 : Option (Grid 12) := box5125_7_gram2_run0Rows.map Grid.ofRows
private theorem box5125_7_gram2_run0_eq : (box5125_7_gram1_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_7_gram2_run0 := by decide +kernel

private theorem box5125_7_gram2_run : box5125_7_gram1_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_7_gram2_run0 :=
  box5125_7_gram2_run0_eq

private def box5125_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram2_run0 0 0 6 9 (-160344178163677) false).map Grid.toRows)
private def box5125_7_gram2_left : Option (Grid 12) := box5125_7_gram2_leftRows.map Grid.ofRows
private theorem box5125_7_gram2_left_eq : splitChild? row5125Orientation.signs box5125_7_gram2_run0 0 0 6 9 (-160344178163677) false = box5125_7_gram2_left := by decide +kernel

private def box5125_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram2_run0 0 0 6 9 (-160344178163677) true).map Grid.toRows)
private def box5125_7_gram2_right : Option (Grid 12) := box5125_7_gram2_rightRows.map Grid.ofRows
private theorem box5125_7_gram2_right_eq : splitChild? row5125Orientation.signs box5125_7_gram2_run0 0 0 6 9 (-160344178163677) true = box5125_7_gram2_right := by decide +kernel

private def box5125_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9))).map Grid.toRows)
private def box5125_7_gram3_run0 : Option (Grid 12) := box5125_7_gram3_run0Rows.map Grid.ofRows
private theorem box5125_7_gram3_run0_eq : (box5125_7_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9)) = box5125_7_gram3_run0 := by decide +kernel

private theorem box5125_7_gram3_run : box5125_7_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9) = box5125_7_gram3_run0 :=
  box5125_7_gram3_run0_eq

def box5125_7_gram3 : Tree 12 := .close 2 0x976576b9
private theorem box5125_7_gram3_checked : box5125_7_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_7_gram3_run (by decide +kernel)

private def box5125_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram2_right.bind (run row5125Orientation.signs 2 0x659776b9))).map Grid.toRows)
private def box5125_7_gram4_run0 : Option (Grid 12) := box5125_7_gram4_run0Rows.map Grid.ofRows
private theorem box5125_7_gram4_run0_eq : (box5125_7_gram2_right.bind (run row5125Orientation.signs 2 0x659776b9)) = box5125_7_gram4_run0 := by decide +kernel

private theorem box5125_7_gram4_run : box5125_7_gram2_right.bind (run row5125Orientation.signs 2 0x659776b9) = box5125_7_gram4_run0 :=
  box5125_7_gram4_run0_eq

private def box5125_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram4_run0 0 0 10 11 (58104399770626) false).map Grid.toRows)
private def box5125_7_gram4_left : Option (Grid 12) := box5125_7_gram4_leftRows.map Grid.ofRows
private theorem box5125_7_gram4_left_eq : splitChild? row5125Orientation.signs box5125_7_gram4_run0 0 0 10 11 (58104399770626) false = box5125_7_gram4_left := by decide +kernel

private def box5125_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram4_run0 0 0 10 11 (58104399770626) true).map Grid.toRows)
private def box5125_7_gram4_right : Option (Grid 12) := box5125_7_gram4_rightRows.map Grid.ofRows
private theorem box5125_7_gram4_right_eq : splitChild? row5125Orientation.signs box5125_7_gram4_run0 0 0 10 11 (58104399770626) true = box5125_7_gram4_right := by decide +kernel

private def box5125_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram4_left.bind (run row5125Orientation.signs 2 0xa6b9a6b5))).map Grid.toRows)
private def box5125_7_gram5_run0 : Option (Grid 12) := box5125_7_gram5_run0Rows.map Grid.ofRows
private theorem box5125_7_gram5_run0_eq : (box5125_7_gram4_left.bind (run row5125Orientation.signs 2 0xa6b9a6b5)) = box5125_7_gram5_run0 := by decide +kernel

private theorem box5125_7_gram5_run : box5125_7_gram4_left.bind (run row5125Orientation.signs 2 0xa6b9a6b5) = box5125_7_gram5_run0 :=
  box5125_7_gram5_run0_eq

def box5125_7_gram5 : Tree 12 := .close 2 0xa6b9a6b5
private theorem box5125_7_gram5_checked : box5125_7_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_7_gram5_run (by decide +kernel)

private def box5125_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram4_right.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b576a5a2959875a675b365b265926565735063657285ba76b964b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_7_gram6_run0 : Option (Grid 12) := box5125_7_gram6_run0Rows.map Grid.ofRows
private theorem box5125_7_gram6_run0_eq : (box5125_7_gram4_right.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b576a5a2959875a675b365b265926565735063657285ba76b964b9b7a9b5a9b4a9)) = box5125_7_gram6_run0 := by decide +kernel

private def box5125_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram6_run0.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b576a5a2959875a675b365b26592656573))).map Grid.toRows)
private def box5125_7_gram6_run8 : Option (Grid 12) := box5125_7_gram6_run8Rows.map Grid.ofRows
private theorem box5125_7_gram6_run8_eq : (box5125_7_gram6_run0.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b576a5a2959875a675b365b26592656573)) = box5125_7_gram6_run8 := by decide +kernel

private def box5125_7_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram6_run8.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b5))).map Grid.toRows)
private def box5125_7_gram6_run16 : Option (Grid 12) := box5125_7_gram6_run16Rows.map Grid.ofRows
private theorem box5125_7_gram6_run16_eq : (box5125_7_gram6_run8.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b5)) = box5125_7_gram6_run16 := by decide +kernel

private def box5125_7_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram6_run16.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b9))).map Grid.toRows)
private def box5125_7_gram6_run24 : Option (Grid 12) := box5125_7_gram6_run24Rows.map Grid.ofRows
private theorem box5125_7_gram6_run24_eq : (box5125_7_gram6_run16.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b9)) = box5125_7_gram6_run24 := by decide +kernel

private def box5125_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram6_run24.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062))).map Grid.toRows)
private def box5125_7_gram6_run32 : Option (Grid 12) := box5125_7_gram6_run32Rows.map Grid.ofRows
private theorem box5125_7_gram6_run32_eq : (box5125_7_gram6_run24.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062)) = box5125_7_gram6_run32 := by decide +kernel

private def box5125_7_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram6_run32.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b0658065))).map Grid.toRows)
private def box5125_7_gram6_run40 : Option (Grid 12) := box5125_7_gram6_run40Rows.map Grid.ofRows
private theorem box5125_7_gram6_run40_eq : (box5125_7_gram6_run32.bind (run row5125Orientation.signs 8 0x40a6a486a086a07686b5a0b576a5b0856085b0658065)) = box5125_7_gram6_run40 := by decide +kernel

private def box5125_7_gram6_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram6_run40.bind (run row5125Orientation.signs 3 0x40a6a486a086))).map Grid.toRows)
private def box5125_7_gram6_run48 : Option (Grid 12) := box5125_7_gram6_run48Rows.map Grid.ofRows
private theorem box5125_7_gram6_run48_eq : (box5125_7_gram6_run40.bind (run row5125Orientation.signs 3 0x40a6a486a086)) = box5125_7_gram6_run48 := by decide +kernel

private theorem box5125_7_gram6_run : box5125_7_gram4_right.bind (run row5125Orientation.signs 51 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b576a5a2959875a675b365b265926565735063657285ba76b964b9b7a9b5a9b4a9) = box5125_7_gram6_run48 :=
  run_from_eq row5125Orientation.signs 8 43 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b576a5a2959875a675b365b265926565735063657285ba76b964b9b7a9b5a9b4a9 box5125_7_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 35 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b576a5a2959875a675b365b26592656573 box5125_7_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 27 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b5 box5125_7_gram6_run16_eq (run_from_eq row5125Orientation.signs 8 19 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b9 box5125_7_gram6_run24_eq (run_from_eq row5125Orientation.signs 8 11 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062 box5125_7_gram6_run32_eq (run_from_eq row5125Orientation.signs 8 3 0x40a6a486a086a07686b5a0b576a5b0856085b0658065 box5125_7_gram6_run40_eq (box5125_7_gram6_run48_eq))))))

def box5125_7_gram6 : Tree 12 := .close 51 0x40a6a486a086a07686b5a0b576a5b0856085b065806580946473b06390637063506380625062a052603232414031432196ba86baa6b943b993b7659798a64296b37686b582b576a5a2959875a675b365b265926565735063657285ba76b964b9b7a9b5a9b4a9
private theorem box5125_7_gram6_checked : box5125_7_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_7_gram6_run (by decide +kernel)

def box5125_7_gram4 : Tree 12 := .split 2 0x659776b9 10 11 (58104399770626) box5125_7_gram5 box5125_7_gram6
private theorem box5125_7_gram4_checked : box5125_7_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_7_gram4_run box5125_7_gram4_left_eq box5125_7_gram4_right_eq box5125_7_gram5_checked box5125_7_gram6_checked

def box5125_7_gram2 : Tree 12 := .split 1 0xb7a5 6 9 (-160344178163677) box5125_7_gram3 box5125_7_gram4
private theorem box5125_7_gram2_checked : box5125_7_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_7_gram2_run box5125_7_gram2_left_eq box5125_7_gram2_right_eq box5125_7_gram3_checked box5125_7_gram4_checked

private def box5125_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_7_gram7_run0 : Option (Grid 12) := box5125_7_gram7_run0Rows.map Grid.ofRows
private theorem box5125_7_gram7_run0_eq : (box5125_7_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_7_gram7_run0 := by decide +kernel

private def box5125_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram7_run0.bind (run row5125Orientation.signs 6 0x104343724072324140314320))).map Grid.toRows)
private def box5125_7_gram7_run8 : Option (Grid 12) := box5125_7_gram7_run8Rows.map Grid.ofRows
private theorem box5125_7_gram7_run8_eq : (box5125_7_gram7_run0.bind (run row5125Orientation.signs 6 0x104343724072324140314320)) = box5125_7_gram7_run8 := by decide +kernel

private theorem box5125_7_gram7_run : box5125_7_gram1_right.bind (run row5125Orientation.signs 14 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9) = box5125_7_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9 box5125_7_gram7_run0_eq (box5125_7_gram7_run8_eq)

def box5125_7_gram7 : Tree 12 := .close 14 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_7_gram7_checked : box5125_7_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_7_gram7_run (by decide +kernel)

def box5125_7_gram1 : Tree 12 := .split 17 0x2130421032105062603232612130321032612130321032612130a695326121303210 10 11 (95062198068473) box5125_7_gram2 box5125_7_gram7
private theorem box5125_7_gram1_checked : box5125_7_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_7_gram1_run box5125_7_gram1_left_eq box5125_7_gram1_right_eq box5125_7_gram2_checked box5125_7_gram7_checked

private def box5125_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram0_right.bind (run row5125Orientation.signs 8 0x421032107621213032106032326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5125_7_gram8_run0 : Option (Grid 12) := box5125_7_gram8_run0Rows.map Grid.ofRows
private theorem box5125_7_gram8_run0_eq : (box5125_7_gram0_right.bind (run row5125Orientation.signs 8 0x421032107621213032106032326121303210326121303210326121303210326121303210)) = box5125_7_gram8_run0 := by decide +kernel

private def box5125_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram8_run0.bind (run row5125Orientation.signs 8 0x4210321076212130321060323261213032103261))).map Grid.toRows)
private def box5125_7_gram8_run8 : Option (Grid 12) := box5125_7_gram8_run8Rows.map Grid.ofRows
private theorem box5125_7_gram8_run8_eq : (box5125_7_gram8_run0.bind (run row5125Orientation.signs 8 0x4210321076212130321060323261213032103261)) = box5125_7_gram8_run8 := by decide +kernel

private def box5125_7_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram8_run8.bind (run row5125Orientation.signs 2 0x42103210))).map Grid.toRows)
private def box5125_7_gram8_run16 : Option (Grid 12) := box5125_7_gram8_run16Rows.map Grid.ofRows
private theorem box5125_7_gram8_run16_eq : (box5125_7_gram8_run8.bind (run row5125Orientation.signs 2 0x42103210)) = box5125_7_gram8_run16 := by decide +kernel

private theorem box5125_7_gram8_run : box5125_7_gram0_right.bind (run row5125Orientation.signs 18 0x421032107621213032106032326121303210326121303210326121303210326121303210) = box5125_7_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x421032107621213032106032326121303210326121303210326121303210326121303210 box5125_7_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x4210321076212130321060323261213032103261 box5125_7_gram8_run8_eq (box5125_7_gram8_run16_eq))

private def box5125_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram8_run16 0 0 10 11 (95062198068473) false).map Grid.toRows)
private def box5125_7_gram8_left : Option (Grid 12) := box5125_7_gram8_leftRows.map Grid.ofRows
private theorem box5125_7_gram8_left_eq : splitChild? row5125Orientation.signs box5125_7_gram8_run16 0 0 10 11 (95062198068473) false = box5125_7_gram8_left := by decide +kernel

private def box5125_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram8_run16 0 0 10 11 (95062198068473) true).map Grid.toRows)
private def box5125_7_gram8_right : Option (Grid 12) := box5125_7_gram8_rightRows.map Grid.ofRows
private theorem box5125_7_gram8_right_eq : splitChild? row5125Orientation.signs box5125_7_gram8_run16 0 0 10 11 (95062198068473) true = box5125_7_gram8_right := by decide +kernel

private def box5125_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_7_gram9_run0 : Option (Grid 12) := box5125_7_gram9_run0Rows.map Grid.ofRows
private theorem box5125_7_gram9_run0_eq : (box5125_7_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_7_gram9_run0 := by decide +kernel

private theorem box5125_7_gram9_run : box5125_7_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_7_gram9_run0 :=
  box5125_7_gram9_run0_eq

private def box5125_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram9_run0 0 0 6 9 (-67545793703079) false).map Grid.toRows)
private def box5125_7_gram9_left : Option (Grid 12) := box5125_7_gram9_leftRows.map Grid.ofRows
private theorem box5125_7_gram9_left_eq : splitChild? row5125Orientation.signs box5125_7_gram9_run0 0 0 6 9 (-67545793703079) false = box5125_7_gram9_left := by decide +kernel

private def box5125_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram9_run0 0 0 6 9 (-67545793703079) true).map Grid.toRows)
private def box5125_7_gram9_right : Option (Grid 12) := box5125_7_gram9_rightRows.map Grid.ofRows
private theorem box5125_7_gram9_right_eq : splitChild? row5125Orientation.signs box5125_7_gram9_run0 0 0 6 9 (-67545793703079) true = box5125_7_gram9_right := by decide +kernel

private def box5125_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695))).map Grid.toRows)
private def box5125_7_gram10_run0 : Option (Grid 12) := box5125_7_gram10_run0Rows.map Grid.ofRows
private theorem box5125_7_gram10_run0_eq : (box5125_7_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695)) = box5125_7_gram10_run0 := by decide +kernel

private theorem box5125_7_gram10_run : box5125_7_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695) = box5125_7_gram10_run0 :=
  box5125_7_gram10_run0_eq

private def box5125_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram10_run0 0 0 10 11 (58104399770626) false).map Grid.toRows)
private def box5125_7_gram10_left : Option (Grid 12) := box5125_7_gram10_leftRows.map Grid.ofRows
private theorem box5125_7_gram10_left_eq : splitChild? row5125Orientation.signs box5125_7_gram10_run0 0 0 10 11 (58104399770626) false = box5125_7_gram10_left := by decide +kernel

private def box5125_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram10_run0 0 0 10 11 (58104399770626) true).map Grid.toRows)
private def box5125_7_gram10_right : Option (Grid 12) := box5125_7_gram10_rightRows.map Grid.ofRows
private theorem box5125_7_gram10_right_eq : splitChild? row5125Orientation.signs box5125_7_gram10_run0 0 0 10 11 (58104399770626) true = box5125_7_gram10_right := by decide +kernel

private def box5125_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram10_left.bind (run row5125Orientation.signs 8 0x51b991b651b691a661b5b165b1945194917471646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_7_gram11_run0 : Option (Grid 12) := box5125_7_gram11_run0Rows.map Grid.ofRows
private theorem box5125_7_gram11_run0_eq : (box5125_7_gram10_left.bind (run row5125Orientation.signs 8 0x51b991b651b691a661b5b165b1945194917471646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9)) = box5125_7_gram11_run0 := by decide +kernel

private def box5125_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram11_run0.bind (run row5125Orientation.signs 8 0x51b991b651b691a661b5b165b1945194917471646473b173a17374b964b965a9b48791a6))).map Grid.toRows)
private def box5125_7_gram11_run8 : Option (Grid 12) := box5125_7_gram11_run8Rows.map Grid.ofRows
private theorem box5125_7_gram11_run8_eq : (box5125_7_gram11_run0.bind (run row5125Orientation.signs 8 0x51b991b651b691a661b5b165b1945194917471646473b173a17374b964b965a9b48791a6)) = box5125_7_gram11_run8 := by decide +kernel

private def box5125_7_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram11_run8.bind (run row5125Orientation.signs 8 0x51b991b651b691a661b5b165b194519491747164))).map Grid.toRows)
private def box5125_7_gram11_run16 : Option (Grid 12) := box5125_7_gram11_run16Rows.map Grid.ofRows
private theorem box5125_7_gram11_run16_eq : (box5125_7_gram11_run8.bind (run row5125Orientation.signs 8 0x51b991b651b691a661b5b165b194519491747164)) = box5125_7_gram11_run16 := by decide +kernel

private def box5125_7_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram11_run16.bind (run row5125Orientation.signs 2 0x51b991b6))).map Grid.toRows)
private def box5125_7_gram11_run24 : Option (Grid 12) := box5125_7_gram11_run24Rows.map Grid.ofRows
private theorem box5125_7_gram11_run24_eq : (box5125_7_gram11_run16.bind (run row5125Orientation.signs 2 0x51b991b6)) = box5125_7_gram11_run24 := by decide +kernel

private theorem box5125_7_gram11_run : box5125_7_gram10_left.bind (run row5125Orientation.signs 26 0x51b991b651b691a661b5b165b1945194917471646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9) = box5125_7_gram11_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x51b991b651b691a661b5b165b1945194917471646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9 box5125_7_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x51b991b651b691a661b5b165b1945194917471646473b173a17374b964b965a9b48791a6 box5125_7_gram11_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x51b991b651b691a661b5b165b194519491747164 box5125_7_gram11_run16_eq (box5125_7_gram11_run24_eq)))

def box5125_7_gram11 : Tree 12 := .close 26 0x51b991b651b691a661b5b165b1945194917471646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9
private theorem box5125_7_gram11_checked : box5125_7_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_7_gram11_run (by decide +kernel)

private def box5125_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7a6b9b7a9b4a9))).map Grid.toRows)
private def box5125_7_gram12_run0 : Option (Grid 12) := box5125_7_gram12_run0Rows.map Grid.ofRows
private theorem box5125_7_gram12_run0_eq : (box5125_7_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7a6b9b7a9b4a9)) = box5125_7_gram12_run0 := by decide +kernel

private def box5125_7_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram12_run0.bind (run row5125Orientation.signs 4 0x93b7b39693b7b396))).map Grid.toRows)
private def box5125_7_gram12_run8 : Option (Grid 12) := box5125_7_gram12_run8Rows.map Grid.ofRows
private theorem box5125_7_gram12_run8_eq : (box5125_7_gram12_run0.bind (run row5125Orientation.signs 4 0x93b7b39693b7b396)) = box5125_7_gram12_run8 := by decide +kernel

private theorem box5125_7_gram12_run : box5125_7_gram10_right.bind (run row5125Orientation.signs 12 0x93b7b39693b7b39693b7b39693b7b39693b7a6b9b7a9b4a9) = box5125_7_gram12_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x93b7b39693b7b39693b7b39693b7b39693b7a6b9b7a9b4a9 box5125_7_gram12_run0_eq (box5125_7_gram12_run8_eq)

private def box5125_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram12_run8 0 0 6 9 (-90745389818229) false).map Grid.toRows)
private def box5125_7_gram12_left : Option (Grid 12) := box5125_7_gram12_leftRows.map Grid.ofRows
private theorem box5125_7_gram12_left_eq : splitChild? row5125Orientation.signs box5125_7_gram12_run8 0 0 6 9 (-90745389818229) false = box5125_7_gram12_left := by decide +kernel

private def box5125_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram12_run8 0 0 6 9 (-90745389818229) true).map Grid.toRows)
private def box5125_7_gram12_right : Option (Grid 12) := box5125_7_gram12_rightRows.map Grid.ofRows
private theorem box5125_7_gram12_right_eq : splitChild? row5125Orientation.signs box5125_7_gram12_run8 0 0 6 9 (-90745389818229) true = box5125_7_gram12_right := by decide +kernel

private def box5125_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram12_left.bind (run row5125Orientation.signs 8 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695))).map Grid.toRows)
private def box5125_7_gram13_run0 : Option (Grid 12) := box5125_7_gram13_run0Rows.map Grid.ofRows
private theorem box5125_7_gram13_run0_eq : (box5125_7_gram12_left.bind (run row5125Orientation.signs 8 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695)) = box5125_7_gram13_run0 := by decide +kernel

private def box5125_7_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram13_run0.bind (run row5125Orientation.signs 8 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063))).map Grid.toRows)
private def box5125_7_gram13_run8 : Option (Grid 12) := box5125_7_gram13_run8Rows.map Grid.ofRows
private theorem box5125_7_gram13_run8_eq : (box5125_7_gram13_run0.bind (run row5125Orientation.signs 8 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063)) = box5125_7_gram13_run8 := by decide +kernel

private def box5125_7_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram13_run8.bind (run row5125Orientation.signs 8 0x642142706430642043104210407240314321))).map Grid.toRows)
private def box5125_7_gram13_run16 : Option (Grid 12) := box5125_7_gram13_run16Rows.map Grid.ofRows
private theorem box5125_7_gram13_run16_eq : (box5125_7_gram13_run8.bind (run row5125Orientation.signs 8 0x642142706430642043104210407240314321)) = box5125_7_gram13_run16 := by decide +kernel

private def box5125_7_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram13_run16.bind (run row5125Orientation.signs 1 0x6421))).map Grid.toRows)
private def box5125_7_gram13_run24 : Option (Grid 12) := box5125_7_gram13_run24Rows.map Grid.ofRows
private theorem box5125_7_gram13_run24_eq : (box5125_7_gram13_run16.bind (run row5125Orientation.signs 1 0x6421)) = box5125_7_gram13_run24 := by decide +kernel

private theorem box5125_7_gram13_run : box5125_7_gram12_left.bind (run row5125Orientation.signs 25 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695) = box5125_7_gram13_run24 :=
  run_from_eq row5125Orientation.signs 8 17 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695 box5125_7_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 9 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063 box5125_7_gram13_run8_eq (run_from_eq row5125Orientation.signs 8 1 0x642142706430642043104210407240314321 box5125_7_gram13_run16_eq (box5125_7_gram13_run24_eq)))

def box5125_7_gram13 : Tree 12 := .close 25 0x64214270643064204310421040724031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695
private theorem box5125_7_gram13_checked : box5125_7_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_7_gram13_run (by decide +kernel)

private def box5125_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram12_right.bind (run row5125Orientation.signs 6 0x93a7a396706376b993a7a396))).map Grid.toRows)
private def box5125_7_gram14_run0 : Option (Grid 12) := box5125_7_gram14_run0Rows.map Grid.ofRows
private theorem box5125_7_gram14_run0_eq : (box5125_7_gram12_right.bind (run row5125Orientation.signs 6 0x93a7a396706376b993a7a396)) = box5125_7_gram14_run0 := by decide +kernel

private theorem box5125_7_gram14_run : box5125_7_gram12_right.bind (run row5125Orientation.signs 6 0x93a7a396706376b993a7a396) = box5125_7_gram14_run0 :=
  box5125_7_gram14_run0_eq

private def box5125_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram14_run0 0 0 10 11 (76583298919549) false).map Grid.toRows)
private def box5125_7_gram14_left : Option (Grid 12) := box5125_7_gram14_leftRows.map Grid.ofRows
private theorem box5125_7_gram14_left_eq : splitChild? row5125Orientation.signs box5125_7_gram14_run0 0 0 10 11 (76583298919549) false = box5125_7_gram14_left := by decide +kernel

private def box5125_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram14_run0 0 0 10 11 (76583298919549) true).map Grid.toRows)
private def box5125_7_gram14_right : Option (Grid 12) := box5125_7_gram14_rightRows.map Grid.ofRows
private theorem box5125_7_gram14_right_eq : splitChild? row5125Orientation.signs box5125_7_gram14_run0 0 0 10 11 (76583298919549) true = box5125_7_gram14_right := by decide +kernel

private def box5125_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram14_left.bind (run row5125Orientation.signs 8 0x9184817298ba91a682a59875a26587ba85ba65baa6b9b7a9b5a982b5))).map Grid.toRows)
private def box5125_7_gram15_run0 : Option (Grid 12) := box5125_7_gram15_run0Rows.map Grid.ofRows
private theorem box5125_7_gram15_run0_eq : (box5125_7_gram14_left.bind (run row5125Orientation.signs 8 0x9184817298ba91a682a59875a26587ba85ba65baa6b9b7a9b5a982b5)) = box5125_7_gram15_run0 := by decide +kernel

private def box5125_7_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram15_run0.bind (run row5125Orientation.signs 6 0x9184817298ba91a682a59875))).map Grid.toRows)
private def box5125_7_gram15_run8 : Option (Grid 12) := box5125_7_gram15_run8Rows.map Grid.ofRows
private theorem box5125_7_gram15_run8_eq : (box5125_7_gram15_run0.bind (run row5125Orientation.signs 6 0x9184817298ba91a682a59875)) = box5125_7_gram15_run8 := by decide +kernel

private theorem box5125_7_gram15_run : box5125_7_gram14_left.bind (run row5125Orientation.signs 14 0x9184817298ba91a682a59875a26587ba85ba65baa6b9b7a9b5a982b5) = box5125_7_gram15_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x9184817298ba91a682a59875a26587ba85ba65baa6b9b7a9b5a982b5 box5125_7_gram15_run0_eq (box5125_7_gram15_run8_eq)

def box5125_7_gram15 : Tree 12 := .close 14 0x9184817298ba91a682a59875a26587ba85ba65baa6b9b7a9b5a982b5
private theorem box5125_7_gram15_checked : box5125_7_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box5125_7_gram15_run (by decide +kernel)

private def box5125_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram14_right.bind (run row5125Orientation.signs 8 0x604364314031431043b9b4a964a9a4b893b740b7b396b076b06376b974b964b9b7a9b4a9a4b893a7b396a396))).map Grid.toRows)
private def box5125_7_gram16_run0 : Option (Grid 12) := box5125_7_gram16_run0Rows.map Grid.ofRows
private theorem box5125_7_gram16_run0_eq : (box5125_7_gram14_right.bind (run row5125Orientation.signs 8 0x604364314031431043b9b4a964a9a4b893b740b7b396b076b06376b974b964b9b7a9b4a9a4b893a7b396a396)) = box5125_7_gram16_run0 := by decide +kernel

private def box5125_7_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram16_run0.bind (run row5125Orientation.signs 8 0x604364314031431043b9b4a964a9a4b893b740b7b396b076b06376b9))).map Grid.toRows)
private def box5125_7_gram16_run8 : Option (Grid 12) := box5125_7_gram16_run8Rows.map Grid.ofRows
private theorem box5125_7_gram16_run8_eq : (box5125_7_gram16_run0.bind (run row5125Orientation.signs 8 0x604364314031431043b9b4a964a9a4b893b740b7b396b076b06376b9)) = box5125_7_gram16_run8 := by decide +kernel

private def box5125_7_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram16_run8.bind (run row5125Orientation.signs 6 0x604364314031431043b9b4a9))).map Grid.toRows)
private def box5125_7_gram16_run16 : Option (Grid 12) := box5125_7_gram16_run16Rows.map Grid.ofRows
private theorem box5125_7_gram16_run16_eq : (box5125_7_gram16_run8.bind (run row5125Orientation.signs 6 0x604364314031431043b9b4a9)) = box5125_7_gram16_run16 := by decide +kernel

private theorem box5125_7_gram16_run : box5125_7_gram14_right.bind (run row5125Orientation.signs 22 0x604364314031431043b9b4a964a9a4b893b740b7b396b076b06376b974b964b9b7a9b4a9a4b893a7b396a396) = box5125_7_gram16_run16 :=
  run_from_eq row5125Orientation.signs 8 14 0x604364314031431043b9b4a964a9a4b893b740b7b396b076b06376b974b964b9b7a9b4a9a4b893a7b396a396 box5125_7_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 6 0x604364314031431043b9b4a964a9a4b893b740b7b396b076b06376b9 box5125_7_gram16_run8_eq (box5125_7_gram16_run16_eq))

def box5125_7_gram16 : Tree 12 := .close 22 0x604364314031431043b9b4a964a9a4b893b740b7b396b076b06376b974b964b9b7a9b4a9a4b893a7b396a396
private theorem box5125_7_gram16_checked : box5125_7_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box5125_7_gram16_run (by decide +kernel)

def box5125_7_gram14 : Tree 12 := .split 6 0x93a7a396706376b993a7a396 10 11 (76583298919549) box5125_7_gram15 box5125_7_gram16
private theorem box5125_7_gram14_checked : box5125_7_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box5125_7_gram14_run box5125_7_gram14_left_eq box5125_7_gram14_right_eq box5125_7_gram15_checked box5125_7_gram16_checked

def box5125_7_gram12 : Tree 12 := .split 12 0x93b7b39693b7b39693b7b39693b7b39693b7a6b9b7a9b4a9 6 9 (-90745389818229) box5125_7_gram13 box5125_7_gram14
private theorem box5125_7_gram12_checked : box5125_7_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_7_gram12_run box5125_7_gram12_left_eq box5125_7_gram12_right_eq box5125_7_gram13_checked box5125_7_gram14_checked

def box5125_7_gram10 : Tree 12 := .split 2 0xa697a695 10 11 (58104399770626) box5125_7_gram11 box5125_7_gram12
private theorem box5125_7_gram10_checked : box5125_7_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_7_gram10_run box5125_7_gram10_left_eq box5125_7_gram10_right_eq box5125_7_gram11_checked box5125_7_gram12_checked

private def box5125_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram9_right.bind (run row5125Orientation.signs 2 0xa6979163))).map Grid.toRows)
private def box5125_7_gram17_run0 : Option (Grid 12) := box5125_7_gram17_run0Rows.map Grid.ofRows
private theorem box5125_7_gram17_run0_eq : (box5125_7_gram9_right.bind (run row5125Orientation.signs 2 0xa6979163)) = box5125_7_gram17_run0 := by decide +kernel

private theorem box5125_7_gram17_run : box5125_7_gram9_right.bind (run row5125Orientation.signs 2 0xa6979163) = box5125_7_gram17_run0 :=
  box5125_7_gram17_run0_eq

private def box5125_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram17_run0 0 0 10 11 (58104399770626) false).map Grid.toRows)
private def box5125_7_gram17_left : Option (Grid 12) := box5125_7_gram17_leftRows.map Grid.ofRows
private theorem box5125_7_gram17_left_eq : splitChild? row5125Orientation.signs box5125_7_gram17_run0 0 0 10 11 (58104399770626) false = box5125_7_gram17_left := by decide +kernel

private def box5125_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram17_run0 0 0 10 11 (58104399770626) true).map Grid.toRows)
private def box5125_7_gram17_right : Option (Grid 12) := box5125_7_gram17_rightRows.map Grid.ofRows
private theorem box5125_7_gram17_right_eq : splitChild? row5125Orientation.signs box5125_7_gram17_run0 0 0 10 11 (58104399770626) true = box5125_7_gram17_right := by decide +kernel

private def box5125_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram17_left.bind (run row5125Orientation.signs 8 0x54a9a487a4b974b993b7b48787bab7a9b5a9))).map Grid.toRows)
private def box5125_7_gram18_run0 : Option (Grid 12) := box5125_7_gram18_run0Rows.map Grid.ofRows
private theorem box5125_7_gram18_run0_eq : (box5125_7_gram17_left.bind (run row5125Orientation.signs 8 0x54a9a487a4b974b993b7b48787bab7a9b5a9)) = box5125_7_gram18_run0 := by decide +kernel

private def box5125_7_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram18_run0.bind (run row5125Orientation.signs 1 0x54a9))).map Grid.toRows)
private def box5125_7_gram18_run8 : Option (Grid 12) := box5125_7_gram18_run8Rows.map Grid.ofRows
private theorem box5125_7_gram18_run8_eq : (box5125_7_gram18_run0.bind (run row5125Orientation.signs 1 0x54a9)) = box5125_7_gram18_run8 := by decide +kernel

private theorem box5125_7_gram18_run : box5125_7_gram17_left.bind (run row5125Orientation.signs 9 0x54a9a487a4b974b993b7b48787bab7a9b5a9) = box5125_7_gram18_run8 :=
  run_from_eq row5125Orientation.signs 8 1 0x54a9a487a4b974b993b7b48787bab7a9b5a9 box5125_7_gram18_run0_eq (box5125_7_gram18_run8_eq)

private def box5125_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram18_run8 0 0 6 9 (-44346197587930) false).map Grid.toRows)
private def box5125_7_gram18_left : Option (Grid 12) := box5125_7_gram18_leftRows.map Grid.ofRows
private theorem box5125_7_gram18_left_eq : splitChild? row5125Orientation.signs box5125_7_gram18_run8 0 0 6 9 (-44346197587930) false = box5125_7_gram18_left := by decide +kernel

private def box5125_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram18_run8 0 0 6 9 (-44346197587930) true).map Grid.toRows)
private def box5125_7_gram18_right : Option (Grid 12) := box5125_7_gram18_rightRows.map Grid.ofRows
private theorem box5125_7_gram18_right_eq : splitChild? row5125Orientation.signs box5125_7_gram18_run8 0 0 6 9 (-44346197587930) true = box5125_7_gram18_right := by decide +kernel

private def box5125_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram18_left.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396b265b194a69365a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163))).map Grid.toRows)
private def box5125_7_gram19_run0 : Option (Grid 12) := box5125_7_gram19_run0Rows.map Grid.ofRows
private theorem box5125_7_gram19_run0_eq : (box5125_7_gram18_left.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396b265b194a69365a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163)) = box5125_7_gram19_run0 := by decide +kernel

private def box5125_7_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram19_run0.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396b265b194a69365a9b1a993a791a6a396))).map Grid.toRows)
private def box5125_7_gram19_run8 : Option (Grid 12) := box5125_7_gram19_run8Rows.map Grid.ofRows
private theorem box5125_7_gram19_run8_eq : (box5125_7_gram19_run0.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396b265b194a69365a9b1a993a791a6a396)) = box5125_7_gram19_run8 := by decide +kernel

private def box5125_7_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram19_run8.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396))).map Grid.toRows)
private def box5125_7_gram19_run16 : Option (Grid 12) := box5125_7_gram19_run16Rows.map Grid.ofRows
private theorem box5125_7_gram19_run16_eq : (box5125_7_gram19_run8.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396)) = box5125_7_gram19_run16 := by decide +kernel

private def box5125_7_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram19_run16.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b194))).map Grid.toRows)
private def box5125_7_gram19_run24 : Option (Grid 12) := box5125_7_gram19_run24Rows.map Grid.ofRows
private theorem box5125_7_gram19_run24_eq : (box5125_7_gram19_run16.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b194)) = box5125_7_gram19_run24 := by decide +kernel

private def box5125_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram19_run24.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251))).map Grid.toRows)
private def box5125_7_gram19_run32 : Option (Grid 12) := box5125_7_gram19_run32Rows.map Grid.ofRows
private theorem box5125_7_gram19_run32_eq : (box5125_7_gram19_run24.bind (run row5125Orientation.signs 8 0x312032b521b5b1945194915451b25461b261b251)) = box5125_7_gram19_run32 := by decide +kernel

private def box5125_7_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram19_run32.bind (run row5125Orientation.signs 2 0x312032b5))).map Grid.toRows)
private def box5125_7_gram19_run40 : Option (Grid 12) := box5125_7_gram19_run40Rows.map Grid.ofRows
private theorem box5125_7_gram19_run40_eq : (box5125_7_gram19_run32.bind (run row5125Orientation.signs 2 0x312032b5)) = box5125_7_gram19_run40 := by decide +kernel

private theorem box5125_7_gram19_run : box5125_7_gram18_left.bind (run row5125Orientation.signs 42 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396b265b194a69365a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163) = box5125_7_gram19_run40 :=
  run_from_eq row5125Orientation.signs 8 34 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396b265b194a69365a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163 box5125_7_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 26 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396b265b194a69365a9b1a993a791a6a396 box5125_7_gram19_run8_eq (run_from_eq row5125Orientation.signs 8 18 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396 box5125_7_gram19_run16_eq (run_from_eq row5125Orientation.signs 8 10 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b194 box5125_7_gram19_run24_eq (run_from_eq row5125Orientation.signs 8 2 0x312032b521b5b1945194915451b25461b261b251 box5125_7_gram19_run32_eq (box5125_7_gram19_run40_eq)))))

def box5125_7_gram19 : Tree 12 := .close 42 0x312032b521b5b1945194915451b25461b261b251652151ba51b6b1a691a6b396b165b1945194a693b132b26193a791a6b396a396b265b194a69365a9b1a993a791a6a396a1966473a6b976b964b993b7b3969163
private theorem box5125_7_gram19_checked : box5125_7_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box5125_7_gram19_run (by decide +kernel)

private def box5125_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram18_right.bind (run row5125Orientation.signs 8 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031432142ba65a9b2a6a2954295617351639261a6b976b965b9a697a29791639261))).map Grid.toRows)
private def box5125_7_gram20_run0 : Option (Grid 12) := box5125_7_gram20_run0Rows.map Grid.ofRows
private theorem box5125_7_gram20_run0_eq : (box5125_7_gram18_right.bind (run row5125Orientation.signs 8 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031432142ba65a9b2a6a2954295617351639261a6b976b965b9a697a29791639261)) = box5125_7_gram20_run0 := by decide +kernel

private def box5125_7_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram20_run0.bind (run row5125Orientation.signs 8 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031432142ba65a9b2a6a295429561735163))).map Grid.toRows)
private def box5125_7_gram20_run8 : Option (Grid 12) := box5125_7_gram20_run8Rows.map Grid.ofRows
private theorem box5125_7_gram20_run8_eq : (box5125_7_gram20_run0.bind (run row5125Orientation.signs 8 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031432142ba65a9b2a6a295429561735163)) = box5125_7_gram20_run8 := by decide +kernel

private def box5125_7_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram20_run8.bind (run row5125Orientation.signs 8 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031))).map Grid.toRows)
private def box5125_7_gram20_run16 : Option (Grid 12) := box5125_7_gram20_run16Rows.map Grid.ofRows
private theorem box5125_7_gram20_run16_eq : (box5125_7_gram20_run8.bind (run row5125Orientation.signs 8 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031)) = box5125_7_gram20_run16 := by decide +kernel

private def box5125_7_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram20_run16.bind (run row5125Orientation.signs 8 0x5341432142705430513053104310421051a75074))).map Grid.toRows)
private def box5125_7_gram20_run24 : Option (Grid 12) := box5125_7_gram20_run24Rows.map Grid.ofRows
private theorem box5125_7_gram20_run24_eq : (box5125_7_gram20_run16.bind (run row5125Orientation.signs 8 0x5341432142705430513053104310421051a75074)) = box5125_7_gram20_run24 := by decide +kernel

private def box5125_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram20_run24.bind (run row5125Orientation.signs 2 0x53414321))).map Grid.toRows)
private def box5125_7_gram20_run32 : Option (Grid 12) := box5125_7_gram20_run32Rows.map Grid.ofRows
private theorem box5125_7_gram20_run32_eq : (box5125_7_gram20_run24.bind (run row5125Orientation.signs 2 0x53414321)) = box5125_7_gram20_run32 := by decide +kernel

private theorem box5125_7_gram20_run : box5125_7_gram18_right.bind (run row5125Orientation.signs 34 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031432142ba65a9b2a6a2954295617351639261a6b976b965b9a697a29791639261) = box5125_7_gram20_run32 :=
  run_from_eq row5125Orientation.signs 8 26 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031432142ba65a9b2a6a2954295617351639261a6b976b965b9a697a29791639261 box5125_7_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 18 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031432142ba65a9b2a6a295429561735163 box5125_7_gram20_run8_eq (run_from_eq row5125Orientation.signs 8 10 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031 box5125_7_gram20_run16_eq (run_from_eq row5125Orientation.signs 8 2 0x5341432142705430513053104310421051a75074 box5125_7_gram20_run24_eq (box5125_7_gram20_run32_eq))))

def box5125_7_gram20 : Tree 12 := .close 34 0x5341432142705430513053104310421051a7507471534072a16251625062603232614031432142ba65a9b2a6a2954295617351639261a6b976b965b9a697a29791639261
private theorem box5125_7_gram20_checked : box5125_7_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_7_gram20_run (by decide +kernel)

def box5125_7_gram18 : Tree 12 := .split 9 0x54a9a487a4b974b993b7b48787bab7a9b5a9 6 9 (-44346197587930) box5125_7_gram19 box5125_7_gram20
private theorem box5125_7_gram18_checked : box5125_7_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box5125_7_gram18_run box5125_7_gram18_left_eq box5125_7_gram18_right_eq box5125_7_gram19_checked box5125_7_gram20_checked

private def box5125_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram17_right.bind (run row5125Orientation.signs 8 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143437132617621213086ba65a9326182b56173716385baa6b976b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_7_gram21_run0 : Option (Grid 12) := box5125_7_gram21_run0Rows.map Grid.ofRows
private theorem box5125_7_gram21_run0_eq : (box5125_7_gram17_right.bind (run row5125Orientation.signs 8 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143437132617621213086ba65a9326182b56173716385baa6b976b9b7a9b5a9b4a9)) = box5125_7_gram21_run0 := by decide +kernel

private def box5125_7_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram21_run0.bind (run row5125Orientation.signs 8 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143437132617621213086ba65a9326182b5))).map Grid.toRows)
private def box5125_7_gram21_run8 : Option (Grid 12) := box5125_7_gram21_run8Rows.map Grid.ofRows
private theorem box5125_7_gram21_run8_eq : (box5125_7_gram21_run0.bind (run row5125Orientation.signs 8 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143437132617621213086ba65a9326182b5)) = box5125_7_gram21_run8 := by decide +kernel

private def box5125_7_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram21_run8.bind (run row5125Orientation.signs 8 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143))).map Grid.toRows)
private def box5125_7_gram21_run16 : Option (Grid 12) := box5125_7_gram21_run16Rows.map Grid.ofRows
private theorem box5125_7_gram21_run16_eq : (box5125_7_gram21_run8.bind (run row5125Orientation.signs 8 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143)) = box5125_7_gram21_run16 := by decide +kernel

private def box5125_7_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram21_run16.bind (run row5125Orientation.signs 8 0x51a7326180416431403121303210a1968165617391637143437132616521))).map Grid.toRows)
private def box5125_7_gram21_run24 : Option (Grid 12) := box5125_7_gram21_run24Rows.map Grid.ofRows
private theorem box5125_7_gram21_run24_eq : (box5125_7_gram21_run16.bind (run row5125Orientation.signs 8 0x51a7326180416431403121303210a1968165617391637143437132616521)) = box5125_7_gram21_run24 := by decide +kernel

private def box5125_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram21_run24.bind (run row5125Orientation.signs 7 0x51a7326180416431403121303210))).map Grid.toRows)
private def box5125_7_gram21_run32 : Option (Grid 12) := box5125_7_gram21_run32Rows.map Grid.ofRows
private theorem box5125_7_gram21_run32_eq : (box5125_7_gram21_run24.bind (run row5125Orientation.signs 7 0x51a7326180416431403121303210)) = box5125_7_gram21_run32 := by decide +kernel

private theorem box5125_7_gram21_run : box5125_7_gram17_right.bind (run row5125Orientation.signs 39 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143437132617621213086ba65a9326182b56173716385baa6b976b9b7a9b5a9b4a9) = box5125_7_gram21_run32 :=
  run_from_eq row5125Orientation.signs 8 31 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143437132617621213086ba65a9326182b56173716385baa6b976b9b7a9b5a9b4a9 box5125_7_gram21_run0_eq (run_from_eq row5125Orientation.signs 8 23 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143437132617621213086ba65a9326182b5 box5125_7_gram21_run8_eq (run_from_eq row5125Orientation.signs 8 15 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143 box5125_7_gram21_run16_eq (run_from_eq row5125Orientation.signs 8 7 0x51a7326180416431403121303210a1968165617391637143437132616521 box5125_7_gram21_run24_eq (box5125_7_gram21_run32_eq))))

private def box5125_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram21_run32 0 0 6 9 (-44346197587930) false).map Grid.toRows)
private def box5125_7_gram21_left : Option (Grid 12) := box5125_7_gram21_leftRows.map Grid.ofRows
private theorem box5125_7_gram21_left_eq : splitChild? row5125Orientation.signs box5125_7_gram21_run32 0 0 6 9 (-44346197587930) false = box5125_7_gram21_left := by decide +kernel

private def box5125_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram21_run32 0 0 6 9 (-44346197587930) true).map Grid.toRows)
private def box5125_7_gram21_right : Option (Grid 12) := box5125_7_gram21_rightRows.map Grid.ofRows
private theorem box5125_7_gram21_right_eq : splitChild? row5125Orientation.signs box5125_7_gram21_run32 0 0 6 9 (-44346197587930) true = box5125_7_gram21_right := by decide +kernel

private def box5125_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram21_left.bind (run row5125Orientation.signs 5 0x64b986b5926165214210))).map Grid.toRows)
private def box5125_7_gram22_run0 : Option (Grid 12) := box5125_7_gram22_run0Rows.map Grid.ofRows
private theorem box5125_7_gram22_run0_eq : (box5125_7_gram21_left.bind (run row5125Orientation.signs 5 0x64b986b5926165214210)) = box5125_7_gram22_run0 := by decide +kernel

private theorem box5125_7_gram22_run : box5125_7_gram21_left.bind (run row5125Orientation.signs 5 0x64b986b5926165214210) = box5125_7_gram22_run0 :=
  box5125_7_gram22_run0_eq

private def box5125_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram22_run0 0 0 10 11 (76583298919549) false).map Grid.toRows)
private def box5125_7_gram22_left : Option (Grid 12) := box5125_7_gram22_leftRows.map Grid.ofRows
private theorem box5125_7_gram22_left_eq : splitChild? row5125Orientation.signs box5125_7_gram22_run0 0 0 10 11 (76583298919549) false = box5125_7_gram22_left := by decide +kernel

private def box5125_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_7_gram22_run0 0 0 10 11 (76583298919549) true).map Grid.toRows)
private def box5125_7_gram22_right : Option (Grid 12) := box5125_7_gram22_rightRows.map Grid.ofRows
private theorem box5125_7_gram22_right_eq : splitChild? row5125Orientation.signs box5125_7_gram22_run0 0 0 10 11 (76583298919549) true = box5125_7_gram22_right := by decide +kernel

private def box5125_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram22_left.bind (run row5125Orientation.signs 8 0x8075806580949063806250626052827198ba65a993b75087b37687b582b59875b2658062827187ba86ba85baa6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_7_gram23_run0 : Option (Grid 12) := box5125_7_gram23_run0Rows.map Grid.ofRows
private theorem box5125_7_gram23_run0_eq : (box5125_7_gram22_left.bind (run row5125Orientation.signs 8 0x8075806580949063806250626052827198ba65a993b75087b37687b582b59875b2658062827187ba86ba85baa6b976b9b7a9b5a9)) = box5125_7_gram23_run0 := by decide +kernel

private def box5125_7_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram23_run0.bind (run row5125Orientation.signs 8 0x8075806580949063806250626052827198ba65a993b75087b37687b582b59875b2658062))).map Grid.toRows)
private def box5125_7_gram23_run8 : Option (Grid 12) := box5125_7_gram23_run8Rows.map Grid.ofRows
private theorem box5125_7_gram23_run8_eq : (box5125_7_gram23_run0.bind (run row5125Orientation.signs 8 0x8075806580949063806250626052827198ba65a993b75087b37687b582b59875b2658062)) = box5125_7_gram23_run8 := by decide +kernel

private def box5125_7_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram23_run8.bind (run row5125Orientation.signs 8 0x8075806580949063806250626052827198ba65a9))).map Grid.toRows)
private def box5125_7_gram23_run16 : Option (Grid 12) := box5125_7_gram23_run16Rows.map Grid.ofRows
private theorem box5125_7_gram23_run16_eq : (box5125_7_gram23_run8.bind (run row5125Orientation.signs 8 0x8075806580949063806250626052827198ba65a9)) = box5125_7_gram23_run16 := by decide +kernel

private def box5125_7_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram23_run16.bind (run row5125Orientation.signs 2 0x80758065))).map Grid.toRows)
private def box5125_7_gram23_run24 : Option (Grid 12) := box5125_7_gram23_run24Rows.map Grid.ofRows
private theorem box5125_7_gram23_run24_eq : (box5125_7_gram23_run16.bind (run row5125Orientation.signs 2 0x80758065)) = box5125_7_gram23_run24 := by decide +kernel

private theorem box5125_7_gram23_run : box5125_7_gram22_left.bind (run row5125Orientation.signs 26 0x8075806580949063806250626052827198ba65a993b75087b37687b582b59875b2658062827187ba86ba85baa6b976b9b7a9b5a9) = box5125_7_gram23_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x8075806580949063806250626052827198ba65a993b75087b37687b582b59875b2658062827187ba86ba85baa6b976b9b7a9b5a9 box5125_7_gram23_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x8075806580949063806250626052827198ba65a993b75087b37687b582b59875b2658062 box5125_7_gram23_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x8075806580949063806250626052827198ba65a9 box5125_7_gram23_run16_eq (box5125_7_gram23_run24_eq)))

def box5125_7_gram23 : Tree 12 := .close 26 0x8075806580949063806250626052827198ba65a993b75087b37687b582b59875b2658062827187ba86ba85baa6b976b9b7a9b5a9
private theorem box5125_7_gram23_checked : box5125_7_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box5125_7_gram23_run (by decide +kernel)

private def box5125_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram22_right.bind (run row5125Orientation.signs 8 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8))).map Grid.toRows)
private def box5125_7_gram24_run0 : Option (Grid 12) := box5125_7_gram24_run0Rows.map Grid.ofRows
private theorem box5125_7_gram24_run0_eq : (box5125_7_gram22_right.bind (run row5125Orientation.signs 8 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8)) = box5125_7_gram24_run0 := by decide +kernel

private def box5125_7_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram24_run0.bind (run row5125Orientation.signs 8 0x64306420431064a9a4b842b740764295b265607476b9))).map Grid.toRows)
private def box5125_7_gram24_run8 : Option (Grid 12) := box5125_7_gram24_run8Rows.map Grid.ofRows
private theorem box5125_7_gram24_run8_eq : (box5125_7_gram24_run0.bind (run row5125Orientation.signs 8 0x64306420431064a9a4b842b740764295b265607476b9)) = box5125_7_gram24_run8 := by decide +kernel

private def box5125_7_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram24_run8.bind (run row5125Orientation.signs 3 0x643064204310))).map Grid.toRows)
private def box5125_7_gram24_run16 : Option (Grid 12) := box5125_7_gram24_run16Rows.map Grid.ofRows
private theorem box5125_7_gram24_run16_eq : (box5125_7_gram24_run8.bind (run row5125Orientation.signs 3 0x643064204310)) = box5125_7_gram24_run16 := by decide +kernel

private theorem box5125_7_gram24_run : box5125_7_gram22_right.bind (run row5125Orientation.signs 19 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8) = box5125_7_gram24_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8 box5125_7_gram24_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x64306420431064a9a4b842b740764295b265607476b9 box5125_7_gram24_run8_eq (box5125_7_gram24_run16_eq))

def box5125_7_gram24 : Tree 12 := .close 19 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8
private theorem box5125_7_gram24_checked : box5125_7_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box5125_7_gram24_run (by decide +kernel)

def box5125_7_gram22 : Tree 12 := .split 5 0x64b986b5926165214210 10 11 (76583298919549) box5125_7_gram23 box5125_7_gram24
private theorem box5125_7_gram22_checked : box5125_7_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box5125_7_gram22_run box5125_7_gram22_left_eq box5125_7_gram22_right_eq box5125_7_gram23_checked box5125_7_gram24_checked

private def box5125_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram21_right.bind (run row5125Orientation.signs 8 0xa17571636172516261522130321076b965b9326121303210))).map Grid.toRows)
private def box5125_7_gram25_run0 : Option (Grid 12) := box5125_7_gram25_run0Rows.map Grid.ofRows
private theorem box5125_7_gram25_run0_eq : (box5125_7_gram21_right.bind (run row5125Orientation.signs 8 0xa17571636172516261522130321076b965b9326121303210)) = box5125_7_gram25_run0 := by decide +kernel

private def box5125_7_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram25_run0.bind (run row5125Orientation.signs 4 0xa175716361725162))).map Grid.toRows)
private def box5125_7_gram25_run8 : Option (Grid 12) := box5125_7_gram25_run8Rows.map Grid.ofRows
private theorem box5125_7_gram25_run8_eq : (box5125_7_gram25_run0.bind (run row5125Orientation.signs 4 0xa175716361725162)) = box5125_7_gram25_run8 := by decide +kernel

private theorem box5125_7_gram25_run : box5125_7_gram21_right.bind (run row5125Orientation.signs 12 0xa17571636172516261522130321076b965b9326121303210) = box5125_7_gram25_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0xa17571636172516261522130321076b965b9326121303210 box5125_7_gram25_run0_eq (box5125_7_gram25_run8_eq)

def box5125_7_gram25 : Tree 12 := .close 12 0xa17571636172516261522130321076b965b9326121303210
private theorem box5125_7_gram25_checked : box5125_7_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box5125_7_gram25_run (by decide +kernel)

def box5125_7_gram21 : Tree 12 := .split 39 0x51a7326180416431403121303210a19681656173916371434371326165212130321051a7a697a196617351637143437132617621213086ba65a9326182b56173716385baa6b976b9b7a9b5a9b4a9 6 9 (-44346197587930) box5125_7_gram22 box5125_7_gram25
private theorem box5125_7_gram21_checked : box5125_7_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box5125_7_gram21_run box5125_7_gram21_left_eq box5125_7_gram21_right_eq box5125_7_gram22_checked box5125_7_gram25_checked

def box5125_7_gram17 : Tree 12 := .split 2 0xa6979163 10 11 (58104399770626) box5125_7_gram18 box5125_7_gram21
private theorem box5125_7_gram17_checked : box5125_7_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_7_gram17_run box5125_7_gram17_left_eq box5125_7_gram17_right_eq box5125_7_gram18_checked box5125_7_gram21_checked

def box5125_7_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-67545793703079) box5125_7_gram10 box5125_7_gram17
private theorem box5125_7_gram9_checked : box5125_7_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_7_gram9_run box5125_7_gram9_left_eq box5125_7_gram9_right_eq box5125_7_gram10_checked box5125_7_gram17_checked

private def box5125_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram8_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_7_gram26_run0 : Option (Grid 12) := box5125_7_gram26_run0Rows.map Grid.ofRows
private theorem box5125_7_gram26_run0_eq : (box5125_7_gram8_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_7_gram26_run0 := by decide +kernel

private def box5125_7_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_7_gram26_run0.bind (run row5125Orientation.signs 6 0x104343724072324140314320))).map Grid.toRows)
private def box5125_7_gram26_run8 : Option (Grid 12) := box5125_7_gram26_run8Rows.map Grid.ofRows
private theorem box5125_7_gram26_run8_eq : (box5125_7_gram26_run0.bind (run row5125Orientation.signs 6 0x104343724072324140314320)) = box5125_7_gram26_run8 := by decide +kernel

private theorem box5125_7_gram26_run : box5125_7_gram8_right.bind (run row5125Orientation.signs 14 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9) = box5125_7_gram26_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9 box5125_7_gram26_run0_eq (box5125_7_gram26_run8_eq)

def box5125_7_gram26 : Tree 12 := .close 14 0x104343724072324140314320429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_7_gram26_checked : box5125_7_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_7_gram26_run (by decide +kernel)

def box5125_7_gram8 : Tree 12 := .split 18 0x421032107621213032106032326121303210326121303210326121303210326121303210 10 11 (95062198068473) box5125_7_gram9 box5125_7_gram26
private theorem box5125_7_gram8_checked : box5125_7_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_7_gram8_run box5125_7_gram8_left_eq box5125_7_gram8_right_eq box5125_7_gram9_checked box5125_7_gram26_checked

def box5125_7_gram0 : Tree 12 := .split 13 0x4371403121303210714343713261217021303210a17451637143 6 9 (-113944985933378) box5125_7_gram1 box5125_7_gram8
private theorem box5125_7_gram0_checked : box5125_7_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_7_start = true :=
  Tree.checkToFrom_split_eq box5125_7_gram0_run box5125_7_gram0_left_eq box5125_7_gram0_right_eq box5125_7_gram1_checked box5125_7_gram8_checked

def box5125_7 : CoherenceTree 12 := .box box5125_7_gram0

theorem box5125_7_checked : box5125_7.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5125_7_gram0)
    box5125_7_start_eq box5125_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
