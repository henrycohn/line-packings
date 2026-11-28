module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box08.Bounds

/-! # Gram checks for row 30312 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_8_gram14_run : box30312_8_gram13_left.bind (run row30312Orientation.signs 0 0x0) = box30312_8_gram13_left :=
  run_from_zero row30312Orientation.signs 0 box30312_8_gram13_left

private def box30312_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram13_left 0 0 5 11 (-67859373693955) false).map Grid.toRows)
private def box30312_8_gram14_left : Option (Grid 12) := box30312_8_gram14_leftRows.map Grid.ofRows
private theorem box30312_8_gram14_left_eq : splitChild? row30312Orientation.signs box30312_8_gram13_left 0 0 5 11 (-67859373693955) false = box30312_8_gram14_left := by decide +kernel

private def box30312_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram13_left 0 0 5 11 (-67859373693955) true).map Grid.toRows)
private def box30312_8_gram14_right : Option (Grid 12) := box30312_8_gram14_rightRows.map Grid.ofRows
private theorem box30312_8_gram14_right_eq : splitChild? row30312Orientation.signs box30312_8_gram13_left 0 0 5 11 (-67859373693955) true = box30312_8_gram14_right := by decide +kernel

private def box30312_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_8_gram15_run0 : Option (Grid 12) := box30312_8_gram15_run0Rows.map Grid.ofRows
private theorem box30312_8_gram15_run0_eq : (box30312_8_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_8_gram15_run0 := by decide +kernel

private theorem box30312_8_gram15_run : box30312_8_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_8_gram15_run0 :=
  box30312_8_gram15_run0_eq

private def box30312_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram15_run0 0 0 1 6 (9440870959332) false).map Grid.toRows)
private def box30312_8_gram15_left : Option (Grid 12) := box30312_8_gram15_leftRows.map Grid.ofRows
private theorem box30312_8_gram15_left_eq : splitChild? row30312Orientation.signs box30312_8_gram15_run0 0 0 1 6 (9440870959332) false = box30312_8_gram15_left := by decide +kernel

private def box30312_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram15_run0 0 0 1 6 (9440870959332) true).map Grid.toRows)
private def box30312_8_gram15_right : Option (Grid 12) := box30312_8_gram15_rightRows.map Grid.ofRows
private theorem box30312_8_gram15_right_eq : splitChild? row30312Orientation.signs box30312_8_gram15_run0 0 0 1 6 (9440870959332) true = box30312_8_gram15_right := by decide +kernel

private def box30312_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram15_left.bind (run row30312Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30312_8_gram16_run0 : Option (Grid 12) := box30312_8_gram16_run0Rows.map Grid.ofRows
private theorem box30312_8_gram16_run0_eq : (box30312_8_gram15_left.bind (run row30312Orientation.signs 1 0x3270)) = box30312_8_gram16_run0 := by decide +kernel

private theorem box30312_8_gram16_run : box30312_8_gram15_left.bind (run row30312Orientation.signs 1 0x3270) = box30312_8_gram16_run0 :=
  box30312_8_gram16_run0_eq

private def box30312_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram16_run0 0 0 5 6 (53633532752470) false).map Grid.toRows)
private def box30312_8_gram16_left : Option (Grid 12) := box30312_8_gram16_leftRows.map Grid.ofRows
private theorem box30312_8_gram16_left_eq : splitChild? row30312Orientation.signs box30312_8_gram16_run0 0 0 5 6 (53633532752470) false = box30312_8_gram16_left := by decide +kernel

private def box30312_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram16_run0 0 0 5 6 (53633532752470) true).map Grid.toRows)
private def box30312_8_gram16_right : Option (Grid 12) := box30312_8_gram16_rightRows.map Grid.ofRows
private theorem box30312_8_gram16_right_eq : splitChild? row30312Orientation.signs box30312_8_gram16_run0 0 0 5 6 (53633532752470) true = box30312_8_gram16_right := by decide +kernel

private def box30312_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram16_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_8_gram17_run0 : Option (Grid 12) := box30312_8_gram17_run0Rows.map Grid.ofRows
private theorem box30312_8_gram17_run0_eq : (box30312_8_gram16_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_8_gram17_run0 := by decide +kernel

private theorem box30312_8_gram17_run : box30312_8_gram16_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_8_gram17_run0 :=
  box30312_8_gram17_run0_eq

def box30312_8_gram17 : Tree 12 := .close 1 0xa652
private theorem box30312_8_gram17_checked : box30312_8_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram17_run (by decide +kernel)

private def box30312_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram16_right.bind (run row30312Orientation.signs 13 0x82a686a9b37264a9b2a9a97596a1ba61a7613120a26571652165))).map Grid.toRows)
private def box30312_8_gram18_run0 : Option (Grid 12) := box30312_8_gram18_run0Rows.map Grid.ofRows
private theorem box30312_8_gram18_run0_eq : (box30312_8_gram16_right.bind (run row30312Orientation.signs 13 0x82a686a9b37264a9b2a9a97596a1ba61a7613120a26571652165)) = box30312_8_gram18_run0 := by decide +kernel

private theorem box30312_8_gram18_run : box30312_8_gram16_right.bind (run row30312Orientation.signs 13 0x82a686a9b37264a9b2a9a97596a1ba61a7613120a26571652165) = box30312_8_gram18_run0 :=
  box30312_8_gram18_run0_eq

private def box30312_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram18_run0 0 0 5 11 (-90673543341886) false).map Grid.toRows)
private def box30312_8_gram18_left : Option (Grid 12) := box30312_8_gram18_leftRows.map Grid.ofRows
private theorem box30312_8_gram18_left_eq : splitChild? row30312Orientation.signs box30312_8_gram18_run0 0 0 5 11 (-90673543341886) false = box30312_8_gram18_left := by decide +kernel

private def box30312_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram18_run0 0 0 5 11 (-90673543341886) true).map Grid.toRows)
private def box30312_8_gram18_right : Option (Grid 12) := box30312_8_gram18_rightRows.map Grid.ofRows
private theorem box30312_8_gram18_right_eq : splitChild? row30312Orientation.signs box30312_8_gram18_run0 0 0 5 11 (-90673543341886) true = box30312_8_gram18_right := by decide +kernel

private def box30312_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram18_left.bind (run row30312Orientation.signs 32 0x719661b5b19591849872873296a1876182313120321082a9317672a5a9758194637276b1a76198413120321096ba82ba81bab8a931b7b27672a521a57195a97598a48194a7b176b1ba6197b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_8_gram19_run0 : Option (Grid 12) := box30312_8_gram19_run0Rows.map Grid.ofRows
private theorem box30312_8_gram19_run0_eq : (box30312_8_gram18_left.bind (run row30312Orientation.signs 32 0x719661b5b19591849872873296a1876182313120321082a9317672a5a9758194637276b1a76198413120321096ba82ba81bab8a931b7b27672a521a57195a97598a48194a7b176b1ba6197b5a1b591b5b1a5b195)) = box30312_8_gram19_run0 := by decide +kernel

private def box30312_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram19_run0.bind (run row30312Orientation.signs 10 0x719661b5b19591849872873296a1876182313120))).map Grid.toRows)
private def box30312_8_gram19_run32 : Option (Grid 12) := box30312_8_gram19_run32Rows.map Grid.ofRows
private theorem box30312_8_gram19_run32_eq : (box30312_8_gram19_run0.bind (run row30312Orientation.signs 10 0x719661b5b19591849872873296a1876182313120)) = box30312_8_gram19_run32 := by decide +kernel

private theorem box30312_8_gram19_run : box30312_8_gram18_left.bind (run row30312Orientation.signs 42 0x719661b5b19591849872873296a1876182313120321082a9317672a5a9758194637276b1a76198413120321096ba82ba81bab8a931b7b27672a521a57195a97598a48194a7b176b1ba6197b5a1b591b5b1a5b195) = box30312_8_gram19_run32 :=
  run_from_eq row30312Orientation.signs 32 10 0x719661b5b19591849872873296a1876182313120321082a9317672a5a9758194637276b1a76198413120321096ba82ba81bab8a931b7b27672a521a57195a97598a48194a7b176b1ba6197b5a1b591b5b1a5b195 box30312_8_gram19_run0_eq (box30312_8_gram19_run32_eq)

def box30312_8_gram19 : Tree 12 := .close 42 0x719661b5b19591849872873296a1876182313120321082a9317672a5a9758194637276b1a76198413120321096ba82ba81bab8a931b7b27672a521a57195a97598a48194a7b176b1ba6197b5a1b591b5b1a5b195
private theorem box30312_8_gram19_checked : box30312_8_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram19_run (by decide +kernel)

private def box30312_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram18_right.bind (run row30312Orientation.signs 3 0x42a997b5b195))).map Grid.toRows)
private def box30312_8_gram20_run0 : Option (Grid 12) := box30312_8_gram20_run0Rows.map Grid.ofRows
private theorem box30312_8_gram20_run0_eq : (box30312_8_gram18_right.bind (run row30312Orientation.signs 3 0x42a997b5b195)) = box30312_8_gram20_run0 := by decide +kernel

private theorem box30312_8_gram20_run : box30312_8_gram18_right.bind (run row30312Orientation.signs 3 0x42a997b5b195) = box30312_8_gram20_run0 :=
  box30312_8_gram20_run0_eq

private def box30312_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram20_run0 0 0 1 6 (-9462815180239) false).map Grid.toRows)
private def box30312_8_gram20_left : Option (Grid 12) := box30312_8_gram20_leftRows.map Grid.ofRows
private theorem box30312_8_gram20_left_eq : splitChild? row30312Orientation.signs box30312_8_gram20_run0 0 0 1 6 (-9462815180239) false = box30312_8_gram20_left := by decide +kernel

private def box30312_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram20_run0 0 0 1 6 (-9462815180239) true).map Grid.toRows)
private def box30312_8_gram20_right : Option (Grid 12) := box30312_8_gram20_rightRows.map Grid.ofRows
private theorem box30312_8_gram20_right_eq : splitChild? row30312Orientation.signs box30312_8_gram20_run0 0 0 1 6 (-9462815180239) true = box30312_8_gram20_right := by decide +kernel

private def box30312_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram20_left.bind (run row30312Orientation.signs 9 0xb372b265b2a9a975ba61a76174b9b4a9b165))).map Grid.toRows)
private def box30312_8_gram21_run0 : Option (Grid 12) := box30312_8_gram21_run0Rows.map Grid.ofRows
private theorem box30312_8_gram21_run0_eq : (box30312_8_gram20_left.bind (run row30312Orientation.signs 9 0xb372b265b2a9a975ba61a76174b9b4a9b165)) = box30312_8_gram21_run0 := by decide +kernel

private theorem box30312_8_gram21_run : box30312_8_gram20_left.bind (run row30312Orientation.signs 9 0xb372b265b2a9a975ba61a76174b9b4a9b165) = box30312_8_gram21_run0 :=
  box30312_8_gram21_run0_eq

private def box30312_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram21_run0 0 0 5 6 (67777956520587) false).map Grid.toRows)
private def box30312_8_gram21_left : Option (Grid 12) := box30312_8_gram21_leftRows.map Grid.ofRows
private theorem box30312_8_gram21_left_eq : splitChild? row30312Orientation.signs box30312_8_gram21_run0 0 0 5 6 (67777956520587) false = box30312_8_gram21_left := by decide +kernel

private def box30312_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram21_run0 0 0 5 6 (67777956520587) true).map Grid.toRows)
private def box30312_8_gram21_right : Option (Grid 12) := box30312_8_gram21_rightRows.map Grid.ofRows
private theorem box30312_8_gram21_right_eq : splitChild? row30312Orientation.signs box30312_8_gram21_run0 0 0 5 6 (67777956520587) true = box30312_8_gram21_right := by decide +kernel

private def box30312_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram21_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265))).map Grid.toRows)
private def box30312_8_gram22_run0 : Option (Grid 12) := box30312_8_gram22_run0Rows.map Grid.ofRows
private theorem box30312_8_gram22_run0_eq : (box30312_8_gram21_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265)) = box30312_8_gram22_run0 := by decide +kernel

private theorem box30312_8_gram22_run : box30312_8_gram21_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265) = box30312_8_gram22_run0 :=
  box30312_8_gram22_run0_eq

def box30312_8_gram22 : Tree 12 := .close 4 0xa2b6b26565a2a265
private theorem box30312_8_gram22_checked : box30312_8_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram22_run (by decide +kernel)

private def box30312_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram21_right.bind (run row30312Orientation.signs 32 0x87438792439293728732743242719841321082ba74b9b8a9b4a974a843a8a498b4a6317681948293b873a392b37293726372873264718761984182313120321082ba81bab8a9a498b2763176a76598a481947492637276b1a4914271ba6197513120321031b772a5a9759175a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_8_gram23_run0 : Option (Grid 12) := box30312_8_gram23_run0Rows.map Grid.ofRows
private theorem box30312_8_gram23_run0_eq : (box30312_8_gram21_right.bind (run row30312Orientation.signs 32 0x87438792439293728732743242719841321082ba74b9b8a9b4a974a843a8a498b4a6317681948293b873a392b37293726372873264718761984182313120321082ba81bab8a9a498b2763176a76598a481947492637276b1a4914271ba6197513120321031b772a5a9759175a765b265a265b165a16571652165)) = box30312_8_gram23_run0 := by decide +kernel

private def box30312_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram23_run0.bind (run row30312Orientation.signs 29 0x87438792439293728732743242719841321082ba74b9b8a9b4a974a843a8a498b4a6317681948293b873a392b372937263728732647187619841))).map Grid.toRows)
private def box30312_8_gram23_run32 : Option (Grid 12) := box30312_8_gram23_run32Rows.map Grid.ofRows
private theorem box30312_8_gram23_run32_eq : (box30312_8_gram23_run0.bind (run row30312Orientation.signs 29 0x87438792439293728732743242719841321082ba74b9b8a9b4a974a843a8a498b4a6317681948293b873a392b372937263728732647187619841)) = box30312_8_gram23_run32 := by decide +kernel

private theorem box30312_8_gram23_run : box30312_8_gram21_right.bind (run row30312Orientation.signs 61 0x87438792439293728732743242719841321082ba74b9b8a9b4a974a843a8a498b4a6317681948293b873a392b37293726372873264718761984182313120321082ba81bab8a9a498b2763176a76598a481947492637276b1a4914271ba6197513120321031b772a5a9759175a765b265a265b165a16571652165) = box30312_8_gram23_run32 :=
  run_from_eq row30312Orientation.signs 32 29 0x87438792439293728732743242719841321082ba74b9b8a9b4a974a843a8a498b4a6317681948293b873a392b37293726372873264718761984182313120321082ba81bab8a9a498b2763176a76598a481947492637276b1a4914271ba6197513120321031b772a5a9759175a765b265a265b165a16571652165 box30312_8_gram23_run0_eq (box30312_8_gram23_run32_eq)

def box30312_8_gram23 : Tree 12 := .close 61 0x87438792439293728732743242719841321082ba74b9b8a9b4a974a843a8a498b4a6317681948293b873a392b37293726372873264718761984182313120321082ba81bab8a9a498b2763176a76598a481947492637276b1a4914271ba6197513120321031b772a5a9759175a765b265a265b165a16571652165
private theorem box30312_8_gram23_checked : box30312_8_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box30312_8_gram23_run (by decide +kernel)

def box30312_8_gram21 : Tree 12 := .split 9 0xb372b265b2a9a975ba61a76174b9b4a9b165 5 6 (67777956520587) box30312_8_gram22 box30312_8_gram23
private theorem box30312_8_gram21_checked : box30312_8_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box30312_8_gram21_run box30312_8_gram21_left_eq box30312_8_gram21_right_eq box30312_8_gram22_checked box30312_8_gram23_checked

private def box30312_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram20_right.bind (run row30312Orientation.signs 1 0x74b9))).map Grid.toRows)
private def box30312_8_gram24_run0 : Option (Grid 12) := box30312_8_gram24_run0Rows.map Grid.ofRows
private theorem box30312_8_gram24_run0_eq : (box30312_8_gram20_right.bind (run row30312Orientation.signs 1 0x74b9)) = box30312_8_gram24_run0 := by decide +kernel

private theorem box30312_8_gram24_run : box30312_8_gram20_right.bind (run row30312Orientation.signs 1 0x74b9) = box30312_8_gram24_run0 :=
  box30312_8_gram24_run0_eq

private def box30312_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram24_run0 0 0 5 6 (67777956520587) false).map Grid.toRows)
private def box30312_8_gram24_left : Option (Grid 12) := box30312_8_gram24_leftRows.map Grid.ofRows
private theorem box30312_8_gram24_left_eq : splitChild? row30312Orientation.signs box30312_8_gram24_run0 0 0 5 6 (67777956520587) false = box30312_8_gram24_left := by decide +kernel

private def box30312_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram24_run0 0 0 5 6 (67777956520587) true).map Grid.toRows)
private def box30312_8_gram24_right : Option (Grid 12) := box30312_8_gram24_rightRows.map Grid.ofRows
private theorem box30312_8_gram24_right_eq : splitChild? row30312Orientation.signs box30312_8_gram24_run0 0 0 5 6 (67777956520587) true = box30312_8_gram24_right := by decide +kernel

private def box30312_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram24_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265))).map Grid.toRows)
private def box30312_8_gram25_run0 : Option (Grid 12) := box30312_8_gram25_run0Rows.map Grid.ofRows
private theorem box30312_8_gram25_run0_eq : (box30312_8_gram24_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265)) = box30312_8_gram25_run0 := by decide +kernel

private theorem box30312_8_gram25_run : box30312_8_gram24_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265) = box30312_8_gram25_run0 :=
  box30312_8_gram25_run0_eq

def box30312_8_gram25 : Tree 12 := .close 4 0xa2b6b26565a2a265
private theorem box30312_8_gram25_checked : box30312_8_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram25_run (by decide +kernel)

private def box30312_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram24_right.bind (run row30312Orientation.signs 32 0x31a8a39881a686948194a38491844392984293429832a4716471427182a681a6824343929372743286313120321043a8819482937492a39293726372427198413120321081bab8a982a9317681947492637231203210317698a4637276b1a4914271ba61312096ba72a5a9759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_8_gram26_run0 : Option (Grid 12) := box30312_8_gram26_run0Rows.map Grid.ofRows
private theorem box30312_8_gram26_run0_eq : (box30312_8_gram24_right.bind (run row30312Orientation.signs 32 0x31a8a39881a686948194a38491844392984293429832a4716471427182a681a6824343929372743286313120321043a8819482937492a39293726372427198413120321081bab8a982a9317681947492637231203210317698a4637276b1a4914271ba61312096ba72a5a9759175a765a265b165a16571652165)) = box30312_8_gram26_run0 := by decide +kernel

private def box30312_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram26_run0.bind (run row30312Orientation.signs 29 0x31a8a39881a686948194a38491844392984293429832a4716471427182a681a6824343929372743286313120321043a8819482937492a3929372))).map Grid.toRows)
private def box30312_8_gram26_run32 : Option (Grid 12) := box30312_8_gram26_run32Rows.map Grid.ofRows
private theorem box30312_8_gram26_run32_eq : (box30312_8_gram26_run0.bind (run row30312Orientation.signs 29 0x31a8a39881a686948194a38491844392984293429832a4716471427182a681a6824343929372743286313120321043a8819482937492a3929372)) = box30312_8_gram26_run32 := by decide +kernel

private theorem box30312_8_gram26_run : box30312_8_gram24_right.bind (run row30312Orientation.signs 61 0x31a8a39881a686948194a38491844392984293429832a4716471427182a681a6824343929372743286313120321043a8819482937492a39293726372427198413120321081bab8a982a9317681947492637231203210317698a4637276b1a4914271ba61312096ba72a5a9759175a765a265b165a16571652165) = box30312_8_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 29 0x31a8a39881a686948194a38491844392984293429832a4716471427182a681a6824343929372743286313120321043a8819482937492a39293726372427198413120321081bab8a982a9317681947492637231203210317698a4637276b1a4914271ba61312096ba72a5a9759175a765a265b165a16571652165 box30312_8_gram26_run0_eq (box30312_8_gram26_run32_eq)

def box30312_8_gram26 : Tree 12 := .close 61 0x31a8a39881a686948194a38491844392984293429832a4716471427182a681a6824343929372743286313120321043a8819482937492a39293726372427198413120321081bab8a982a9317681947492637231203210317698a4637276b1a4914271ba61312096ba72a5a9759175a765a265b165a16571652165
private theorem box30312_8_gram26_checked : box30312_8_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box30312_8_gram26_run (by decide +kernel)

def box30312_8_gram24 : Tree 12 := .split 1 0x74b9 5 6 (67777956520587) box30312_8_gram25 box30312_8_gram26
private theorem box30312_8_gram24_checked : box30312_8_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box30312_8_gram24_run box30312_8_gram24_left_eq box30312_8_gram24_right_eq box30312_8_gram25_checked box30312_8_gram26_checked

def box30312_8_gram20 : Tree 12 := .split 3 0x42a997b5b195 1 6 (-9462815180239) box30312_8_gram21 box30312_8_gram24
private theorem box30312_8_gram20_checked : box30312_8_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box30312_8_gram20_run box30312_8_gram20_left_eq box30312_8_gram20_right_eq box30312_8_gram21_checked box30312_8_gram24_checked

def box30312_8_gram18 : Tree 12 := .split 13 0x82a686a9b37264a9b2a9a97596a1ba61a7613120a26571652165 5 11 (-90673543341886) box30312_8_gram19 box30312_8_gram20
private theorem box30312_8_gram18_checked : box30312_8_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_8_gram18_run box30312_8_gram18_left_eq box30312_8_gram18_right_eq box30312_8_gram19_checked box30312_8_gram20_checked

def box30312_8_gram16 : Tree 12 := .split 1 0x3270 5 6 (53633532752470) box30312_8_gram17 box30312_8_gram18
private theorem box30312_8_gram16_checked : box30312_8_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box30312_8_gram16_run box30312_8_gram16_left_eq box30312_8_gram16_right_eq box30312_8_gram17_checked box30312_8_gram18_checked

private def box30312_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram15_right.bind (run row30312Orientation.signs 9 0xb3723270b4a9b2a942a9a975a265ba61a761))).map Grid.toRows)
private def box30312_8_gram27_run0 : Option (Grid 12) := box30312_8_gram27_run0Rows.map Grid.ofRows
private theorem box30312_8_gram27_run0_eq : (box30312_8_gram15_right.bind (run row30312Orientation.signs 9 0xb3723270b4a9b2a942a9a975a265ba61a761)) = box30312_8_gram27_run0 := by decide +kernel

private theorem box30312_8_gram27_run : box30312_8_gram15_right.bind (run row30312Orientation.signs 9 0xb3723270b4a9b2a942a9a975a265ba61a761) = box30312_8_gram27_run0 :=
  box30312_8_gram27_run0_eq

private def box30312_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram27_run0 0 0 5 11 (-90673543341886) false).map Grid.toRows)
private def box30312_8_gram27_left : Option (Grid 12) := box30312_8_gram27_leftRows.map Grid.ofRows
private theorem box30312_8_gram27_left_eq : splitChild? row30312Orientation.signs box30312_8_gram27_run0 0 0 5 11 (-90673543341886) false = box30312_8_gram27_left := by decide +kernel

private def box30312_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram27_run0 0 0 5 11 (-90673543341886) true).map Grid.toRows)
private def box30312_8_gram27_right : Option (Grid 12) := box30312_8_gram27_rightRows.map Grid.ofRows
private theorem box30312_8_gram27_right_eq : splitChild? row30312Orientation.signs box30312_8_gram27_run0 0 0 5 11 (-90673543341886) true = box30312_8_gram27_right := by decide +kernel

private def box30312_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram27_left.bind (run row30312Orientation.signs 32 0x93729742934274324271321043a8a3847492a39243929372317293427432a4b1427131203210b4a943a8a498317672a5a9757492a392439293726372a7b176b1a4b14271425198413120321081ba74b9b8a9b4a9a49831b772a57195a975a26598a48194a7b174b154b165a1ba61312093b721a697b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_8_gram28_run0 : Option (Grid 12) := box30312_8_gram28_run0Rows.map Grid.ofRows
private theorem box30312_8_gram28_run0_eq : (box30312_8_gram27_left.bind (run row30312Orientation.signs 32 0x93729742934274324271321043a8a3847492a39243929372317293427432a4b1427131203210b4a943a8a498317672a5a9757492a392439293726372a7b176b1a4b14271425198413120321081ba74b9b8a9b4a9a49831b772a57195a975a26598a48194a7b174b154b165a1ba61312093b721a697b5a1b591b5b1a5b195)) = box30312_8_gram28_run0 := by decide +kernel

private def box30312_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram28_run0.bind (run row30312Orientation.signs 31 0x93729742934274324271321043a8a3847492a39243929372317293427432a4b1427131203210b4a943a8a498317672a5a9757492a392439293726372a7b1))).map Grid.toRows)
private def box30312_8_gram28_run32 : Option (Grid 12) := box30312_8_gram28_run32Rows.map Grid.ofRows
private theorem box30312_8_gram28_run32_eq : (box30312_8_gram28_run0.bind (run row30312Orientation.signs 31 0x93729742934274324271321043a8a3847492a39243929372317293427432a4b1427131203210b4a943a8a498317672a5a9757492a392439293726372a7b1)) = box30312_8_gram28_run32 := by decide +kernel

private theorem box30312_8_gram28_run : box30312_8_gram27_left.bind (run row30312Orientation.signs 63 0x93729742934274324271321043a8a3847492a39243929372317293427432a4b1427131203210b4a943a8a498317672a5a9757492a392439293726372a7b176b1a4b14271425198413120321081ba74b9b8a9b4a9a49831b772a57195a975a26598a48194a7b174b154b165a1ba61312093b721a697b5a1b591b5b1a5b195) = box30312_8_gram28_run32 :=
  run_from_eq row30312Orientation.signs 32 31 0x93729742934274324271321043a8a3847492a39243929372317293427432a4b1427131203210b4a943a8a498317672a5a9757492a392439293726372a7b176b1a4b14271425198413120321081ba74b9b8a9b4a9a49831b772a57195a975a26598a48194a7b174b154b165a1ba61312093b721a697b5a1b591b5b1a5b195 box30312_8_gram28_run0_eq (box30312_8_gram28_run32_eq)

def box30312_8_gram28 : Tree 12 := .close 63 0x93729742934274324271321043a8a3847492a39243929372317293427432a4b1427131203210b4a943a8a498317672a5a9757492a392439293726372a7b176b1a4b14271425198413120321081ba74b9b8a9b4a9a49831b772a57195a975a26598a48194a7b174b154b165a1ba61312093b721a697b5a1b591b5b1a5b195
private theorem box30312_8_gram28_checked : box30312_8_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram28_run (by decide +kernel)

private def box30312_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram27_right.bind (run row30312Orientation.signs 3 0x965174b997b5))).map Grid.toRows)
private def box30312_8_gram29_run0 : Option (Grid 12) := box30312_8_gram29_run0Rows.map Grid.ofRows
private theorem box30312_8_gram29_run0_eq : (box30312_8_gram27_right.bind (run row30312Orientation.signs 3 0x965174b997b5)) = box30312_8_gram29_run0 := by decide +kernel

private theorem box30312_8_gram29_run : box30312_8_gram27_right.bind (run row30312Orientation.signs 3 0x965174b997b5) = box30312_8_gram29_run0 :=
  box30312_8_gram29_run0_eq

private def box30312_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram29_run0 0 0 5 6 (61632848516898) false).map Grid.toRows)
private def box30312_8_gram29_left : Option (Grid 12) := box30312_8_gram29_leftRows.map Grid.ofRows
private theorem box30312_8_gram29_left_eq : splitChild? row30312Orientation.signs box30312_8_gram29_run0 0 0 5 6 (61632848516898) false = box30312_8_gram29_left := by decide +kernel

private def box30312_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram29_run0 0 0 5 6 (61632848516898) true).map Grid.toRows)
private def box30312_8_gram29_right : Option (Grid 12) := box30312_8_gram29_rightRows.map Grid.ofRows
private theorem box30312_8_gram29_right_eq : splitChild? row30312Orientation.signs box30312_8_gram29_run0 0 0 5 6 (61632848516898) true = box30312_8_gram29_right := by decide +kernel

private def box30312_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram29_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_8_gram30_run0 : Option (Grid 12) := box30312_8_gram30_run0Rows.map Grid.ofRows
private theorem box30312_8_gram30_run0_eq : (box30312_8_gram29_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_8_gram30_run0 := by decide +kernel

private theorem box30312_8_gram30_run : box30312_8_gram29_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_8_gram30_run0 :=
  box30312_8_gram30_run0_eq

def box30312_8_gram30 : Tree 12 := .close 1 0xa652
private theorem box30312_8_gram30_checked : box30312_8_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram30_run (by decide +kernel)

private def box30312_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram29_right.bind (run row30312Orientation.signs 23 0x3270312070323270749270324271327074927032427193b782a6702186a972a5a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_8_gram31_run0 : Option (Grid 12) := box30312_8_gram31_run0Rows.map Grid.ofRows
private theorem box30312_8_gram31_run0_eq : (box30312_8_gram29_right.bind (run row30312Orientation.signs 23 0x3270312070323270749270324271327074927032427193b782a6702186a972a5a765a265b165a165716521656152)) = box30312_8_gram31_run0 := by decide +kernel

private theorem box30312_8_gram31_run : box30312_8_gram29_right.bind (run row30312Orientation.signs 23 0x3270312070323270749270324271327074927032427193b782a6702186a972a5a765a265b165a165716521656152) = box30312_8_gram31_run0 :=
  box30312_8_gram31_run0_eq

private def box30312_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram31_run0 0 0 1 6 (24960764628318) false).map Grid.toRows)
private def box30312_8_gram31_left : Option (Grid 12) := box30312_8_gram31_leftRows.map Grid.ofRows
private theorem box30312_8_gram31_left_eq : splitChild? row30312Orientation.signs box30312_8_gram31_run0 0 0 1 6 (24960764628318) false = box30312_8_gram31_left := by decide +kernel

private def box30312_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram31_run0 0 0 1 6 (24960764628318) true).map Grid.toRows)
private def box30312_8_gram31_right : Option (Grid 12) := box30312_8_gram31_rightRows.map Grid.ofRows
private theorem box30312_8_gram31_right_eq : splitChild? row30312Orientation.signs box30312_8_gram31_run0 0 0 1 6 (24960764628318) true = box30312_8_gram31_right := by decide +kernel

private def box30312_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram31_left.bind (run row30312Orientation.signs 32 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8a4929372317274324271321043a8a4927492a392743242713120321043a8a492a39293723172743242713120321043a8a39293723172743242713120321043a8a4927492a3929372317242713120321074923172427131203210b276317672a5a9757492637276b14271ba61a76131203210317672a5a1657165637276b1a761))).map Grid.toRows)
private def box30312_8_gram32_run0 : Option (Grid 12) := box30312_8_gram32_run0Rows.map Grid.ofRows
private theorem box30312_8_gram32_run0_eq : (box30312_8_gram31_left.bind (run row30312Orientation.signs 32 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8a4929372317274324271321043a8a4927492a392743242713120321043a8a492a39293723172743242713120321043a8a39293723172743242713120321043a8a4927492a3929372317242713120321074923172427131203210b276317672a5a9757492637276b14271ba61a76131203210317672a5a1657165637276b1a761)) = box30312_8_gram32_run0 := by decide +kernel

private def box30312_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram32_run0.bind (run row30312Orientation.signs 32 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8a4929372317274324271321043a8a4927492a392743242713120321043a8a492a39293723172743242713120321043a8a39293723172743242713120321043a8))).map Grid.toRows)
private def box30312_8_gram32_run32 : Option (Grid 12) := box30312_8_gram32_run32Rows.map Grid.ofRows
private theorem box30312_8_gram32_run32_eq : (box30312_8_gram32_run0.bind (run row30312Orientation.signs 32 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8a4929372317274324271321043a8a4927492a392743242713120321043a8a492a39293723172743242713120321043a8a39293723172743242713120321043a8)) = box30312_8_gram32_run32 := by decide +kernel

private def box30312_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram32_run32.bind (run row30312Orientation.signs 32 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8))).map Grid.toRows)
private def box30312_8_gram32_run64 : Option (Grid 12) := box30312_8_gram32_run64Rows.map Grid.ofRows
private theorem box30312_8_gram32_run64_eq : (box30312_8_gram32_run32.bind (run row30312Orientation.signs 32 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8)) = box30312_8_gram32_run64 := by decide +kernel

private def box30312_8_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram32_run64.bind (run row30312Orientation.signs 2 0x74323210))).map Grid.toRows)
private def box30312_8_gram32_run96 : Option (Grid 12) := box30312_8_gram32_run96Rows.map Grid.ofRows
private theorem box30312_8_gram32_run96_eq : (box30312_8_gram32_run64.bind (run row30312Orientation.signs 2 0x74323210)) = box30312_8_gram32_run96 := by decide +kernel

private theorem box30312_8_gram32_run : box30312_8_gram31_left.bind (run row30312Orientation.signs 98 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8a4929372317274324271321043a8a4927492a392743242713120321043a8a492a39293723172743242713120321043a8a39293723172743242713120321043a8a4927492a3929372317242713120321074923172427131203210b276317672a5a9757492637276b14271ba61a76131203210317672a5a1657165637276b1a761) = box30312_8_gram32_run96 :=
  run_from_eq row30312Orientation.signs 32 66 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8a4929372317274324271321043a8a4927492a392743242713120321043a8a492a39293723172743242713120321043a8a39293723172743242713120321043a8a4927492a3929372317242713120321074923172427131203210b276317672a5a9757492637276b14271ba61a76131203210317672a5a1657165637276b1a761 box30312_8_gram32_run0_eq (run_from_eq row30312Orientation.signs 32 34 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8a4929372317274324271321043a8a4927492a392743242713120321043a8a492a39293723172743242713120321043a8a39293723172743242713120321043a8 box30312_8_gram32_run32_eq (run_from_eq row30312Orientation.signs 32 2 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8 box30312_8_gram32_run64_eq (box30312_8_gram32_run96_eq)))

def box30312_8_gram32 : Tree 12 := .close 98 0x7432321074b9b4a943a83194a384a493a4834392b47293427432427143a8a384a4837492a392439293727432a4714271321043a8a4927492a392743242713120321043a8a4929372317274324271321043a8a4927492a392743242713120321043a8a492a39293723172743242713120321043a8a39293723172743242713120321043a8a4927492a3929372317242713120321074923172427131203210b276317672a5a9757492637276b14271ba61a76131203210317672a5a1657165637276b1a761
private theorem box30312_8_gram32_checked : box30312_8_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram32_run (by decide +kernel)

private def box30312_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram31_right.bind (run row30312Orientation.signs 32 0xa98398434392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492a3924392937231729342743242713120321082bab8a943a8a3929372317274323120321043a8a492a392937231724271312032103176749263724271312032103176749263723210b276317672a5a975637276b14271ba61a761312072a5b165a1652165a761))).map Grid.toRows)
private def box30312_8_gram33_run0 : Option (Grid 12) := box30312_8_gram33_run0Rows.map Grid.ofRows
private theorem box30312_8_gram33_run0_eq : (box30312_8_gram31_right.bind (run row30312Orientation.signs 32 0xa98398434392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492a3924392937231729342743242713120321082bab8a943a8a3929372317274323120321043a8a492a392937231724271312032103176749263724271312032103176749263723210b276317672a5a975637276b14271ba61a761312072a5b165a1652165a761)) = box30312_8_gram33_run0 := by decide +kernel

private def box30312_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram33_run0.bind (run row30312Orientation.signs 32 0xa98398434392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492a3924392937231729342743242713120321082bab8a943a8a3929372317274323120321043a8))).map Grid.toRows)
private def box30312_8_gram33_run32 : Option (Grid 12) := box30312_8_gram33_run32Rows.map Grid.ofRows
private theorem box30312_8_gram33_run32_eq : (box30312_8_gram33_run0.bind (run row30312Orientation.signs 32 0xa98398434392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492a3924392937231729342743242713120321082bab8a943a8a3929372317274323120321043a8)) = box30312_8_gram33_run32 := by decide +kernel

private def box30312_8_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram33_run32.bind (run row30312Orientation.signs 6 0xa98398434392937298429742))).map Grid.toRows)
private def box30312_8_gram33_run64 : Option (Grid 12) := box30312_8_gram33_run64Rows.map Grid.ofRows
private theorem box30312_8_gram33_run64_eq : (box30312_8_gram33_run32.bind (run row30312Orientation.signs 6 0xa98398434392937298429742)) = box30312_8_gram33_run64 := by decide +kernel

private theorem box30312_8_gram33_run : box30312_8_gram31_right.bind (run row30312Orientation.signs 70 0xa98398434392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492a3924392937231729342743242713120321082bab8a943a8a3929372317274323120321043a8a492a392937231724271312032103176749263724271312032103176749263723210b276317672a5a975637276b14271ba61a761312072a5b165a1652165a761) = box30312_8_gram33_run64 :=
  run_from_eq row30312Orientation.signs 32 38 0xa98398434392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492a3924392937231729342743242713120321082bab8a943a8a3929372317274323120321043a8a492a392937231724271312032103176749263724271312032103176749263723210b276317672a5a975637276b14271ba61a761312072a5b165a1652165a761 box30312_8_gram33_run0_eq (run_from_eq row30312Orientation.signs 32 6 0xa98398434392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492a3924392937231729342743242713120321082bab8a943a8a3929372317274323120321043a8 box30312_8_gram33_run32_eq (box30312_8_gram33_run64_eq))

def box30312_8_gram33 : Tree 12 := .close 70 0xa98398434392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492a3924392937231729342743242713120321082bab8a943a8a3929372317274323120321043a8a492a392937231724271312032103176749263724271312032103176749263723210b276317672a5a975637276b14271ba61a761312072a5b165a1652165a761
private theorem box30312_8_gram33_checked : box30312_8_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box30312_8_gram33_run (by decide +kernel)

def box30312_8_gram31 : Tree 12 := .split 23 0x3270312070323270749270324271327074927032427193b782a6702186a972a5a765a265b165a165716521656152 1 6 (24960764628318) box30312_8_gram32 box30312_8_gram33
private theorem box30312_8_gram31_checked : box30312_8_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box30312_8_gram31_run box30312_8_gram31_left_eq box30312_8_gram31_right_eq box30312_8_gram32_checked box30312_8_gram33_checked

def box30312_8_gram29 : Tree 12 := .split 3 0x965174b997b5 5 6 (61632848516898) box30312_8_gram30 box30312_8_gram31
private theorem box30312_8_gram29_checked : box30312_8_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box30312_8_gram29_run box30312_8_gram29_left_eq box30312_8_gram29_right_eq box30312_8_gram30_checked box30312_8_gram31_checked

def box30312_8_gram27 : Tree 12 := .split 9 0xb3723270b4a9b2a942a9a975a265ba61a761 5 11 (-90673543341886) box30312_8_gram28 box30312_8_gram29
private theorem box30312_8_gram27_checked : box30312_8_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box30312_8_gram27_run box30312_8_gram27_left_eq box30312_8_gram27_right_eq box30312_8_gram28_checked box30312_8_gram29_checked

def box30312_8_gram15 : Tree 12 := .split 2 0xb1a5b195 1 6 (9440870959332) box30312_8_gram16 box30312_8_gram27
private theorem box30312_8_gram15_checked : box30312_8_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box30312_8_gram15_run box30312_8_gram15_left_eq box30312_8_gram15_right_eq box30312_8_gram16_checked box30312_8_gram27_checked

private def box30312_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram14_right.bind (run row30312Orientation.signs 7 0x97b5b59797b5b59797b5b59797b5))).map Grid.toRows)
private def box30312_8_gram34_run0 : Option (Grid 12) := box30312_8_gram34_run0Rows.map Grid.ofRows
private theorem box30312_8_gram34_run0_eq : (box30312_8_gram14_right.bind (run row30312Orientation.signs 7 0x97b5b59797b5b59797b5b59797b5)) = box30312_8_gram34_run0 := by decide +kernel

private theorem box30312_8_gram34_run : box30312_8_gram14_right.bind (run row30312Orientation.signs 7 0x97b5b59797b5b59797b5b59797b5) = box30312_8_gram34_run0 :=
  box30312_8_gram34_run0_eq

def box30312_8_gram34 : Tree 12 := .close 7 0x97b5b59797b5b59797b5b59797b5
private theorem box30312_8_gram34_checked : box30312_8_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box30312_8_gram34_run (by decide +kernel)

def box30312_8_gram14 : Tree 12 := .split 0 0x0 5 11 (-67859373693955) box30312_8_gram15 box30312_8_gram34
theorem box30312_8_gram14_checked : box30312_8_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_8_gram14_run box30312_8_gram14_left_eq box30312_8_gram14_right_eq box30312_8_gram15_checked box30312_8_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
