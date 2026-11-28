module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box05.Bounds

/-! # Gram checks for row 26277 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_5_gram4_run : box26277_5_gram0_right.bind (run row26277Orientation.signs 0 0x0) = box26277_5_gram0_right :=
  run_from_zero row26277Orientation.signs 0 box26277_5_gram0_right

private def box26277_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram0_right 0 0 0 11 (136854531338731) false).map Grid.toRows)
private def box26277_5_gram4_left : Option (Grid 12) := box26277_5_gram4_leftRows.map Grid.ofRows
private theorem box26277_5_gram4_left_eq : splitChild? row26277Orientation.signs box26277_5_gram0_right 0 0 0 11 (136854531338731) false = box26277_5_gram4_left := by decide +kernel

private def box26277_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram0_right 0 0 0 11 (136854531338731) true).map Grid.toRows)
private def box26277_5_gram4_right : Option (Grid 12) := box26277_5_gram4_rightRows.map Grid.ofRows
private theorem box26277_5_gram4_right_eq : splitChild? row26277Orientation.signs box26277_5_gram0_right 0 0 0 11 (136854531338731) true = box26277_5_gram4_right := by decide +kernel

private def box26277_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram4_left.bind (run row26277Orientation.signs 2 0xb130b340))).map Grid.toRows)
private def box26277_5_gram5_run0 : Option (Grid 12) := box26277_5_gram5_run0Rows.map Grid.ofRows
private theorem box26277_5_gram5_run0_eq : (box26277_5_gram4_left.bind (run row26277Orientation.signs 2 0xb130b340)) = box26277_5_gram5_run0 := by decide +kernel

private theorem box26277_5_gram5_run : box26277_5_gram4_left.bind (run row26277Orientation.signs 2 0xb130b340) = box26277_5_gram5_run0 :=
  box26277_5_gram5_run0_eq

private def box26277_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram5_run0 0 0 0 7 (78765876866771) false).map Grid.toRows)
private def box26277_5_gram5_left : Option (Grid 12) := box26277_5_gram5_leftRows.map Grid.ofRows
private theorem box26277_5_gram5_left_eq : splitChild? row26277Orientation.signs box26277_5_gram5_run0 0 0 0 7 (78765876866771) false = box26277_5_gram5_left := by decide +kernel

private def box26277_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram5_run0 0 0 0 7 (78765876866771) true).map Grid.toRows)
private def box26277_5_gram5_right : Option (Grid 12) := box26277_5_gram5_rightRows.map Grid.ofRows
private theorem box26277_5_gram5_right_eq : splitChild? row26277Orientation.signs box26277_5_gram5_run0 0 0 0 7 (78765876866771) true = box26277_5_gram5_right := by decide +kernel

private def box26277_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram5_left.bind (run row26277Orientation.signs 2 0x71407130))).map Grid.toRows)
private def box26277_5_gram6_run0 : Option (Grid 12) := box26277_5_gram6_run0Rows.map Grid.ofRows
private theorem box26277_5_gram6_run0_eq : (box26277_5_gram5_left.bind (run row26277Orientation.signs 2 0x71407130)) = box26277_5_gram6_run0 := by decide +kernel

private theorem box26277_5_gram6_run : box26277_5_gram5_left.bind (run row26277Orientation.signs 2 0x71407130) = box26277_5_gram6_run0 :=
  box26277_5_gram6_run0_eq

private def box26277_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram6_run0 0 0 0 11 (102279547718041) false).map Grid.toRows)
private def box26277_5_gram6_left : Option (Grid 12) := box26277_5_gram6_leftRows.map Grid.ofRows
private theorem box26277_5_gram6_left_eq : splitChild? row26277Orientation.signs box26277_5_gram6_run0 0 0 0 11 (102279547718041) false = box26277_5_gram6_left := by decide +kernel

private def box26277_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram6_run0 0 0 0 11 (102279547718041) true).map Grid.toRows)
private def box26277_5_gram6_right : Option (Grid 12) := box26277_5_gram6_rightRows.map Grid.ofRows
private theorem box26277_5_gram6_right_eq : splitChild? row26277Orientation.signs box26277_5_gram6_run0 0 0 0 11 (102279547718041) true = box26277_5_gram6_right := by decide +kernel

private def box26277_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram6_left.bind (run row26277Orientation.signs 17 0x85b7804387b084b0804384b0804384b0804384b050b7b17580b3b541b340b140b530))).map Grid.toRows)
private def box26277_5_gram7_run0 : Option (Grid 12) := box26277_5_gram7_run0Rows.map Grid.ofRows
private theorem box26277_5_gram7_run0_eq : (box26277_5_gram6_left.bind (run row26277Orientation.signs 17 0x85b7804387b084b0804384b0804384b0804384b050b7b17580b3b541b340b140b530)) = box26277_5_gram7_run0 := by decide +kernel

private theorem box26277_5_gram7_run : box26277_5_gram6_left.bind (run row26277Orientation.signs 17 0x85b7804387b084b0804384b0804384b0804384b050b7b17580b3b541b340b140b530) = box26277_5_gram7_run0 :=
  box26277_5_gram7_run0_eq

private def box26277_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram7_run0 0 0 0 7 (48874715552228) false).map Grid.toRows)
private def box26277_5_gram7_left : Option (Grid 12) := box26277_5_gram7_leftRows.map Grid.ofRows
private theorem box26277_5_gram7_left_eq : splitChild? row26277Orientation.signs box26277_5_gram7_run0 0 0 0 7 (48874715552228) false = box26277_5_gram7_left := by decide +kernel

private def box26277_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram7_run0 0 0 0 7 (48874715552228) true).map Grid.toRows)
private def box26277_5_gram7_right : Option (Grid 12) := box26277_5_gram7_rightRows.map Grid.ofRows
private theorem box26277_5_gram7_right_eq : splitChild? row26277Orientation.signs box26277_5_gram7_run0 0 0 0 7 (48874715552228) true = box26277_5_gram7_right := by decide +kernel

private def box26277_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram7_left.bind (run row26277Orientation.signs 14 0x817581438431843085b780b781758573804387b084b0b47073407140))).map Grid.toRows)
private def box26277_5_gram8_run0 : Option (Grid 12) := box26277_5_gram8_run0Rows.map Grid.ofRows
private theorem box26277_5_gram8_run0_eq : (box26277_5_gram7_left.bind (run row26277Orientation.signs 14 0x817581438431843085b780b781758573804387b084b0b47073407140)) = box26277_5_gram8_run0 := by decide +kernel

private theorem box26277_5_gram8_run : box26277_5_gram7_left.bind (run row26277Orientation.signs 14 0x817581438431843085b780b781758573804387b084b0b47073407140) = box26277_5_gram8_run0 :=
  box26277_5_gram8_run0_eq

def box26277_5_gram8 : Tree 12 := .close 14 0x817581438431843085b780b781758573804387b084b0b47073407140
private theorem box26277_5_gram8_checked : box26277_5_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram8_run (by decide +kernel)

private def box26277_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram7_right.bind (run row26277Orientation.signs 11 0xb431b140b410b387b175b54187b0b470547073407140))).map Grid.toRows)
private def box26277_5_gram9_run0 : Option (Grid 12) := box26277_5_gram9_run0Rows.map Grid.ofRows
private theorem box26277_5_gram9_run0_eq : (box26277_5_gram7_right.bind (run row26277Orientation.signs 11 0xb431b140b410b387b175b54187b0b470547073407140)) = box26277_5_gram9_run0 := by decide +kernel

private theorem box26277_5_gram9_run : box26277_5_gram7_right.bind (run row26277Orientation.signs 11 0xb431b140b410b387b175b54187b0b470547073407140) = box26277_5_gram9_run0 :=
  box26277_5_gram9_run0_eq

def box26277_5_gram9 : Tree 12 := .close 11 0xb431b140b410b387b175b54187b0b470547073407140
private theorem box26277_5_gram9_checked : box26277_5_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram9_run (by decide +kernel)

def box26277_5_gram7 : Tree 12 := .split 17 0x85b7804387b084b0804384b0804384b0804384b050b7b17580b3b541b340b140b530 0 7 (48874715552228) box26277_5_gram8 box26277_5_gram9
private theorem box26277_5_gram7_checked : box26277_5_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_5_gram7_run box26277_5_gram7_left_eq box26277_5_gram7_right_eq box26277_5_gram8_checked box26277_5_gram9_checked

private def box26277_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram6_right.bind (run row26277Orientation.signs 13 0x80b7804387b084b080b7804387b084b080b780b387b0b340b140))).map Grid.toRows)
private def box26277_5_gram10_run0 : Option (Grid 12) := box26277_5_gram10_run0Rows.map Grid.ofRows
private theorem box26277_5_gram10_run0_eq : (box26277_5_gram6_right.bind (run row26277Orientation.signs 13 0x80b7804387b084b080b7804387b084b080b780b387b0b340b140)) = box26277_5_gram10_run0 := by decide +kernel

private theorem box26277_5_gram10_run : box26277_5_gram6_right.bind (run row26277Orientation.signs 13 0x80b7804387b084b080b7804387b084b080b780b387b0b340b140) = box26277_5_gram10_run0 :=
  box26277_5_gram10_run0_eq

private def box26277_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram10_run0 0 0 0 7 (48874715552228) false).map Grid.toRows)
private def box26277_5_gram10_left : Option (Grid 12) := box26277_5_gram10_leftRows.map Grid.ofRows
private theorem box26277_5_gram10_left_eq : splitChild? row26277Orientation.signs box26277_5_gram10_run0 0 0 0 7 (48874715552228) false = box26277_5_gram10_left := by decide +kernel

private def box26277_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram10_run0 0 0 0 7 (48874715552228) true).map Grid.toRows)
private def box26277_5_gram10_right : Option (Grid 12) := box26277_5_gram10_rightRows.map Grid.ofRows
private theorem box26277_5_gram10_right_eq : splitChild? row26277Orientation.signs box26277_5_gram10_run0 0 0 0 7 (48874715552228) true = box26277_5_gram10_right := by decide +kernel

private def box26277_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram10_left.bind (run row26277Orientation.signs 9 0x807487b0843070b880b7804387b084b0b470))).map Grid.toRows)
private def box26277_5_gram11_run0 : Option (Grid 12) := box26277_5_gram11_run0Rows.map Grid.ofRows
private theorem box26277_5_gram11_run0_eq : (box26277_5_gram10_left.bind (run row26277Orientation.signs 9 0x807487b0843070b880b7804387b084b0b470)) = box26277_5_gram11_run0 := by decide +kernel

private theorem box26277_5_gram11_run : box26277_5_gram10_left.bind (run row26277Orientation.signs 9 0x807487b0843070b880b7804387b084b0b470) = box26277_5_gram11_run0 :=
  box26277_5_gram11_run0_eq

def box26277_5_gram11 : Tree 12 := .close 9 0x807487b0843070b880b7804387b084b0b470
private theorem box26277_5_gram11_checked : box26277_5_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram11_run (by decide +kernel)

private def box26277_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram10_right.bind (run row26277Orientation.signs 32 0x917597b191b8b1758175b5738573814384b098708430b13085b790b780b7b38797b5b5738043b54187b084b073b880b7b38780439051b341534187b084b05470b14080b750b7b175917580435471b54187b084b0b470547073407140))).map Grid.toRows)
private def box26277_5_gram12_run0 : Option (Grid 12) := box26277_5_gram12_run0Rows.map Grid.ofRows
private theorem box26277_5_gram12_run0_eq : (box26277_5_gram10_right.bind (run row26277Orientation.signs 32 0x917597b191b8b1758175b5738573814384b098708430b13085b790b780b7b38797b5b5738043b54187b084b073b880b7b38780439051b341534187b084b05470b14080b750b7b175917580435471b54187b084b0b470547073407140)) = box26277_5_gram12_run0 := by decide +kernel

private def box26277_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram12_run0.bind (run row26277Orientation.signs 14 0x917597b191b8b1758175b5738573814384b098708430b13085b790b7))).map Grid.toRows)
private def box26277_5_gram12_run32 : Option (Grid 12) := box26277_5_gram12_run32Rows.map Grid.ofRows
private theorem box26277_5_gram12_run32_eq : (box26277_5_gram12_run0.bind (run row26277Orientation.signs 14 0x917597b191b8b1758175b5738573814384b098708430b13085b790b7)) = box26277_5_gram12_run32 := by decide +kernel

private theorem box26277_5_gram12_run : box26277_5_gram10_right.bind (run row26277Orientation.signs 46 0x917597b191b8b1758175b5738573814384b098708430b13085b790b780b7b38797b5b5738043b54187b084b073b880b7b38780439051b341534187b084b05470b14080b750b7b175917580435471b54187b084b0b470547073407140) = box26277_5_gram12_run32 :=
  run_from_eq row26277Orientation.signs 32 14 0x917597b191b8b1758175b5738573814384b098708430b13085b790b780b7b38797b5b5738043b54187b084b073b880b7b38780439051b341534187b084b05470b14080b750b7b175917580435471b54187b084b0b470547073407140 box26277_5_gram12_run0_eq (box26277_5_gram12_run32_eq)

def box26277_5_gram12 : Tree 12 := .close 46 0x917597b191b8b1758175b5738573814384b098708430b13085b790b780b7b38797b5b5738043b54187b084b073b880b7b38780439051b341534187b084b05470b14080b750b7b175917580435471b54187b084b0b470547073407140
private theorem box26277_5_gram12_checked : box26277_5_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram12_run (by decide +kernel)

def box26277_5_gram10 : Tree 12 := .split 13 0x80b7804387b084b080b7804387b084b080b780b387b0b340b140 0 7 (48874715552228) box26277_5_gram11 box26277_5_gram12
private theorem box26277_5_gram10_checked : box26277_5_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_5_gram10_run box26277_5_gram10_left_eq box26277_5_gram10_right_eq box26277_5_gram11_checked box26277_5_gram12_checked

def box26277_5_gram6 : Tree 12 := .split 2 0x71407130 0 11 (102279547718041) box26277_5_gram7 box26277_5_gram10
private theorem box26277_5_gram6_checked : box26277_5_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box26277_5_gram6_run box26277_5_gram6_left_eq box26277_5_gram6_right_eq box26277_5_gram7_checked box26277_5_gram10_checked

private def box26277_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram5_right.bind (run row26277Orientation.signs 8 0x71408073607270325041547032707640))).map Grid.toRows)
private def box26277_5_gram13_run0 : Option (Grid 12) := box26277_5_gram13_run0Rows.map Grid.ofRows
private theorem box26277_5_gram13_run0_eq : (box26277_5_gram5_right.bind (run row26277Orientation.signs 8 0x71408073607270325041547032707640)) = box26277_5_gram13_run0 := by decide +kernel

private theorem box26277_5_gram13_run : box26277_5_gram5_right.bind (run row26277Orientation.signs 8 0x71408073607270325041547032707640) = box26277_5_gram13_run0 :=
  box26277_5_gram13_run0_eq

private def box26277_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram13_run0 0 0 0 11 (102279547718041) false).map Grid.toRows)
private def box26277_5_gram13_left : Option (Grid 12) := box26277_5_gram13_leftRows.map Grid.ofRows
private theorem box26277_5_gram13_left_eq : splitChild? row26277Orientation.signs box26277_5_gram13_run0 0 0 0 11 (102279547718041) false = box26277_5_gram13_left := by decide +kernel

private def box26277_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram13_run0 0 0 0 11 (102279547718041) true).map Grid.toRows)
private def box26277_5_gram13_right : Option (Grid 12) := box26277_5_gram13_rightRows.map Grid.ofRows
private theorem box26277_5_gram13_right_eq : splitChild? row26277Orientation.signs box26277_5_gram13_run0 0 0 0 11 (102279547718041) true = box26277_5_gram13_right := by decide +kernel

private def box26277_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram13_left.bind (run row26277Orientation.signs 12 0xb17571b4b140b410b17571b4b041b410b17571b4b541b140))).map Grid.toRows)
private def box26277_5_gram14_run0 : Option (Grid 12) := box26277_5_gram14_run0Rows.map Grid.ofRows
private theorem box26277_5_gram14_run0_eq : (box26277_5_gram13_left.bind (run row26277Orientation.signs 12 0xb17571b4b140b410b17571b4b041b410b17571b4b541b140)) = box26277_5_gram14_run0 := by decide +kernel

private theorem box26277_5_gram14_run : box26277_5_gram13_left.bind (run row26277Orientation.signs 12 0xb17571b4b140b410b17571b4b041b410b17571b4b541b140) = box26277_5_gram14_run0 :=
  box26277_5_gram14_run0_eq

def box26277_5_gram14 : Tree 12 := .close 12 0xb17571b4b140b410b17571b4b041b410b17571b4b541b140
private theorem box26277_5_gram14_checked : box26277_5_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram14_run (by decide +kernel)

private def box26277_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram13_right.bind (run row26277Orientation.signs 13 0x8043b54184b08073804384b042b073b880b3b273b270b340b140))).map Grid.toRows)
private def box26277_5_gram15_run0 : Option (Grid 12) := box26277_5_gram15_run0Rows.map Grid.ofRows
private theorem box26277_5_gram15_run0_eq : (box26277_5_gram13_right.bind (run row26277Orientation.signs 13 0x8043b54184b08073804384b042b073b880b3b273b270b340b140)) = box26277_5_gram15_run0 := by decide +kernel

private theorem box26277_5_gram15_run : box26277_5_gram13_right.bind (run row26277Orientation.signs 13 0x8043b54184b08073804384b042b073b880b3b273b270b340b140) = box26277_5_gram15_run0 :=
  box26277_5_gram15_run0_eq

private def box26277_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram15_run0 0 0 0 7 (106999387251047) false).map Grid.toRows)
private def box26277_5_gram15_left : Option (Grid 12) := box26277_5_gram15_leftRows.map Grid.ofRows
private theorem box26277_5_gram15_left_eq : splitChild? row26277Orientation.signs box26277_5_gram15_run0 0 0 0 7 (106999387251047) false = box26277_5_gram15_left := by decide +kernel

private def box26277_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram15_run0 0 0 0 7 (106999387251047) true).map Grid.toRows)
private def box26277_5_gram15_right : Option (Grid 12) := box26277_5_gram15_rightRows.map Grid.ofRows
private theorem box26277_5_gram15_right_eq : splitChild? row26277Orientation.signs box26277_5_gram15_run0 0 0 0 7 (106999387251047) true = box26277_5_gram15_right := by decide +kernel

private def box26277_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram15_left.bind (run row26277Orientation.signs 32 0x937597b3b34153415431b130541093b853b898b785b793b750b7b38797b59785b573857387b19871b3415341b041b130541085b750b7b387918797b591656574b573817387b1b3415341b0415041652154702140541050b7b387b175817387b04270764073407140))).map Grid.toRows)
private def box26277_5_gram16_run0 : Option (Grid 12) := box26277_5_gram16_run0Rows.map Grid.ofRows
private theorem box26277_5_gram16_run0_eq : (box26277_5_gram15_left.bind (run row26277Orientation.signs 32 0x937597b3b34153415431b130541093b853b898b785b793b750b7b38797b59785b573857387b19871b3415341b041b130541085b750b7b387918797b591656574b573817387b1b3415341b0415041652154702140541050b7b387b175817387b04270764073407140)) = box26277_5_gram16_run0 := by decide +kernel

private def box26277_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram16_run0.bind (run row26277Orientation.signs 20 0x937597b3b34153415431b130541093b853b898b785b793b750b7b38797b59785b573857387b19871))).map Grid.toRows)
private def box26277_5_gram16_run32 : Option (Grid 12) := box26277_5_gram16_run32Rows.map Grid.ofRows
private theorem box26277_5_gram16_run32_eq : (box26277_5_gram16_run0.bind (run row26277Orientation.signs 20 0x937597b3b34153415431b130541093b853b898b785b793b750b7b38797b59785b573857387b19871)) = box26277_5_gram16_run32 := by decide +kernel

private theorem box26277_5_gram16_run : box26277_5_gram15_left.bind (run row26277Orientation.signs 52 0x937597b3b34153415431b130541093b853b898b785b793b750b7b38797b59785b573857387b19871b3415341b041b130541085b750b7b387918797b591656574b573817387b1b3415341b0415041652154702140541050b7b387b175817387b04270764073407140) = box26277_5_gram16_run32 :=
  run_from_eq row26277Orientation.signs 32 20 0x937597b3b34153415431b130541093b853b898b785b793b750b7b38797b59785b573857387b19871b3415341b041b130541085b750b7b387918797b591656574b573817387b1b3415341b0415041652154702140541050b7b387b175817387b04270764073407140 box26277_5_gram16_run0_eq (box26277_5_gram16_run32_eq)

def box26277_5_gram16 : Tree 12 := .close 52 0x937597b3b34153415431b130541093b853b898b785b793b750b7b38797b59785b573857387b19871b3415341b041b130541085b750b7b387918797b591656574b573817387b1b3415341b0415041652154702140541050b7b387b175817387b04270764073407140
private theorem box26277_5_gram16_checked : box26277_5_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram16_run (by decide +kernel)

private def box26277_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram15_right.bind (run row26277Orientation.signs 32 0x98a698b196b186b1b6819871b640b140918797b5b1759165814387b1b681b54184b0b47086406540714061408430b175657480737153607270325341504187b032b05470b370b270764071407320))).map Grid.toRows)
private def box26277_5_gram17_run0 : Option (Grid 12) := box26277_5_gram17_run0Rows.map Grid.ofRows
private theorem box26277_5_gram17_run0_eq : (box26277_5_gram15_right.bind (run row26277Orientation.signs 32 0x98a698b196b186b1b6819871b640b140918797b5b1759165814387b1b681b54184b0b47086406540714061408430b175657480737153607270325341504187b032b05470b370b270764071407320)) = box26277_5_gram17_run0 := by decide +kernel

private def box26277_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram17_run0.bind (run row26277Orientation.signs 7 0x98a698b196b186b1b6819871b640))).map Grid.toRows)
private def box26277_5_gram17_run32 : Option (Grid 12) := box26277_5_gram17_run32Rows.map Grid.ofRows
private theorem box26277_5_gram17_run32_eq : (box26277_5_gram17_run0.bind (run row26277Orientation.signs 7 0x98a698b196b186b1b6819871b640)) = box26277_5_gram17_run32 := by decide +kernel

private theorem box26277_5_gram17_run : box26277_5_gram15_right.bind (run row26277Orientation.signs 39 0x98a698b196b186b1b6819871b640b140918797b5b1759165814387b1b681b54184b0b47086406540714061408430b175657480737153607270325341504187b032b05470b370b270764071407320) = box26277_5_gram17_run32 :=
  run_from_eq row26277Orientation.signs 32 7 0x98a698b196b186b1b6819871b640b140918797b5b1759165814387b1b681b54184b0b47086406540714061408430b175657480737153607270325341504187b032b05470b370b270764071407320 box26277_5_gram17_run0_eq (box26277_5_gram17_run32_eq)

def box26277_5_gram17 : Tree 12 := .close 39 0x98a698b196b186b1b6819871b640b140918797b5b1759165814387b1b681b54184b0b47086406540714061408430b175657480737153607270325341504187b032b05470b370b270764071407320
private theorem box26277_5_gram17_checked : box26277_5_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram17_run (by decide +kernel)

def box26277_5_gram15 : Tree 12 := .split 13 0x8043b54184b08073804384b042b073b880b3b273b270b340b140 0 7 (106999387251047) box26277_5_gram16 box26277_5_gram17
private theorem box26277_5_gram15_checked : box26277_5_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box26277_5_gram15_run box26277_5_gram15_left_eq box26277_5_gram15_right_eq box26277_5_gram16_checked box26277_5_gram17_checked

def box26277_5_gram13 : Tree 12 := .split 8 0x71408073607270325041547032707640 0 11 (102279547718041) box26277_5_gram14 box26277_5_gram15
private theorem box26277_5_gram13_checked : box26277_5_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box26277_5_gram13_run box26277_5_gram13_left_eq box26277_5_gram13_right_eq box26277_5_gram14_checked box26277_5_gram15_checked

def box26277_5_gram5 : Tree 12 := .split 2 0xb130b340 0 7 (78765876866771) box26277_5_gram6 box26277_5_gram13
private theorem box26277_5_gram5_checked : box26277_5_gram5.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box26277_5_gram5_run box26277_5_gram5_left_eq box26277_5_gram5_right_eq box26277_5_gram6_checked box26277_5_gram13_checked

private theorem box26277_5_gram18_run : box26277_5_gram4_right.bind (run row26277Orientation.signs 0 0x0) = box26277_5_gram4_right :=
  run_from_zero row26277Orientation.signs 0 box26277_5_gram4_right

private def box26277_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram4_right 0 0 0 7 (78765876866771) false).map Grid.toRows)
private def box26277_5_gram18_left : Option (Grid 12) := box26277_5_gram18_leftRows.map Grid.ofRows
private theorem box26277_5_gram18_left_eq : splitChild? row26277Orientation.signs box26277_5_gram4_right 0 0 0 7 (78765876866771) false = box26277_5_gram18_left := by decide +kernel

private def box26277_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram4_right 0 0 0 7 (78765876866771) true).map Grid.toRows)
private def box26277_5_gram18_right : Option (Grid 12) := box26277_5_gram18_rightRows.map Grid.ofRows
private theorem box26277_5_gram18_right_eq : splitChild? row26277Orientation.signs box26277_5_gram4_right 0 0 0 7 (78765876866771) true = box26277_5_gram18_right := by decide +kernel

private theorem box26277_5_gram19_run : box26277_5_gram18_left.bind (run row26277Orientation.signs 0 0x0) = box26277_5_gram18_left :=
  run_from_zero row26277Orientation.signs 0 box26277_5_gram18_left

private def box26277_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram18_left 0 0 0 11 (171429514959420) false).map Grid.toRows)
private def box26277_5_gram19_left : Option (Grid 12) := box26277_5_gram19_leftRows.map Grid.ofRows
private theorem box26277_5_gram19_left_eq : splitChild? row26277Orientation.signs box26277_5_gram18_left 0 0 0 11 (171429514959420) false = box26277_5_gram19_left := by decide +kernel

private def box26277_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram18_left 0 0 0 11 (171429514959420) true).map Grid.toRows)
private def box26277_5_gram19_right : Option (Grid 12) := box26277_5_gram19_rightRows.map Grid.ofRows
private theorem box26277_5_gram19_right_eq : splitChild? row26277Orientation.signs box26277_5_gram18_left 0 0 0 11 (171429514959420) true = box26277_5_gram19_right := by decide +kernel

private def box26277_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram19_left.bind (run row26277Orientation.signs 13 0x80b787b080b787b0847373b880b787b380b3b340b370b140b130))).map Grid.toRows)
private def box26277_5_gram20_run0 : Option (Grid 12) := box26277_5_gram20_run0Rows.map Grid.ofRows
private theorem box26277_5_gram20_run0_eq : (box26277_5_gram19_left.bind (run row26277Orientation.signs 13 0x80b787b080b787b0847373b880b787b380b3b340b370b140b130)) = box26277_5_gram20_run0 := by decide +kernel

private theorem box26277_5_gram20_run : box26277_5_gram19_left.bind (run row26277Orientation.signs 13 0x80b787b080b787b0847373b880b787b380b3b340b370b140b130) = box26277_5_gram20_run0 :=
  box26277_5_gram20_run0_eq

private def box26277_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram20_run0 0 0 0 7 (48874715552228) false).map Grid.toRows)
private def box26277_5_gram20_left : Option (Grid 12) := box26277_5_gram20_leftRows.map Grid.ofRows
private theorem box26277_5_gram20_left_eq : splitChild? row26277Orientation.signs box26277_5_gram20_run0 0 0 0 7 (48874715552228) false = box26277_5_gram20_left := by decide +kernel

private def box26277_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram20_run0 0 0 0 7 (48874715552228) true).map Grid.toRows)
private def box26277_5_gram20_right : Option (Grid 12) := box26277_5_gram20_rightRows.map Grid.ofRows
private theorem box26277_5_gram20_right_eq : splitChild? row26277Orientation.signs box26277_5_gram20_run0 0 0 0 7 (48874715552228) true = box26277_5_gram20_right := by decide +kernel

private def box26277_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram20_left.bind (run row26277Orientation.signs 10 0x30b880b7804387b084b0b340873080b787b0b470))).map Grid.toRows)
private def box26277_5_gram21_run0 : Option (Grid 12) := box26277_5_gram21_run0Rows.map Grid.ofRows
private theorem box26277_5_gram21_run0_eq : (box26277_5_gram20_left.bind (run row26277Orientation.signs 10 0x30b880b7804387b084b0b340873080b787b0b470)) = box26277_5_gram21_run0 := by decide +kernel

private theorem box26277_5_gram21_run : box26277_5_gram20_left.bind (run row26277Orientation.signs 10 0x30b880b7804387b084b0b340873080b787b0b470) = box26277_5_gram21_run0 :=
  box26277_5_gram21_run0_eq

def box26277_5_gram21 : Tree 12 := .close 10 0x30b880b7804387b084b0b340873080b787b0b470
private theorem box26277_5_gram21_checked : box26277_5_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram21_run (by decide +kernel)

private def box26277_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram20_right.bind (run row26277Orientation.signs 16 0x80b78740843080b7804387b084b080b7804387b084b080b7804384b187b0b470))).map Grid.toRows)
private def box26277_5_gram22_run0 : Option (Grid 12) := box26277_5_gram22_run0Rows.map Grid.ofRows
private theorem box26277_5_gram22_run0_eq : (box26277_5_gram20_right.bind (run row26277Orientation.signs 16 0x80b78740843080b7804387b084b080b7804387b084b080b7804384b187b0b470)) = box26277_5_gram22_run0 := by decide +kernel

private theorem box26277_5_gram22_run : box26277_5_gram20_right.bind (run row26277Orientation.signs 16 0x80b78740843080b7804387b084b080b7804387b084b080b7804384b187b0b470) = box26277_5_gram22_run0 :=
  box26277_5_gram22_run0_eq

def box26277_5_gram22 : Tree 12 := .close 16 0x80b78740843080b7804387b084b080b7804387b084b080b7804384b187b0b470
private theorem box26277_5_gram22_checked : box26277_5_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram22_run (by decide +kernel)

def box26277_5_gram20 : Tree 12 := .split 13 0x80b787b080b787b0847373b880b787b380b3b340b370b140b130 0 7 (48874715552228) box26277_5_gram21 box26277_5_gram22
private theorem box26277_5_gram20_checked : box26277_5_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box26277_5_gram20_run box26277_5_gram20_left_eq box26277_5_gram20_right_eq box26277_5_gram21_checked box26277_5_gram22_checked

private theorem box26277_5_gram23_run : box26277_5_gram19_right.bind (run row26277Orientation.signs 0 0x0) = box26277_5_gram19_right :=
  run_from_zero row26277Orientation.signs 0 box26277_5_gram19_right

private def box26277_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram19_right 0 0 0 7 (48874715552228) false).map Grid.toRows)
private def box26277_5_gram23_left : Option (Grid 12) := box26277_5_gram23_leftRows.map Grid.ofRows
private theorem box26277_5_gram23_left_eq : splitChild? row26277Orientation.signs box26277_5_gram19_right 0 0 0 7 (48874715552228) false = box26277_5_gram23_left := by decide +kernel

private def box26277_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram19_right 0 0 0 7 (48874715552228) true).map Grid.toRows)
private def box26277_5_gram23_right : Option (Grid 12) := box26277_5_gram23_rightRows.map Grid.ofRows
private theorem box26277_5_gram23_right_eq : splitChild? row26277Orientation.signs box26277_5_gram19_right 0 0 0 7 (48874715552228) true = box26277_5_gram23_right := by decide +kernel

private def box26277_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram23_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b370b2702170734071407130))).map Grid.toRows)
private def box26277_5_gram24_run0 : Option (Grid 12) := box26277_5_gram24_run0Rows.map Grid.ofRows
private theorem box26277_5_gram24_run0_eq : (box26277_5_gram23_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b370b2702170734071407130)) = box26277_5_gram24_run0 := by decide +kernel

private theorem box26277_5_gram24_run : box26277_5_gram23_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b370b2702170734071407130) = box26277_5_gram24_run0 :=
  box26277_5_gram24_run0_eq

def box26277_5_gram24 : Tree 12 := .close 14 0x70b880b7807387b282b1b140b13082b7b370b2702170734071407130
private theorem box26277_5_gram24_checked : box26277_5_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram24_run (by decide +kernel)

private def box26277_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram23_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130))).map Grid.toRows)
private def box26277_5_gram25_run0 : Option (Grid 12) := box26277_5_gram25_run0Rows.map Grid.ofRows
private theorem box26277_5_gram25_run0_eq : (box26277_5_gram23_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130)) = box26277_5_gram25_run0 := by decide +kernel

private theorem box26277_5_gram25_run : box26277_5_gram23_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130) = box26277_5_gram25_run0 :=
  box26277_5_gram25_run0_eq

private def box26277_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram25_run0 0 0 0 11 (188717006769765) false).map Grid.toRows)
private def box26277_5_gram25_left : Option (Grid 12) := box26277_5_gram25_leftRows.map Grid.ofRows
private theorem box26277_5_gram25_left_eq : splitChild? row26277Orientation.signs box26277_5_gram25_run0 0 0 0 11 (188717006769765) false = box26277_5_gram25_left := by decide +kernel

private def box26277_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram25_run0 0 0 0 11 (188717006769765) true).map Grid.toRows)
private def box26277_5_gram25_right : Option (Grid 12) := box26277_5_gram25_rightRows.map Grid.ofRows
private theorem box26277_5_gram25_right_eq : splitChild? row26277Orientation.signs box26277_5_gram25_run0 0 0 0 11 (188717006769765) true = box26277_5_gram25_right := by decide +kernel

private def box26277_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram25_left.bind (run row26277Orientation.signs 9 0xb38787b0b370873073b880b787b380b3b340))).map Grid.toRows)
private def box26277_5_gram26_run0 : Option (Grid 12) := box26277_5_gram26_run0Rows.map Grid.ofRows
private theorem box26277_5_gram26_run0_eq : (box26277_5_gram25_left.bind (run row26277Orientation.signs 9 0xb38787b0b370873073b880b787b380b3b340)) = box26277_5_gram26_run0 := by decide +kernel

private theorem box26277_5_gram26_run : box26277_5_gram25_left.bind (run row26277Orientation.signs 9 0xb38787b0b370873073b880b787b380b3b340) = box26277_5_gram26_run0 :=
  box26277_5_gram26_run0_eq

def box26277_5_gram26 : Tree 12 := .close 9 0xb38787b0b370873073b880b787b380b3b340
private theorem box26277_5_gram26_checked : box26277_5_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram26_run (by decide +kernel)

private def box26277_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram25_right.bind (run row26277Orientation.signs 12 0xb28787b382b18730b13073b882b780b787b382b0b270b340))).map Grid.toRows)
private def box26277_5_gram27_run0 : Option (Grid 12) := box26277_5_gram27_run0Rows.map Grid.ofRows
private theorem box26277_5_gram27_run0_eq : (box26277_5_gram25_right.bind (run row26277Orientation.signs 12 0xb28787b382b18730b13073b882b780b787b382b0b270b340)) = box26277_5_gram27_run0 := by decide +kernel

private theorem box26277_5_gram27_run : box26277_5_gram25_right.bind (run row26277Orientation.signs 12 0xb28787b382b18730b13073b882b780b787b382b0b270b340) = box26277_5_gram27_run0 :=
  box26277_5_gram27_run0_eq

def box26277_5_gram27 : Tree 12 := .close 12 0xb28787b382b18730b13073b882b780b787b382b0b270b340
private theorem box26277_5_gram27_checked : box26277_5_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram27_run (by decide +kernel)

def box26277_5_gram25 : Tree 12 := .split 6 0x80b7b3702170734071407130 0 11 (188717006769765) box26277_5_gram26 box26277_5_gram27
private theorem box26277_5_gram25_checked : box26277_5_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box26277_5_gram25_run box26277_5_gram25_left_eq box26277_5_gram25_right_eq box26277_5_gram26_checked box26277_5_gram27_checked

def box26277_5_gram23 : Tree 12 := .split 0 0x0 0 7 (48874715552228) box26277_5_gram24 box26277_5_gram25
private theorem box26277_5_gram23_checked : box26277_5_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box26277_5_gram23_run box26277_5_gram23_left_eq box26277_5_gram23_right_eq box26277_5_gram24_checked box26277_5_gram25_checked

def box26277_5_gram19 : Tree 12 := .split 0 0x0 0 11 (171429514959420) box26277_5_gram20 box26277_5_gram23
private theorem box26277_5_gram19_checked : box26277_5_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box26277_5_gram19_run box26277_5_gram19_left_eq box26277_5_gram19_right_eq box26277_5_gram20_checked box26277_5_gram23_checked

private def box26277_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram18_right.bind (run row26277Orientation.signs 5 0x60727032547032707640))).map Grid.toRows)
private def box26277_5_gram28_run0 : Option (Grid 12) := box26277_5_gram28_run0Rows.map Grid.ofRows
private theorem box26277_5_gram28_run0_eq : (box26277_5_gram18_right.bind (run row26277Orientation.signs 5 0x60727032547032707640)) = box26277_5_gram28_run0 := by decide +kernel

private theorem box26277_5_gram28_run : box26277_5_gram18_right.bind (run row26277Orientation.signs 5 0x60727032547032707640) = box26277_5_gram28_run0 :=
  box26277_5_gram28_run0_eq

private def box26277_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram28_run0 0 0 0 11 (171429514959420) false).map Grid.toRows)
private def box26277_5_gram28_left : Option (Grid 12) := box26277_5_gram28_leftRows.map Grid.ofRows
private theorem box26277_5_gram28_left_eq : splitChild? row26277Orientation.signs box26277_5_gram28_run0 0 0 0 11 (171429514959420) false = box26277_5_gram28_left := by decide +kernel

private def box26277_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram28_run0 0 0 0 11 (171429514959420) true).map Grid.toRows)
private def box26277_5_gram28_right : Option (Grid 12) := box26277_5_gram28_rightRows.map Grid.ofRows
private theorem box26277_5_gram28_right_eq : splitChild? row26277Orientation.signs box26277_5_gram28_run0 0 0 0 11 (171429514959420) true = box26277_5_gram28_right := by decide +kernel

private def box26277_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram28_left.bind (run row26277Orientation.signs 13 0x7032327073b8b6728041b340b27384b1b541b341b270b140b130))).map Grid.toRows)
private def box26277_5_gram29_run0 : Option (Grid 12) := box26277_5_gram29_run0Rows.map Grid.ofRows
private theorem box26277_5_gram29_run0_eq : (box26277_5_gram28_left.bind (run row26277Orientation.signs 13 0x7032327073b8b6728041b340b27384b1b541b341b270b140b130)) = box26277_5_gram29_run0 := by decide +kernel

private theorem box26277_5_gram29_run : box26277_5_gram28_left.bind (run row26277Orientation.signs 13 0x7032327073b8b6728041b340b27384b1b541b341b270b140b130) = box26277_5_gram29_run0 :=
  box26277_5_gram29_run0_eq

private def box26277_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram29_run0 0 0 0 7 (106834688726565) false).map Grid.toRows)
private def box26277_5_gram29_left : Option (Grid 12) := box26277_5_gram29_leftRows.map Grid.ofRows
private theorem box26277_5_gram29_left_eq : splitChild? row26277Orientation.signs box26277_5_gram29_run0 0 0 0 7 (106834688726565) false = box26277_5_gram29_left := by decide +kernel

private def box26277_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram29_run0 0 0 0 7 (106834688726565) true).map Grid.toRows)
private def box26277_5_gram29_right : Option (Grid 12) := box26277_5_gram29_rightRows.map Grid.ofRows
private theorem box26277_5_gram29_right_eq : splitChild? row26277Orientation.signs box26277_5_gram29_run0 0 0 0 7 (106834688726565) true = box26277_5_gram29_right := by decide +kernel

private def box26277_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram29_left.bind (run row26277Orientation.signs 12 0x80b7b387807387b153415041b175547187b0764073407140))).map Grid.toRows)
private def box26277_5_gram30_run0 : Option (Grid 12) := box26277_5_gram30_run0Rows.map Grid.ofRows
private theorem box26277_5_gram30_run0_eq : (box26277_5_gram29_left.bind (run row26277Orientation.signs 12 0x80b7b387807387b153415041b175547187b0764073407140)) = box26277_5_gram30_run0 := by decide +kernel

private theorem box26277_5_gram30_run : box26277_5_gram29_left.bind (run row26277Orientation.signs 12 0x80b7b387807387b153415041b175547187b0764073407140) = box26277_5_gram30_run0 :=
  box26277_5_gram30_run0_eq

private def box26277_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram30_run0 0 0 0 11 (154142023149075) false).map Grid.toRows)
private def box26277_5_gram30_left : Option (Grid 12) := box26277_5_gram30_leftRows.map Grid.ofRows
private theorem box26277_5_gram30_left_eq : splitChild? row26277Orientation.signs box26277_5_gram30_run0 0 0 0 11 (154142023149075) false = box26277_5_gram30_left := by decide +kernel

private def box26277_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram30_run0 0 0 0 11 (154142023149075) true).map Grid.toRows)
private def box26277_5_gram30_right : Option (Grid 12) := box26277_5_gram30_rightRows.map Grid.ofRows
private theorem box26277_5_gram30_right_eq : splitChild? row26277Orientation.signs box26277_5_gram30_run0 0 0 0 11 (154142023149075) true = box26277_5_gram30_right := by decide +kernel

private def box26277_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram30_left.bind (run row26277Orientation.signs 32 0x90a6a09590b4a08490739753a56260526581504184b096509450b430843093b865a898b785b794b754b793b790b780b7b387908790a6a48697b5a28561b4a0846574a083b573857382735273814387b186b176b1b6815481b4308430b130a5b973b885b780b7b387a48685738143804387b186b184b032b0b470b270b640b340b5308430b130))).map Grid.toRows)
private def box26277_5_gram31_run0 : Option (Grid 12) := box26277_5_gram31_run0Rows.map Grid.ofRows
private theorem box26277_5_gram31_run0_eq : (box26277_5_gram30_left.bind (run row26277Orientation.signs 32 0x90a6a09590b4a08490739753a56260526581504184b096509450b430843093b865a898b785b794b754b793b790b780b7b387908790a6a48697b5a28561b4a0846574a083b573857382735273814387b186b176b1b6815481b4308430b130a5b973b885b780b7b387a48685738143804387b186b184b032b0b470b270b640b340b5308430b130)) = box26277_5_gram31_run0 := by decide +kernel

private def box26277_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram31_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b4a08490739753a56260526581504184b096509450b430843093b865a898b785b794b754b793b790b780b7b387908790a6a48697b5a28561b4a0846574a083b573))).map Grid.toRows)
private def box26277_5_gram31_run32 : Option (Grid 12) := box26277_5_gram31_run32Rows.map Grid.ofRows
private theorem box26277_5_gram31_run32_eq : (box26277_5_gram31_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b4a08490739753a56260526581504184b096509450b430843093b865a898b785b794b754b793b790b780b7b387908790a6a48697b5a28561b4a0846574a083b573)) = box26277_5_gram31_run32 := by decide +kernel

private def box26277_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram31_run32.bind (run row26277Orientation.signs 3 0x90a6a09590b4))).map Grid.toRows)
private def box26277_5_gram31_run64 : Option (Grid 12) := box26277_5_gram31_run64Rows.map Grid.ofRows
private theorem box26277_5_gram31_run64_eq : (box26277_5_gram31_run32.bind (run row26277Orientation.signs 3 0x90a6a09590b4)) = box26277_5_gram31_run64 := by decide +kernel

private theorem box26277_5_gram31_run : box26277_5_gram30_left.bind (run row26277Orientation.signs 67 0x90a6a09590b4a08490739753a56260526581504184b096509450b430843093b865a898b785b794b754b793b790b780b7b387908790a6a48697b5a28561b4a0846574a083b573857382735273814387b186b176b1b6815481b4308430b130a5b973b885b780b7b387a48685738143804387b186b184b032b0b470b270b640b340b5308430b130) = box26277_5_gram31_run64 :=
  run_from_eq row26277Orientation.signs 32 35 0x90a6a09590b4a08490739753a56260526581504184b096509450b430843093b865a898b785b794b754b793b790b780b7b387908790a6a48697b5a28561b4a0846574a083b573857382735273814387b186b176b1b6815481b4308430b130a5b973b885b780b7b387a48685738143804387b186b184b032b0b470b270b640b340b5308430b130 box26277_5_gram31_run0_eq (run_from_eq row26277Orientation.signs 32 3 0x90a6a09590b4a08490739753a56260526581504184b096509450b430843093b865a898b785b794b754b793b790b780b7b387908790a6a48697b5a28561b4a0846574a083b573 box26277_5_gram31_run32_eq (box26277_5_gram31_run64_eq))

def box26277_5_gram31 : Tree 12 := .close 67 0x90a6a09590b4a08490739753a56260526581504184b096509450b430843093b865a898b785b794b754b793b790b780b7b387908790a6a48697b5a28561b4a0846574a083b573857382735273814387b186b176b1b6815481b4308430b130a5b973b885b780b7b387a48685738143804387b186b184b032b0b470b270b640b340b5308430b130
private theorem box26277_5_gram31_checked : box26277_5_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram31_run (by decide +kernel)

private def box26277_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram30_right.bind (run row26277Orientation.signs 14 0xb38787b38740b340843073b880b7b38780b387b1b470b340b140b130))).map Grid.toRows)
private def box26277_5_gram32_run0 : Option (Grid 12) := box26277_5_gram32_run0Rows.map Grid.ofRows
private theorem box26277_5_gram32_run0_eq : (box26277_5_gram30_right.bind (run row26277Orientation.signs 14 0xb38787b38740b340843073b880b7b38780b387b1b470b340b140b130)) = box26277_5_gram32_run0 := by decide +kernel

private theorem box26277_5_gram32_run : box26277_5_gram30_right.bind (run row26277Orientation.signs 14 0xb38787b38740b340843073b880b7b38780b387b1b470b340b140b130) = box26277_5_gram32_run0 :=
  box26277_5_gram32_run0_eq

def box26277_5_gram32 : Tree 12 := .close 14 0xb38787b38740b340843073b880b7b38780b387b1b470b340b140b130
private theorem box26277_5_gram32_checked : box26277_5_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram32_run (by decide +kernel)

def box26277_5_gram30 : Tree 12 := .split 12 0x80b7b387807387b153415041b175547187b0764073407140 0 11 (154142023149075) box26277_5_gram31 box26277_5_gram32
private theorem box26277_5_gram30_checked : box26277_5_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box26277_5_gram30_run box26277_5_gram30_left_eq box26277_5_gram30_right_eq box26277_5_gram31_checked box26277_5_gram32_checked

private def box26277_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram29_right.bind (run row26277Orientation.signs 32 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175a16591657364a083b57352738173807384636072703287b186b184b1b68198713250b64076406540634071406140b130a5b9b38797b5916573645273817371536072703287b186b1b2703250b640764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320))).map Grid.toRows)
private def box26277_5_gram33_run0 : Option (Grid 12) := box26277_5_gram33_run0Rows.map Grid.ofRows
private theorem box26277_5_gram33_run0_eq : (box26277_5_gram29_right.bind (run row26277Orientation.signs 32 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175a16591657364a083b57352738173807384636072703287b186b184b1b68198713250b64076406540634071406140b130a5b9b38797b5916573645273817371536072703287b186b1b2703250b640764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320)) = box26277_5_gram33_run0 := by decide +kernel

private def box26277_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram33_run0.bind (run row26277Orientation.signs 32 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175a16591657364a083b57352738173807384636072703287b186b184b1b68198713250b64076406540634071406140b130a5b9b38797b591657364527381737153))).map Grid.toRows)
private def box26277_5_gram33_run32 : Option (Grid 12) := box26277_5_gram33_run32Rows.map Grid.ofRows
private theorem box26277_5_gram33_run32_eq : (box26277_5_gram33_run0.bind (run row26277Orientation.signs 32 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175a16591657364a083b57352738173807384636072703287b186b184b1b68198713250b64076406540634071406140b130a5b9b38797b591657364527381737153)) = box26277_5_gram33_run32 := by decide +kernel

private def box26277_5_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram33_run32.bind (run row26277Orientation.signs 32 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175))).map Grid.toRows)
private def box26277_5_gram33_run64 : Option (Grid 12) := box26277_5_gram33_run64Rows.map Grid.ofRows
private theorem box26277_5_gram33_run64_eq : (box26277_5_gram33_run32.bind (run row26277Orientation.signs 32 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175)) = box26277_5_gram33_run64 := by decide +kernel

private def box26277_5_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram33_run64.bind (run row26277Orientation.signs 32 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a083857392738273527381732173))).map Grid.toRows)
private def box26277_5_gram33_run96 : Option (Grid 12) := box26277_5_gram33_run96Rows.map Grid.ofRows
private theorem box26277_5_gram33_run96_eq : (box26277_5_gram33_run64.bind (run row26277Orientation.signs 32 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a083857392738273527381732173)) = box26277_5_gram33_run96 := by decide +kernel

private def box26277_5_gram33_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram33_run96.bind (run row26277Orientation.signs 8 0xa973a7539753a762a562a352a2919371))).map Grid.toRows)
private def box26277_5_gram33_run128 : Option (Grid 12) := box26277_5_gram33_run128Rows.map Grid.ofRows
private theorem box26277_5_gram33_run128_eq : (box26277_5_gram33_run96.bind (run row26277Orientation.signs 8 0xa973a7539753a762a562a352a2919371)) = box26277_5_gram33_run128 := by decide +kernel

private theorem box26277_5_gram33_run : box26277_5_gram29_right.bind (run row26277Orientation.signs 136 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175a16591657364a083b57352738173807384636072703287b186b184b1b68198713250b64076406540634071406140b130a5b9b38797b5916573645273817371536072703287b186b1b2703250b640764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320) = box26277_5_gram33_run128 :=
  run_from_eq row26277Orientation.signs 32 104 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175a16591657364a083b57352738173807384636072703287b186b184b1b68198713250b64076406540634071406140b130a5b9b38797b5916573645273817371536072703287b186b1b2703250b640764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320 box26277_5_gram33_run0_eq (run_from_eq row26277Orientation.signs 32 72 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175a16591657364a083b57352738173807384636072703287b186b184b1b68198713250b64076406540634071406140b130a5b9b38797b591657364527381737153 box26277_5_gram33_run32_eq (run_from_eq row26277Orientation.signs 32 40 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175 box26277_5_gram33_run64_eq (run_from_eq row26277Orientation.signs 32 8 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a083857392738273527381732173 box26277_5_gram33_run96_eq (box26277_5_gram33_run128_eq))))

def box26277_5_gram33 : Tree 12 := .close 136 0xa973a7539753a762a562a352a29193719261965196a0a590659071406140213061a993b891b896a890b7b38790a6a386a186a285b175a26592659165a084736480b3a08385739273827352738173217384639753a14380436072703287b196b186b184b1b6819871a0618061a1603250b64076406540634071406140b13093b885b793b792b7b387a486a38697b5b175a16591657364a083b57352738173807384636072703287b186b184b1b68198713250b64076406540634071406140b130a5b9b38797b5916573645273817371536072703287b186b1b2703250b640764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320
private theorem box26277_5_gram33_checked : box26277_5_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram33_run (by decide +kernel)

def box26277_5_gram29 : Tree 12 := .split 13 0x7032327073b8b6728041b340b27384b1b541b341b270b140b130 0 7 (106834688726565) box26277_5_gram30 box26277_5_gram33
private theorem box26277_5_gram29_checked : box26277_5_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box26277_5_gram29_run box26277_5_gram29_left_eq box26277_5_gram29_right_eq box26277_5_gram30_checked box26277_5_gram33_checked

private theorem box26277_5_gram34_run : box26277_5_gram28_right.bind (run row26277Orientation.signs 0 0x0) = box26277_5_gram28_right :=
  run_from_zero row26277Orientation.signs 0 box26277_5_gram28_right

private def box26277_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram28_right 0 0 0 7 (106999387251047) false).map Grid.toRows)
private def box26277_5_gram34_left : Option (Grid 12) := box26277_5_gram34_leftRows.map Grid.ofRows
private theorem box26277_5_gram34_left_eq : splitChild? row26277Orientation.signs box26277_5_gram28_right 0 0 0 7 (106999387251047) false = box26277_5_gram34_left := by decide +kernel

private def box26277_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram28_right 0 0 0 7 (106999387251047) true).map Grid.toRows)
private def box26277_5_gram34_right : Option (Grid 12) := box26277_5_gram34_rightRows.map Grid.ofRows
private theorem box26277_5_gram34_right_eq : splitChild? row26277Orientation.signs box26277_5_gram28_right 0 0 0 7 (106999387251047) true = box26277_5_gram34_right := by decide +kernel

private def box26277_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram34_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140))).map Grid.toRows)
private def box26277_5_gram35_run0 : Option (Grid 12) := box26277_5_gram35_run0Rows.map Grid.ofRows
private theorem box26277_5_gram35_run0_eq : (box26277_5_gram34_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140)) = box26277_5_gram35_run0 := by decide +kernel

private theorem box26277_5_gram35_run : box26277_5_gram34_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140) = box26277_5_gram35_run0 :=
  box26277_5_gram35_run0_eq

private def box26277_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram35_run0 0 0 0 11 (188717006769765) false).map Grid.toRows)
private def box26277_5_gram35_left : Option (Grid 12) := box26277_5_gram35_leftRows.map Grid.ofRows
private theorem box26277_5_gram35_left_eq : splitChild? row26277Orientation.signs box26277_5_gram35_run0 0 0 0 11 (188717006769765) false = box26277_5_gram35_left := by decide +kernel

private def box26277_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram35_run0 0 0 0 11 (188717006769765) true).map Grid.toRows)
private def box26277_5_gram35_right : Option (Grid 12) := box26277_5_gram35_rightRows.map Grid.ofRows
private theorem box26277_5_gram35_right_eq : splitChild? row26277Orientation.signs box26277_5_gram35_run0 0 0 0 11 (188717006769765) true = box26277_5_gram35_right := by decide +kernel

private def box26277_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram35_left.bind (run row26277Orientation.signs 9 0xb387873073b880b787b187b0b340b140b130))).map Grid.toRows)
private def box26277_5_gram36_run0 : Option (Grid 12) := box26277_5_gram36_run0Rows.map Grid.ofRows
private theorem box26277_5_gram36_run0_eq : (box26277_5_gram35_left.bind (run row26277Orientation.signs 9 0xb387873073b880b787b187b0b340b140b130)) = box26277_5_gram36_run0 := by decide +kernel

private theorem box26277_5_gram36_run : box26277_5_gram35_left.bind (run row26277Orientation.signs 9 0xb387873073b880b787b187b0b340b140b130) = box26277_5_gram36_run0 :=
  box26277_5_gram36_run0_eq

def box26277_5_gram36 : Tree 12 := .close 9 0xb387873073b880b787b187b0b340b140b130
private theorem box26277_5_gram36_checked : box26277_5_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram36_run (by decide +kernel)

private def box26277_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram35_right.bind (run row26277Orientation.signs 18 0x30b880b7b38787b380b3873282b182b0b3703270b13073b882b780b7b270b340b140b130))).map Grid.toRows)
private def box26277_5_gram37_run0 : Option (Grid 12) := box26277_5_gram37_run0Rows.map Grid.ofRows
private theorem box26277_5_gram37_run0_eq : (box26277_5_gram35_right.bind (run row26277Orientation.signs 18 0x30b880b7b38787b380b3873282b182b0b3703270b13073b882b780b7b270b340b140b130)) = box26277_5_gram37_run0 := by decide +kernel

private theorem box26277_5_gram37_run : box26277_5_gram35_right.bind (run row26277Orientation.signs 18 0x30b880b7b38787b380b3873282b182b0b3703270b13073b882b780b7b270b340b140b130) = box26277_5_gram37_run0 :=
  box26277_5_gram37_run0_eq

def box26277_5_gram37 : Tree 12 := .close 18 0x30b880b7b38787b380b3873282b182b0b3703270b13073b882b780b7b270b340b140b130
private theorem box26277_5_gram37_checked : box26277_5_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram37_run (by decide +kernel)

def box26277_5_gram35 : Tree 12 := .split 8 0x80b787b3b3402130b370327073407140 0 11 (188717006769765) box26277_5_gram36 box26277_5_gram37
private theorem box26277_5_gram35_checked : box26277_5_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box26277_5_gram35_run box26277_5_gram35_left_eq box26277_5_gram35_right_eq box26277_5_gram36_checked box26277_5_gram37_checked

private def box26277_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram34_right.bind (run row26277Orientation.signs 32 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072703287b1325076406540634071406140b130b3877364527381736072703287b1b27032507640634071407364527360728732703282b18261b27032507640634061407364527371536072703286b13250b6407640b34073406340b140b1302130b320657452732173b672607270326371534150415470b2703270764071407320))).map Grid.toRows)
private def box26277_5_gram38_run0 : Option (Grid 12) := box26277_5_gram38_run0Rows.map Grid.ofRows
private theorem box26277_5_gram38_run0_eq : (box26277_5_gram34_right.bind (run row26277Orientation.signs 32 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072703287b1325076406540634071406140b130b3877364527381736072703287b1b27032507640634071407364527360728732703282b18261b27032507640634061407364527371536072703286b13250b6407640b34073406340b140b1302130b320657452732173b672607270326371534150415470b2703270764071407320)) = box26277_5_gram38_run0 := by decide +kernel

private def box26277_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram38_run0.bind (run row26277Orientation.signs 32 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072703287b1325076406540634071406140b130b3877364527381736072703287b1b27032507640634071407364527360728732703282b18261b270325076406340))).map Grid.toRows)
private def box26277_5_gram38_run32 : Option (Grid 12) := box26277_5_gram38_run32Rows.map Grid.ofRows
private theorem box26277_5_gram38_run32_eq : (box26277_5_gram38_run0.bind (run row26277Orientation.signs 32 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072703287b1325076406540634071406140b130b3877364527381736072703287b1b27032507640634071407364527360728732703282b18261b270325076406340)) = box26277_5_gram38_run32 := by decide +kernel

private def box26277_5_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram38_run32.bind (run row26277Orientation.signs 32 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072))).map Grid.toRows)
private def box26277_5_gram38_run64 : Option (Grid 12) := box26277_5_gram38_run64Rows.map Grid.ofRows
private theorem box26277_5_gram38_run64_eq : (box26277_5_gram38_run32.bind (run row26277Orientation.signs 32 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072)) = box26277_5_gram38_run64 := by decide +kernel

private def box26277_5_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram38_run64.bind (run row26277Orientation.signs 14 0x90b490535382937194519051325085b993b891b882b7b38782735273))).map Grid.toRows)
private def box26277_5_gram38_run96 : Option (Grid 12) := box26277_5_gram38_run96Rows.map Grid.ofRows
private theorem box26277_5_gram38_run96_eq : (box26277_5_gram38_run64.bind (run row26277Orientation.signs 14 0x90b490535382937194519051325085b993b891b882b7b38782735273)) = box26277_5_gram38_run96 := by decide +kernel

private theorem box26277_5_gram38_run : box26277_5_gram34_right.bind (run row26277Orientation.signs 110 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072703287b1325076406540634071406140b130b3877364527381736072703287b1b27032507640634071407364527360728732703282b18261b27032507640634061407364527371536072703286b13250b6407640b34073406340b140b1302130b320657452732173b672607270326371534150415470b2703270764071407320) = box26277_5_gram38_run96 :=
  run_from_eq row26277Orientation.signs 32 78 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072703287b1325076406540634071406140b130b3877364527381736072703287b1b27032507640634071407364527360728732703282b18261b27032507640634061407364527371536072703286b13250b6407640b34073406340b140b1302130b320657452732173b672607270326371534150415470b2703270764071407320 box26277_5_gram38_run0_eq (run_from_eq row26277Orientation.signs 32 46 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072703287b1325076406540634071406140b130b3877364527381736072703287b1b27032507640634071407364527360728732703282b18261b270325076406340 box26277_5_gram38_run32_eq (run_from_eq row26277Orientation.signs 32 14 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072 box26277_5_gram38_run64_eq (box26277_5_gram38_run96_eq)))

def box26277_5_gram38 : Tree 12 := .close 110 0x90b490535382937194519051325085b993b891b882b7b38782735273b1738173975387b198713250b230b13093b8b38793b697b591657364b57352738173b53287b1b681987176406540634071406140b130b3879165736481736072703287b1325076406540634071406140b130b3877364527381736072703287b1b27032507640634071407364527360728732703282b18261b27032507640634061407364527371536072703286b13250b6407640b34073406340b140b1302130b320657452732173b672607270326371534150415470b2703270764071407320
private theorem box26277_5_gram38_checked : box26277_5_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram38_run (by decide +kernel)

def box26277_5_gram34 : Tree 12 := .split 0 0x0 0 7 (106999387251047) box26277_5_gram35 box26277_5_gram38
private theorem box26277_5_gram34_checked : box26277_5_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box26277_5_gram34_run box26277_5_gram34_left_eq box26277_5_gram34_right_eq box26277_5_gram35_checked box26277_5_gram38_checked

def box26277_5_gram28 : Tree 12 := .split 5 0x60727032547032707640 0 11 (171429514959420) box26277_5_gram29 box26277_5_gram34
private theorem box26277_5_gram28_checked : box26277_5_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box26277_5_gram28_run box26277_5_gram28_left_eq box26277_5_gram28_right_eq box26277_5_gram29_checked box26277_5_gram34_checked

def box26277_5_gram18 : Tree 12 := .split 0 0x0 0 7 (78765876866771) box26277_5_gram19 box26277_5_gram28
private theorem box26277_5_gram18_checked : box26277_5_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box26277_5_gram18_run box26277_5_gram18_left_eq box26277_5_gram18_right_eq box26277_5_gram19_checked box26277_5_gram28_checked

def box26277_5_gram4 : Tree 12 := .split 0 0x0 0 11 (136854531338731) box26277_5_gram5 box26277_5_gram18
theorem box26277_5_gram4_checked : box26277_5_gram4.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_5_gram4_run box26277_5_gram4_left_eq box26277_5_gram4_right_eq box26277_5_gram5_checked box26277_5_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
