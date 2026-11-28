module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.Bounds

/-! # Gram checks for row 26277 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340))).map Grid.toRows)
private def box26277_7_gram7_run0 : Option (Grid 12) := box26277_7_gram7_run0Rows.map Grid.ofRows
private theorem box26277_7_gram7_run0_eq : (box26277_7_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340)) = box26277_7_gram7_run0 := by decide +kernel

private theorem box26277_7_gram7_run : box26277_7_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340) = box26277_7_gram7_run0 :=
  box26277_7_gram7_run0_eq

private def box26277_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram7_run0 0 0 0 7 (79629503082678) false).map Grid.toRows)
private def box26277_7_gram7_left : Option (Grid 12) := box26277_7_gram7_leftRows.map Grid.ofRows
private theorem box26277_7_gram7_left_eq : splitChild? row26277Orientation.signs box26277_7_gram7_run0 0 0 0 7 (79629503082678) false = box26277_7_gram7_left := by decide +kernel

private def box26277_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram7_run0 0 0 0 7 (79629503082678) true).map Grid.toRows)
private def box26277_7_gram7_right : Option (Grid 12) := box26277_7_gram7_rightRows.map Grid.ofRows
private theorem box26277_7_gram7_right_eq : splitChild? row26277Orientation.signs box26277_7_gram7_run0 0 0 0 7 (79629503082678) true = box26277_7_gram7_right := by decide +kernel

private def box26277_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram7_left.bind (run row26277Orientation.signs 2 0x71407130))).map Grid.toRows)
private def box26277_7_gram8_run0 : Option (Grid 12) := box26277_7_gram8_run0Rows.map Grid.ofRows
private theorem box26277_7_gram8_run0_eq : (box26277_7_gram7_left.bind (run row26277Orientation.signs 2 0x71407130)) = box26277_7_gram8_run0 := by decide +kernel

private theorem box26277_7_gram8_run : box26277_7_gram7_left.bind (run row26277Orientation.signs 2 0x71407130) = box26277_7_gram8_run0 :=
  box26277_7_gram8_run0_eq

private def box26277_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram8_run0 0 0 0 11 (104866720963824) false).map Grid.toRows)
private def box26277_7_gram8_left : Option (Grid 12) := box26277_7_gram8_leftRows.map Grid.ofRows
private theorem box26277_7_gram8_left_eq : splitChild? row26277Orientation.signs box26277_7_gram8_run0 0 0 0 11 (104866720963824) false = box26277_7_gram8_left := by decide +kernel

private def box26277_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram8_run0 0 0 0 11 (104866720963824) true).map Grid.toRows)
private def box26277_7_gram8_right : Option (Grid 12) := box26277_7_gram8_rightRows.map Grid.ofRows
private theorem box26277_7_gram8_right_eq : splitChild? row26277Orientation.signs box26277_7_gram8_run0 0 0 0 11 (104866720963824) true = box26277_7_gram8_right := by decide +kernel

private def box26277_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram8_left.bind (run row26277Orientation.signs 19 0x85b7804387b084b0804384b0b1758043b54184b0547050b78043b54184b0547080b3b340b140))).map Grid.toRows)
private def box26277_7_gram9_run0 : Option (Grid 12) := box26277_7_gram9_run0Rows.map Grid.ofRows
private theorem box26277_7_gram9_run0_eq : (box26277_7_gram8_left.bind (run row26277Orientation.signs 19 0x85b7804387b084b0804384b0b1758043b54184b0547050b78043b54184b0547080b3b340b140)) = box26277_7_gram9_run0 := by decide +kernel

private theorem box26277_7_gram9_run : box26277_7_gram8_left.bind (run row26277Orientation.signs 19 0x85b7804387b084b0804384b0b1758043b54184b0547050b78043b54184b0547080b3b340b140) = box26277_7_gram9_run0 :=
  box26277_7_gram9_run0_eq

private def box26277_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram9_run0 0 0 0 7 (50388052277729) false).map Grid.toRows)
private def box26277_7_gram9_left : Option (Grid 12) := box26277_7_gram9_leftRows.map Grid.ofRows
private theorem box26277_7_gram9_left_eq : splitChild? row26277Orientation.signs box26277_7_gram9_run0 0 0 0 7 (50388052277729) false = box26277_7_gram9_left := by decide +kernel

private def box26277_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram9_run0 0 0 0 7 (50388052277729) true).map Grid.toRows)
private def box26277_7_gram9_right : Option (Grid 12) := box26277_7_gram9_rightRows.map Grid.ofRows
private theorem box26277_7_gram9_right_eq : splitChild? row26277Orientation.signs box26277_7_gram9_run0 0 0 0 7 (50388052277729) true = box26277_7_gram9_right := by decide +kernel

private def box26277_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram9_left.bind (run row26277Orientation.signs 22 0x803180b781758143b041843187b0b140843085b780b7b1758175857380438571b54187b084b0b47073407140))).map Grid.toRows)
private def box26277_7_gram10_run0 : Option (Grid 12) := box26277_7_gram10_run0Rows.map Grid.ofRows
private theorem box26277_7_gram10_run0_eq : (box26277_7_gram9_left.bind (run row26277Orientation.signs 22 0x803180b781758143b041843187b0b140843085b780b7b1758175857380438571b54187b084b0b47073407140)) = box26277_7_gram10_run0 := by decide +kernel

private theorem box26277_7_gram10_run : box26277_7_gram9_left.bind (run row26277Orientation.signs 22 0x803180b781758143b041843187b0b140843085b780b7b1758175857380438571b54187b084b0b47073407140) = box26277_7_gram10_run0 :=
  box26277_7_gram10_run0_eq

def box26277_7_gram10 : Tree 12 := .close 22 0x803180b781758143b041843187b0b140843085b780b7b1758175857380438571b54187b084b0b47073407140
private theorem box26277_7_gram10_checked : box26277_7_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram10_run (by decide +kernel)

private def box26277_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram9_right.bind (run row26277Orientation.signs 8 0x30b1b387b175b54187b0547073407140))).map Grid.toRows)
private def box26277_7_gram11_run0 : Option (Grid 12) := box26277_7_gram11_run0Rows.map Grid.ofRows
private theorem box26277_7_gram11_run0_eq : (box26277_7_gram9_right.bind (run row26277Orientation.signs 8 0x30b1b387b175b54187b0547073407140)) = box26277_7_gram11_run0 := by decide +kernel

private theorem box26277_7_gram11_run : box26277_7_gram9_right.bind (run row26277Orientation.signs 8 0x30b1b387b175b54187b0547073407140) = box26277_7_gram11_run0 :=
  box26277_7_gram11_run0_eq

def box26277_7_gram11 : Tree 12 := .close 8 0x30b1b387b175b54187b0547073407140
private theorem box26277_7_gram11_checked : box26277_7_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram11_run (by decide +kernel)

def box26277_7_gram9 : Tree 12 := .split 19 0x85b7804387b084b0804384b0b1758043b54184b0547050b78043b54184b0547080b3b340b140 0 7 (50388052277729) box26277_7_gram10 box26277_7_gram11
private theorem box26277_7_gram9_checked : box26277_7_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_7_gram9_run box26277_7_gram9_left_eq box26277_7_gram9_right_eq box26277_7_gram10_checked box26277_7_gram11_checked

private def box26277_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram8_right.bind (run row26277Orientation.signs 10 0x804384b080b7804387b084b080b787b080b3b340))).map Grid.toRows)
private def box26277_7_gram12_run0 : Option (Grid 12) := box26277_7_gram12_run0Rows.map Grid.ofRows
private theorem box26277_7_gram12_run0_eq : (box26277_7_gram8_right.bind (run row26277Orientation.signs 10 0x804384b080b7804387b084b080b787b080b3b340)) = box26277_7_gram12_run0 := by decide +kernel

private theorem box26277_7_gram12_run : box26277_7_gram8_right.bind (run row26277Orientation.signs 10 0x804384b080b7804387b084b080b787b080b3b340) = box26277_7_gram12_run0 :=
  box26277_7_gram12_run0_eq

private def box26277_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram12_run0 0 0 0 7 (50388052277729) false).map Grid.toRows)
private def box26277_7_gram12_left : Option (Grid 12) := box26277_7_gram12_leftRows.map Grid.ofRows
private theorem box26277_7_gram12_left_eq : splitChild? row26277Orientation.signs box26277_7_gram12_run0 0 0 0 7 (50388052277729) false = box26277_7_gram12_left := by decide +kernel

private def box26277_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram12_run0 0 0 0 7 (50388052277729) true).map Grid.toRows)
private def box26277_7_gram12_right : Option (Grid 12) := box26277_7_gram12_rightRows.map Grid.ofRows
private theorem box26277_7_gram12_right_eq : splitChild? row26277Orientation.signs box26277_7_gram12_run0 0 0 0 7 (50388052277729) true = box26277_7_gram12_right := by decide +kernel

private def box26277_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram12_left.bind (run row26277Orientation.signs 12 0xb38787b08740b3407340843070b880b7804387b084b0b470))).map Grid.toRows)
private def box26277_7_gram13_run0 : Option (Grid 12) := box26277_7_gram13_run0Rows.map Grid.ofRows
private theorem box26277_7_gram13_run0_eq : (box26277_7_gram12_left.bind (run row26277Orientation.signs 12 0xb38787b08740b3407340843070b880b7804387b084b0b470)) = box26277_7_gram13_run0 := by decide +kernel

private theorem box26277_7_gram13_run : box26277_7_gram12_left.bind (run row26277Orientation.signs 12 0xb38787b08740b3407340843070b880b7804387b084b0b470) = box26277_7_gram13_run0 :=
  box26277_7_gram13_run0_eq

def box26277_7_gram13 : Tree 12 := .close 12 0xb38787b08740b3407340843070b880b7804387b084b0b470
private theorem box26277_7_gram13_checked : box26277_7_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram13_run (by decide +kernel)

private def box26277_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram12_right.bind (run row26277Orientation.signs 20 0x80b7b175804387b084b080b7804387b084b080b78043b54187b084b0b14080b787b0b47054707140))).map Grid.toRows)
private def box26277_7_gram14_run0 : Option (Grid 12) := box26277_7_gram14_run0Rows.map Grid.ofRows
private theorem box26277_7_gram14_run0_eq : (box26277_7_gram12_right.bind (run row26277Orientation.signs 20 0x80b7b175804387b084b080b7804387b084b080b78043b54187b084b0b14080b787b0b47054707140)) = box26277_7_gram14_run0 := by decide +kernel

private theorem box26277_7_gram14_run : box26277_7_gram12_right.bind (run row26277Orientation.signs 20 0x80b7b175804387b084b080b7804387b084b080b78043b54187b084b0b14080b787b0b47054707140) = box26277_7_gram14_run0 :=
  box26277_7_gram14_run0_eq

private def box26277_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram14_run0 0 0 0 11 (121846162535516) false).map Grid.toRows)
private def box26277_7_gram14_left : Option (Grid 12) := box26277_7_gram14_leftRows.map Grid.ofRows
private theorem box26277_7_gram14_left_eq : splitChild? row26277Orientation.signs box26277_7_gram14_run0 0 0 0 11 (121846162535516) false = box26277_7_gram14_left := by decide +kernel

private def box26277_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram14_run0 0 0 0 11 (121846162535516) true).map Grid.toRows)
private def box26277_7_gram14_right : Option (Grid 12) := box26277_7_gram14_rightRows.map Grid.ofRows
private theorem box26277_7_gram14_right_eq : splitChild? row26277Orientation.signs box26277_7_gram14_run0 0 0 0 11 (121846162535516) true = box26277_7_gram14_right := by decide +kernel

private def box26277_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram14_left.bind (run row26277Orientation.signs 13 0x8175814387b084b07140843070b885b780b7804387b084b0b410))).map Grid.toRows)
private def box26277_7_gram15_run0 : Option (Grid 12) := box26277_7_gram15_run0Rows.map Grid.ofRows
private theorem box26277_7_gram15_run0_eq : (box26277_7_gram14_left.bind (run row26277Orientation.signs 13 0x8175814387b084b07140843070b885b780b7804387b084b0b410)) = box26277_7_gram15_run0 := by decide +kernel

private theorem box26277_7_gram15_run : box26277_7_gram14_left.bind (run row26277Orientation.signs 13 0x8175814387b084b07140843070b885b780b7804387b084b0b410) = box26277_7_gram15_run0 :=
  box26277_7_gram15_run0_eq

def box26277_7_gram15 : Tree 12 := .close 13 0x8175814387b084b07140843070b885b780b7804387b084b0b410
private theorem box26277_7_gram15_checked : box26277_7_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram15_run (by decide +kernel)

private def box26277_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram14_right.bind (run row26277Orientation.signs 13 0x87518541874071408430813070b885b780b7804387b084b0b470))).map Grid.toRows)
private def box26277_7_gram16_run0 : Option (Grid 12) := box26277_7_gram16_run0Rows.map Grid.ofRows
private theorem box26277_7_gram16_run0_eq : (box26277_7_gram14_right.bind (run row26277Orientation.signs 13 0x87518541874071408430813070b885b780b7804387b084b0b470)) = box26277_7_gram16_run0 := by decide +kernel

private theorem box26277_7_gram16_run : box26277_7_gram14_right.bind (run row26277Orientation.signs 13 0x87518541874071408430813070b885b780b7804387b084b0b470) = box26277_7_gram16_run0 :=
  box26277_7_gram16_run0_eq

def box26277_7_gram16 : Tree 12 := .close 13 0x87518541874071408430813070b885b780b7804387b084b0b470
private theorem box26277_7_gram16_checked : box26277_7_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram16_run (by decide +kernel)

def box26277_7_gram14 : Tree 12 := .split 20 0x80b7b175804387b084b080b7804387b084b080b78043b54187b084b0b14080b787b0b47054707140 0 11 (121846162535516) box26277_7_gram15 box26277_7_gram16
private theorem box26277_7_gram14_checked : box26277_7_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram14_run box26277_7_gram14_left_eq box26277_7_gram14_right_eq box26277_7_gram15_checked box26277_7_gram16_checked

def box26277_7_gram12 : Tree 12 := .split 10 0x804384b080b7804387b084b080b787b080b3b340 0 7 (50388052277729) box26277_7_gram13 box26277_7_gram14
private theorem box26277_7_gram12_checked : box26277_7_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram12_run box26277_7_gram12_left_eq box26277_7_gram12_right_eq box26277_7_gram13_checked box26277_7_gram14_checked

def box26277_7_gram8 : Tree 12 := .split 2 0x71407130 0 11 (104866720963824) box26277_7_gram9 box26277_7_gram12
private theorem box26277_7_gram8_checked : box26277_7_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_7_gram8_run box26277_7_gram8_left_eq box26277_7_gram8_right_eq box26277_7_gram9_checked box26277_7_gram12_checked

private def box26277_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram7_right.bind (run row26277Orientation.signs 11 0x714065748073b6726072703250415470b27032707640))).map Grid.toRows)
private def box26277_7_gram17_run0 : Option (Grid 12) := box26277_7_gram17_run0Rows.map Grid.ofRows
private theorem box26277_7_gram17_run0_eq : (box26277_7_gram7_right.bind (run row26277Orientation.signs 11 0x714065748073b6726072703250415470b27032707640)) = box26277_7_gram17_run0 := by decide +kernel

private theorem box26277_7_gram17_run : box26277_7_gram7_right.bind (run row26277Orientation.signs 11 0x714065748073b6726072703250415470b27032707640) = box26277_7_gram17_run0 :=
  box26277_7_gram17_run0_eq

private def box26277_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram17_run0 0 0 0 11 (104866720963824) false).map Grid.toRows)
private def box26277_7_gram17_left : Option (Grid 12) := box26277_7_gram17_leftRows.map Grid.ofRows
private theorem box26277_7_gram17_left_eq : splitChild? row26277Orientation.signs box26277_7_gram17_run0 0 0 0 11 (104866720963824) false = box26277_7_gram17_left := by decide +kernel

private def box26277_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram17_run0 0 0 0 11 (104866720963824) true).map Grid.toRows)
private def box26277_7_gram17_right : Option (Grid 12) := box26277_7_gram17_rightRows.map Grid.ofRows
private theorem box26277_7_gram17_right_eq : splitChild? row26277Orientation.signs box26277_7_gram17_run0 0 0 0 11 (104866720963824) true = box26277_7_gram17_right := by decide +kernel

private def box26277_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram17_left.bind (run row26277Orientation.signs 32 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b186b1b6819871b541b341b041652184b021b05470b27032506540b1407140843073b850b7918797b5b175916571b4807381438043703287b186b1b541b341b0415041652184b021b05470b2703250b14071408530843073b852b750b7b27380437032b541b341b04184b032506540b17571b487b380b3b541b270b640b340b140))).map Grid.toRows)
private def box26277_7_gram18_run0 : Option (Grid 12) := box26277_7_gram18_run0Rows.map Grid.ofRows
private theorem box26277_7_gram18_run0_eq : (box26277_7_gram17_left.bind (run row26277Orientation.signs 32 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b186b1b6819871b541b341b041652184b021b05470b27032506540b1407140843073b850b7918797b5b175916571b4807381438043703287b186b1b541b341b0415041652184b021b05470b2703250b14071408530843073b852b750b7b27380437032b541b341b04184b032506540b17571b487b380b3b541b270b640b340b140)) = box26277_7_gram18_run0 := by decide +kernel

private def box26277_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram18_run0.bind (run row26277Orientation.signs 32 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b186b1b6819871b541b341b041652184b021b05470b27032506540b1407140843073b850b7918797b5b175916571b4807381438043703287b186b1b541b341b041))).map Grid.toRows)
private def box26277_7_gram18_run32 : Option (Grid 12) := box26277_7_gram18_run32Rows.map Grid.ofRows
private theorem box26277_7_gram18_run32_eq : (box26277_7_gram18_run0.bind (run row26277Orientation.signs 32 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b186b1b6819871b541b341b041652184b021b05470b27032506540b1407140843073b850b7918797b5b175916571b4807381438043703287b186b1b541b341b041)) = box26277_7_gram18_run32 := by decide +kernel

private def box26277_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram18_run32.bind (run row26277Orientation.signs 32 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b1))).map Grid.toRows)
private def box26277_7_gram18_run64 : Option (Grid 12) := box26277_7_gram18_run64Rows.map Grid.ofRows
private theorem box26277_7_gram18_run64_eq : (box26277_7_gram18_run32.bind (run row26277Orientation.signs 32 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b1)) = box26277_7_gram18_run64 := by decide +kernel

private def box26277_7_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram18_run64.bind (run row26277Orientation.signs 32 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b7))).map Grid.toRows)
private def box26277_7_gram18_run96 : Option (Grid 12) := box26277_7_gram18_run96Rows.map Grid.ofRows
private theorem box26277_7_gram18_run96_eq : (box26277_7_gram18_run64.bind (run row26277Orientation.signs 32 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b7)) = box26277_7_gram18_run96 := by decide +kernel

private def box26277_7_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram18_run96.bind (run row26277Orientation.signs 31 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b38773649873))).map Grid.toRows)
private def box26277_7_gram18_run128 : Option (Grid 12) := box26277_7_gram18_run128Rows.map Grid.ofRows
private theorem box26277_7_gram18_run128_eq : (box26277_7_gram18_run96.bind (run row26277Orientation.signs 31 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b38773649873)) = box26277_7_gram18_run128 := by decide +kernel

private theorem box26277_7_gram18_run : box26277_7_gram17_left.bind (run row26277Orientation.signs 159 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b186b1b6819871b541b341b041652184b021b05470b27032506540b1407140843073b850b7918797b5b175916571b4807381438043703287b186b1b541b341b0415041652184b021b05470b2703250b14071408530843073b852b750b7b27380437032b541b341b04184b032506540b17571b487b380b3b541b270b640b340b140) = box26277_7_gram18_run128 :=
  run_from_eq row26277Orientation.signs 32 127 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b186b1b6819871b541b341b041652184b021b05470b27032506540b1407140843073b850b7918797b5b175916571b4807381438043703287b186b1b541b341b0415041652184b021b05470b2703250b14071408530843073b852b750b7b27380437032b541b341b04184b032506540b17571b487b380b3b541b270b640b340b140 box26277_7_gram18_run0_eq (run_from_eq row26277Orientation.signs 32 95 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b186b1b6819871b541b341b041652184b021b05470b27032506540b1407140843073b850b7918797b5b175916571b4807381438043703287b186b1b541b341b041 box26277_7_gram18_run32_eq (run_from_eq row26277Orientation.signs 32 63 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b1 box26277_7_gram18_run64_eq (run_from_eq row26277Orientation.signs 32 31 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b7 box26277_7_gram18_run96_eq (box26277_7_gram18_run128_eq))))

def box26277_7_gram18 : Tree 12 := .close 159 0x938798a698b5738598759375736497b3857397538753964386b194b1b681b640634085b993b891b896a894b793b798738573975393b893b7b387736498739753607287b186b1b64076406340714093b893b7b38761b460b473649873975381436072703287b1b6819871b541b3413250764063408430631093b873b893b752b7b38797b5b17571b461b460b4b27380738143804387b1b6819871b541b34184b0b1407140843073b8918797b5b175916571b461b4807381438043703287b186b1b6819871b541b341b041652184b021b05470b27032506540b1407140843073b850b7918797b5b175916571b4807381438043703287b186b1b541b341b0415041652184b021b05470b2703250b14071408530843073b852b750b7b27380437032b541b341b04184b032506540b17571b487b380b3b541b270b640b340b140
private theorem box26277_7_gram18_checked : box26277_7_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram18_run (by decide +kernel)

private def box26277_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram17_right.bind (run row26277Orientation.signs 4 0x80b3b541b340b140))).map Grid.toRows)
private def box26277_7_gram19_run0 : Option (Grid 12) := box26277_7_gram19_run0Rows.map Grid.ofRows
private theorem box26277_7_gram19_run0_eq : (box26277_7_gram17_right.bind (run row26277Orientation.signs 4 0x80b3b541b340b140)) = box26277_7_gram19_run0 := by decide +kernel

private theorem box26277_7_gram19_run : box26277_7_gram17_right.bind (run row26277Orientation.signs 4 0x80b3b541b340b140) = box26277_7_gram19_run0 :=
  box26277_7_gram19_run0_eq

private def box26277_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram19_run0 0 0 0 7 (107045449543484) false).map Grid.toRows)
private def box26277_7_gram19_left : Option (Grid 12) := box26277_7_gram19_leftRows.map Grid.ofRows
private theorem box26277_7_gram19_left_eq : splitChild? row26277Orientation.signs box26277_7_gram19_run0 0 0 0 7 (107045449543484) false = box26277_7_gram19_left := by decide +kernel

private def box26277_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram19_run0 0 0 0 7 (107045449543484) true).map Grid.toRows)
private def box26277_7_gram19_right : Option (Grid 12) := box26277_7_gram19_rightRows.map Grid.ofRows
private theorem box26277_7_gram19_right_eq : splitChild? row26277Orientation.signs box26277_7_gram19_run0 0 0 0 7 (107045449543484) true = box26277_7_gram19_right := by decide +kernel

private def box26277_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram19_left.bind (run row26277Orientation.signs 32 0x86a996a898b5987597b39871965093b891b885b790b7b38790879785657480b3b5738573817387b186b1b68198719051b3415341b130541085b7b387918797b591656574b573817387b186b153415041b1305410b387817387b1b341504187b05470b640764050b7b1756072764073407140))).map Grid.toRows)
private def box26277_7_gram20_run0 : Option (Grid 12) := box26277_7_gram20_run0Rows.map Grid.ofRows
private theorem box26277_7_gram20_run0_eq : (box26277_7_gram19_left.bind (run row26277Orientation.signs 32 0x86a996a898b5987597b39871965093b891b885b790b7b38790879785657480b3b5738573817387b186b1b68198719051b3415341b130541085b7b387918797b591656574b573817387b186b153415041b1305410b387817387b1b341504187b05470b640764050b7b1756072764073407140)) = box26277_7_gram20_run0 := by decide +kernel

private def box26277_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram20_run0.bind (run row26277Orientation.signs 25 0x86a996a898b5987597b39871965093b891b885b790b7b38790879785657480b3b5738573817387b186b1b68198719051b341))).map Grid.toRows)
private def box26277_7_gram20_run32 : Option (Grid 12) := box26277_7_gram20_run32Rows.map Grid.ofRows
private theorem box26277_7_gram20_run32_eq : (box26277_7_gram20_run0.bind (run row26277Orientation.signs 25 0x86a996a898b5987597b39871965093b891b885b790b7b38790879785657480b3b5738573817387b186b1b68198719051b341)) = box26277_7_gram20_run32 := by decide +kernel

private theorem box26277_7_gram20_run : box26277_7_gram19_left.bind (run row26277Orientation.signs 57 0x86a996a898b5987597b39871965093b891b885b790b7b38790879785657480b3b5738573817387b186b1b68198719051b3415341b130541085b7b387918797b591656574b573817387b186b153415041b1305410b387817387b1b341504187b05470b640764050b7b1756072764073407140) = box26277_7_gram20_run32 :=
  run_from_eq row26277Orientation.signs 32 25 0x86a996a898b5987597b39871965093b891b885b790b7b38790879785657480b3b5738573817387b186b1b68198719051b3415341b130541085b7b387918797b591656574b573817387b186b153415041b1305410b387817387b1b341504187b05470b640764050b7b1756072764073407140 box26277_7_gram20_run0_eq (box26277_7_gram20_run32_eq)

def box26277_7_gram20 : Tree 12 := .close 57 0x86a996a898b5987597b39871965093b891b885b790b7b38790879785657480b3b5738573817387b186b1b68198719051b3415341b130541085b7b387918797b591656574b573817387b186b153415041b1305410b387817387b1b341504187b05470b640764050b7b1756072764073407140
private theorem box26277_7_gram20_checked : box26277_7_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram20_run (by decide +kernel)

private def box26277_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram19_right.bind (run row26277Orientation.signs 32 0x61a991b898a6a186a1659165a143814396b186b1b681987184b0614084309187a486a38697b5b175916581438043607287b186b1b681b54187b086b084b0b640764065406340b140714061408430b1758073715360727032847163715341504132b0b4705470b370b270764071407320))).map Grid.toRows)
private def box26277_7_gram21_run0 : Option (Grid 12) := box26277_7_gram21_run0Rows.map Grid.ofRows
private theorem box26277_7_gram21_run0_eq : (box26277_7_gram19_right.bind (run row26277Orientation.signs 32 0x61a991b898a6a186a1659165a143814396b186b1b681987184b0614084309187a486a38697b5b175916581438043607287b186b1b681b54187b086b084b0b640764065406340b140714061408430b1758073715360727032847163715341504132b0b4705470b370b270764071407320)) = box26277_7_gram21_run0 := by decide +kernel

private def box26277_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram21_run0.bind (run row26277Orientation.signs 24 0x61a991b898a6a186a1659165a143814396b186b1b681987184b0614084309187a486a38697b5b1759165814380436072))).map Grid.toRows)
private def box26277_7_gram21_run32 : Option (Grid 12) := box26277_7_gram21_run32Rows.map Grid.ofRows
private theorem box26277_7_gram21_run32_eq : (box26277_7_gram21_run0.bind (run row26277Orientation.signs 24 0x61a991b898a6a186a1659165a143814396b186b1b681987184b0614084309187a486a38697b5b1759165814380436072)) = box26277_7_gram21_run32 := by decide +kernel

private theorem box26277_7_gram21_run : box26277_7_gram19_right.bind (run row26277Orientation.signs 56 0x61a991b898a6a186a1659165a143814396b186b1b681987184b0614084309187a486a38697b5b175916581438043607287b186b1b681b54187b086b084b0b640764065406340b140714061408430b1758073715360727032847163715341504132b0b4705470b370b270764071407320) = box26277_7_gram21_run32 :=
  run_from_eq row26277Orientation.signs 32 24 0x61a991b898a6a186a1659165a143814396b186b1b681987184b0614084309187a486a38697b5b175916581438043607287b186b1b681b54187b086b084b0b640764065406340b140714061408430b1758073715360727032847163715341504132b0b4705470b370b270764071407320 box26277_7_gram21_run0_eq (box26277_7_gram21_run32_eq)

def box26277_7_gram21 : Tree 12 := .close 56 0x61a991b898a6a186a1659165a143814396b186b1b681987184b0614084309187a486a38697b5b175916581438043607287b186b1b681b54187b086b084b0b640764065406340b140714061408430b1758073715360727032847163715341504132b0b4705470b370b270764071407320
private theorem box26277_7_gram21_checked : box26277_7_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram21_run (by decide +kernel)

def box26277_7_gram19 : Tree 12 := .split 4 0x80b3b541b340b140 0 7 (107045449543484) box26277_7_gram20 box26277_7_gram21
private theorem box26277_7_gram19_checked : box26277_7_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram19_run box26277_7_gram19_left_eq box26277_7_gram19_right_eq box26277_7_gram20_checked box26277_7_gram21_checked

def box26277_7_gram17 : Tree 12 := .split 11 0x714065748073b6726072703250415470b27032707640 0 11 (104866720963824) box26277_7_gram18 box26277_7_gram19
private theorem box26277_7_gram17_checked : box26277_7_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram17_run box26277_7_gram17_left_eq box26277_7_gram17_right_eq box26277_7_gram18_checked box26277_7_gram19_checked

def box26277_7_gram7 : Tree 12 := .split 3 0xb130b273b340 0 7 (79629503082678) box26277_7_gram8 box26277_7_gram17
theorem box26277_7_gram7_checked : box26277_7_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_7_gram7_run box26277_7_gram7_left_eq box26277_7_gram7_right_eq box26277_7_gram8_checked box26277_7_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
