module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box14.Bounds

/-! # Gram checks for row 28249 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box28249_14_gram1_run : box28249_14_gram0_left.bind (run row28249Orientation.signs 0 0x0) = box28249_14_gram0_left :=
  run_from_zero row28249Orientation.signs 0 box28249_14_gram0_left

private def box28249_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram0_left 0 0 0 7 (82523017796489) false).map Grid.toRows)
private def box28249_14_gram1_left : Option (Grid 12) := box28249_14_gram1_leftRows.map Grid.ofRows
private theorem box28249_14_gram1_left_eq : splitChild? row28249Orientation.signs box28249_14_gram0_left 0 0 0 7 (82523017796489) false = box28249_14_gram1_left := by decide +kernel

private def box28249_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram0_left 0 0 0 7 (82523017796489) true).map Grid.toRows)
private def box28249_14_gram1_right : Option (Grid 12) := box28249_14_gram1_rightRows.map Grid.ofRows
private theorem box28249_14_gram1_right_eq : splitChild? row28249Orientation.signs box28249_14_gram0_left 0 0 0 7 (82523017796489) true = box28249_14_gram1_right := by decide +kernel

private def box28249_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram1_left.bind (run row28249Orientation.signs 4 0xa953879397407340))).map Grid.toRows)
private def box28249_14_gram2_run0 : Option (Grid 12) := box28249_14_gram2_run0Rows.map Grid.ofRows
private theorem box28249_14_gram2_run0_eq : (box28249_14_gram1_left.bind (run row28249Orientation.signs 4 0xa953879397407340)) = box28249_14_gram2_run0 := by decide +kernel

private theorem box28249_14_gram2_run : box28249_14_gram1_left.bind (run row28249Orientation.signs 4 0xa953879397407340) = box28249_14_gram2_run0 :=
  box28249_14_gram2_run0_eq

private def box28249_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram2_run0 0 0 0 10 (-127101520441975) false).map Grid.toRows)
private def box28249_14_gram2_left : Option (Grid 12) := box28249_14_gram2_leftRows.map Grid.ofRows
private theorem box28249_14_gram2_left_eq : splitChild? row28249Orientation.signs box28249_14_gram2_run0 0 0 0 10 (-127101520441975) false = box28249_14_gram2_left := by decide +kernel

private def box28249_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram2_run0 0 0 0 10 (-127101520441975) true).map Grid.toRows)
private def box28249_14_gram2_right : Option (Grid 12) := box28249_14_gram2_rightRows.map Grid.ofRows
private theorem box28249_14_gram2_right_eq : splitChild? row28249Orientation.signs box28249_14_gram2_run0 0 0 0 10 (-127101520441975) true = box28249_14_gram2_right := by decide +kernel

private def box28249_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram2_left.bind (run row28249Orientation.signs 9 0xa981a971a190a970a9407140713070a8a091))).map Grid.toRows)
private def box28249_14_gram3_run0 : Option (Grid 12) := box28249_14_gram3_run0Rows.map Grid.ofRows
private theorem box28249_14_gram3_run0_eq : (box28249_14_gram2_left.bind (run row28249Orientation.signs 9 0xa981a971a190a970a9407140713070a8a091)) = box28249_14_gram3_run0 := by decide +kernel

private theorem box28249_14_gram3_run : box28249_14_gram2_left.bind (run row28249Orientation.signs 9 0xa981a971a190a970a9407140713070a8a091) = box28249_14_gram3_run0 :=
  box28249_14_gram3_run0_eq

def box28249_14_gram3 : Tree 12 := .close 9 0xa981a971a190a970a9407140713070a8a091
private theorem box28249_14_gram3_checked : box28249_14_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram3_run (by decide +kernel)

private def box28249_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram2_right.bind (run row28249Orientation.signs 11 0x80a7a0848793a0837043a470a37073a8a490a390a970))).map Grid.toRows)
private def box28249_14_gram4_run0 : Option (Grid 12) := box28249_14_gram4_run0Rows.map Grid.ofRows
private theorem box28249_14_gram4_run0_eq : (box28249_14_gram2_right.bind (run row28249Orientation.signs 11 0x80a7a0848793a0837043a470a37073a8a490a390a970)) = box28249_14_gram4_run0 := by decide +kernel

private theorem box28249_14_gram4_run : box28249_14_gram2_right.bind (run row28249Orientation.signs 11 0x80a7a0848793a0837043a470a37073a8a490a390a970) = box28249_14_gram4_run0 :=
  box28249_14_gram4_run0_eq

def box28249_14_gram4 : Tree 12 := .close 11 0x80a7a0848793a0837043a470a37073a8a490a390a970
private theorem box28249_14_gram4_checked : box28249_14_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box28249_14_gram4_run (by decide +kernel)

def box28249_14_gram2 : Tree 12 := .split 4 0xa953879397407340 0 10 (-127101520441975) box28249_14_gram3 box28249_14_gram4
private theorem box28249_14_gram2_checked : box28249_14_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box28249_14_gram2_run box28249_14_gram2_left_eq box28249_14_gram2_right_eq box28249_14_gram3_checked box28249_14_gram4_checked

private def box28249_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram1_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_14_gram5_run0 : Option (Grid 12) := box28249_14_gram5_run0Rows.map Grid.ofRows
private theorem box28249_14_gram5_run0_eq : (box28249_14_gram1_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_14_gram5_run0 := by decide +kernel

private theorem box28249_14_gram5_run : box28249_14_gram1_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_14_gram5_run0 :=
  box28249_14_gram5_run0_eq

private def box28249_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram5_run0 0 0 0 10 (-127892599045990) false).map Grid.toRows)
private def box28249_14_gram5_left : Option (Grid 12) := box28249_14_gram5_leftRows.map Grid.ofRows
private theorem box28249_14_gram5_left_eq : splitChild? row28249Orientation.signs box28249_14_gram5_run0 0 0 0 10 (-127892599045990) false = box28249_14_gram5_left := by decide +kernel

private def box28249_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram5_run0 0 0 0 10 (-127892599045990) true).map Grid.toRows)
private def box28249_14_gram5_right : Option (Grid 12) := box28249_14_gram5_rightRows.map Grid.ofRows
private theorem box28249_14_gram5_right_eq : splitChild? row28249Orientation.signs box28249_14_gram5_run0 0 0 0 10 (-127892599045990) true = box28249_14_gram5_right := by decide +kernel

private def box28249_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram5_left.bind (run row28249Orientation.signs 2 0xa091a981))).map Grid.toRows)
private def box28249_14_gram6_run0 : Option (Grid 12) := box28249_14_gram6_run0Rows.map Grid.ofRows
private theorem box28249_14_gram6_run0_eq : (box28249_14_gram5_left.bind (run row28249Orientation.signs 2 0xa091a981)) = box28249_14_gram6_run0 := by decide +kernel

private theorem box28249_14_gram6_run : box28249_14_gram5_left.bind (run row28249Orientation.signs 2 0xa091a981) = box28249_14_gram6_run0 :=
  box28249_14_gram6_run0_eq

private def box28249_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram6_run0 0 0 0 7 (108146701759614) false).map Grid.toRows)
private def box28249_14_gram6_left : Option (Grid 12) := box28249_14_gram6_leftRows.map Grid.ofRows
private theorem box28249_14_gram6_left_eq : splitChild? row28249Orientation.signs box28249_14_gram6_run0 0 0 0 7 (108146701759614) false = box28249_14_gram6_left := by decide +kernel

private def box28249_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram6_run0 0 0 0 7 (108146701759614) true).map Grid.toRows)
private def box28249_14_gram6_right : Option (Grid 12) := box28249_14_gram6_rightRows.map Grid.ofRows
private theorem box28249_14_gram6_right_eq : splitChild? row28249Orientation.signs box28249_14_gram6_run0 0 0 0 7 (108146701759614) true = box28249_14_gram6_right := by decide +kernel

private def box28249_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram6_left.bind (run row28249Orientation.signs 11 0xa0878793807387a1a09187a0a1907190a97097407340))).map Grid.toRows)
private def box28249_14_gram7_run0 : Option (Grid 12) := box28249_14_gram7_run0Rows.map Grid.ofRows
private theorem box28249_14_gram7_run0_eq : (box28249_14_gram6_left.bind (run row28249Orientation.signs 11 0xa0878793807387a1a09187a0a1907190a97097407340)) = box28249_14_gram7_run0 := by decide +kernel

private theorem box28249_14_gram7_run : box28249_14_gram6_left.bind (run row28249Orientation.signs 11 0xa0878793807387a1a09187a0a1907190a97097407340) = box28249_14_gram7_run0 :=
  box28249_14_gram7_run0_eq

def box28249_14_gram7 : Tree 12 := .close 11 0xa0878793807387a1a09187a0a1907190a97097407340
private theorem box28249_14_gram7_checked : box28249_14_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram7_run (by decide +kernel)

private def box28249_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram6_right.bind (run row28249Orientation.signs 20 0x7032a2703270714021307032a091a971a190327097405210719421739743703287a0327071407320))).map Grid.toRows)
private def box28249_14_gram8_run0 : Option (Grid 12) := box28249_14_gram8_run0Rows.map Grid.ofRows
private theorem box28249_14_gram8_run0_eq : (box28249_14_gram6_right.bind (run row28249Orientation.signs 20 0x7032a2703270714021307032a091a971a190327097405210719421739743703287a0327071407320)) = box28249_14_gram8_run0 := by decide +kernel

private theorem box28249_14_gram8_run : box28249_14_gram6_right.bind (run row28249Orientation.signs 20 0x7032a2703270714021307032a091a971a190327097405210719421739743703287a0327071407320) = box28249_14_gram8_run0 :=
  box28249_14_gram8_run0_eq

private def box28249_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram8_run0 0 0 0 10 (-147659254681916) false).map Grid.toRows)
private def box28249_14_gram8_left : Option (Grid 12) := box28249_14_gram8_leftRows.map Grid.ofRows
private theorem box28249_14_gram8_left_eq : splitChild? row28249Orientation.signs box28249_14_gram8_run0 0 0 0 10 (-147659254681916) false = box28249_14_gram8_left := by decide +kernel

private def box28249_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram8_run0 0 0 0 10 (-147659254681916) true).map Grid.toRows)
private def box28249_14_gram8_right : Option (Grid 12) := box28249_14_gram8_rightRows.map Grid.ofRows
private theorem box28249_14_gram8_right_eq : splitChild? row28249Orientation.signs box28249_14_gram8_run0 0 0 0 10 (-147659254681916) true = box28249_14_gram8_right := by decide +kernel

private def box28249_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram8_left.bind (run row28249Orientation.signs 32 0xb296b9a5ba85b273b75385b253b2b782b382b352753275a1a981a971854192a0a19095109210321050a952b852a72187b296718484938273817397a187a195a175a152a1a981a971854192a032a0a190a970a270b9509840a230a3209510b0a8718481738073ba5387a154a150a1a391a091a981a481a190a970a270a320))).map Grid.toRows)
private def box28249_14_gram9_run0 : Option (Grid 12) := box28249_14_gram9_run0Rows.map Grid.ofRows
private theorem box28249_14_gram9_run0_eq : (box28249_14_gram8_left.bind (run row28249Orientation.signs 32 0xb296b9a5ba85b273b75385b253b2b782b382b352753275a1a981a971854192a0a19095109210321050a952b852a72187b296718484938273817397a187a195a175a152a1a981a971854192a032a0a190a970a270b9509840a230a3209510b0a8718481738073ba5387a154a150a1a391a091a981a481a190a970a270a320)) = box28249_14_gram9_run0 := by decide +kernel

private def box28249_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram9_run0.bind (run row28249Orientation.signs 31 0xb296b9a5ba85b273b75385b253b2b782b382b352753275a1a981a971854192a0a19095109210321050a952b852a72187b296718484938273817397a187a1))).map Grid.toRows)
private def box28249_14_gram9_run32 : Option (Grid 12) := box28249_14_gram9_run32Rows.map Grid.ofRows
private theorem box28249_14_gram9_run32_eq : (box28249_14_gram9_run0.bind (run row28249Orientation.signs 31 0xb296b9a5ba85b273b75385b253b2b782b382b352753275a1a981a971854192a0a19095109210321050a952b852a72187b296718484938273817397a187a1)) = box28249_14_gram9_run32 := by decide +kernel

private theorem box28249_14_gram9_run : box28249_14_gram8_left.bind (run row28249Orientation.signs 63 0xb296b9a5ba85b273b75385b253b2b782b382b352753275a1a981a971854192a0a19095109210321050a952b852a72187b296718484938273817397a187a195a175a152a1a981a971854192a032a0a190a970a270b9509840a230a3209510b0a8718481738073ba5387a154a150a1a391a091a981a481a190a970a270a320) = box28249_14_gram9_run32 :=
  run_from_eq row28249Orientation.signs 32 31 0xb296b9a5ba85b273b75385b253b2b782b382b352753275a1a981a971854192a0a19095109210321050a952b852a72187b296718484938273817397a187a195a175a152a1a981a971854192a032a0a190a970a270b9509840a230a3209510b0a8718481738073ba5387a154a150a1a391a091a981a481a190a970a270a320 box28249_14_gram9_run0_eq (box28249_14_gram9_run32_eq)

def box28249_14_gram9 : Tree 12 := .close 63 0xb296b9a5ba85b273b75385b253b2b782b382b352753275a1a981a971854192a0a19095109210321050a952b852a72187b296718484938273817397a187a195a175a152a1a981a971854192a032a0a190a970a270b9509840a230a3209510b0a8718481738073ba5387a154a150a1a391a091a981a481a190a970a270a320
private theorem box28249_14_gram9_checked : box28249_14_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram9_run (by decide +kernel)

private def box28249_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram8_right.bind (run row28249Orientation.signs 30 0xba53a320951050a98073a382703287a1a98132a0a190a970a270951050a9703232a07140a320951050a9a382a270951050a9827387a1a981a190a970))).map Grid.toRows)
private def box28249_14_gram10_run0 : Option (Grid 12) := box28249_14_gram10_run0Rows.map Grid.ofRows
private theorem box28249_14_gram10_run0_eq : (box28249_14_gram8_right.bind (run row28249Orientation.signs 30 0xba53a320951050a98073a382703287a1a98132a0a190a970a270951050a9703232a07140a320951050a9a382a270951050a9827387a1a981a190a970)) = box28249_14_gram10_run0 := by decide +kernel

private theorem box28249_14_gram10_run : box28249_14_gram8_right.bind (run row28249Orientation.signs 30 0xba53a320951050a98073a382703287a1a98132a0a190a970a270951050a9703232a07140a320951050a9a382a270951050a9827387a1a981a190a970) = box28249_14_gram10_run0 :=
  box28249_14_gram10_run0_eq

private def box28249_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram10_run0 0 0 0 10 (-137775926863953) false).map Grid.toRows)
private def box28249_14_gram10_left : Option (Grid 12) := box28249_14_gram10_leftRows.map Grid.ofRows
private theorem box28249_14_gram10_left_eq : splitChild? row28249Orientation.signs box28249_14_gram10_run0 0 0 0 10 (-137775926863953) false = box28249_14_gram10_left := by decide +kernel

private def box28249_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram10_run0 0 0 0 10 (-137775926863953) true).map Grid.toRows)
private def box28249_14_gram10_right : Option (Grid 12) := box28249_14_gram10_rightRows.map Grid.ofRows
private theorem box28249_14_gram10_right_eq : splitChild? row28249Orientation.signs box28249_14_gram10_run0 0 0 0 10 (-137775926863953) true = box28249_14_gram10_right := by decide +kernel

private def box28249_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram10_left.bind (run row28249Orientation.signs 25 0x52b8b29682a352a3a273a38292a082a032a0b95085309510521050a9b0a880a3a983a2832173ba53a38282a032a0a270a320))).map Grid.toRows)
private def box28249_14_gram11_run0 : Option (Grid 12) := box28249_14_gram11_run0Rows.map Grid.ofRows
private theorem box28249_14_gram11_run0_eq : (box28249_14_gram10_left.bind (run row28249Orientation.signs 25 0x52b8b29682a352a3a273a38292a082a032a0b95085309510521050a9b0a880a3a983a2832173ba53a38282a032a0a270a320)) = box28249_14_gram11_run0 := by decide +kernel

private theorem box28249_14_gram11_run : box28249_14_gram10_left.bind (run row28249Orientation.signs 25 0x52b8b29682a352a3a273a38292a082a032a0b95085309510521050a9b0a880a3a983a2832173ba53a38282a032a0a270a320) = box28249_14_gram11_run0 :=
  box28249_14_gram11_run0_eq

def box28249_14_gram11 : Tree 12 := .close 25 0x52b8b29682a352a3a273a38292a082a032a0b95085309510521050a9b0a880a3a983a2832173ba53a38282a032a0a270a320
private theorem box28249_14_gram11_checked : box28249_14_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram11_run (by decide +kernel)

private def box28249_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram10_right.bind (run row28249Orientation.signs 32 0x805385b253b2b382853252a1a190a230a1302130a320b29682a352a380a3a983a27352732173a38275a192a082a032a0a190a270b950a230a320951050a9b0a875a380a3a983a382703282a032a0a270))).map Grid.toRows)
private def box28249_14_gram12_run0 : Option (Grid 12) := box28249_14_gram12_run0Rows.map Grid.ofRows
private theorem box28249_14_gram12_run0_eq : (box28249_14_gram10_right.bind (run row28249Orientation.signs 32 0x805385b253b2b382853252a1a190a230a1302130a320b29682a352a380a3a983a27352732173a38275a192a082a032a0a190a270b950a230a320951050a9b0a875a380a3a983a382703282a032a0a270)) = box28249_14_gram12_run0 := by decide +kernel

private def box28249_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram12_run0.bind (run row28249Orientation.signs 8 0x805385b253b2b382853252a1a190a230))).map Grid.toRows)
private def box28249_14_gram12_run32 : Option (Grid 12) := box28249_14_gram12_run32Rows.map Grid.ofRows
private theorem box28249_14_gram12_run32_eq : (box28249_14_gram12_run0.bind (run row28249Orientation.signs 8 0x805385b253b2b382853252a1a190a230)) = box28249_14_gram12_run32 := by decide +kernel

private theorem box28249_14_gram12_run : box28249_14_gram10_right.bind (run row28249Orientation.signs 40 0x805385b253b2b382853252a1a190a230a1302130a320b29682a352a380a3a983a27352732173a38275a192a082a032a0a190a270b950a230a320951050a9b0a875a380a3a983a382703282a032a0a270) = box28249_14_gram12_run32 :=
  run_from_eq row28249Orientation.signs 32 8 0x805385b253b2b382853252a1a190a230a1302130a320b29682a352a380a3a983a27352732173a38275a192a082a032a0a190a270b950a230a320951050a9b0a875a380a3a983a382703282a032a0a270 box28249_14_gram12_run0_eq (box28249_14_gram12_run32_eq)

def box28249_14_gram12 : Tree 12 := .close 40 0x805385b253b2b382853252a1a190a230a1302130a320b29682a352a380a3a983a27352732173a38275a192a082a032a0a190a270b950a230a320951050a9b0a875a380a3a983a382703282a032a0a270
private theorem box28249_14_gram12_checked : box28249_14_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box28249_14_gram12_run (by decide +kernel)

def box28249_14_gram10 : Tree 12 := .split 30 0xba53a320951050a98073a382703287a1a98132a0a190a970a270951050a9703232a07140a320951050a9a382a270951050a9827387a1a981a190a970 0 10 (-137775926863953) box28249_14_gram11 box28249_14_gram12
private theorem box28249_14_gram10_checked : box28249_14_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box28249_14_gram10_run box28249_14_gram10_left_eq box28249_14_gram10_right_eq box28249_14_gram11_checked box28249_14_gram12_checked

def box28249_14_gram8 : Tree 12 := .split 20 0x7032a2703270714021307032a091a971a190327097405210719421739743703287a0327071407320 0 10 (-147659254681916) box28249_14_gram9 box28249_14_gram10
private theorem box28249_14_gram8_checked : box28249_14_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box28249_14_gram8_run box28249_14_gram8_left_eq box28249_14_gram8_right_eq box28249_14_gram9_checked box28249_14_gram10_checked

def box28249_14_gram6 : Tree 12 := .split 2 0xa091a981 0 7 (108146701759614) box28249_14_gram7 box28249_14_gram8
private theorem box28249_14_gram6_checked : box28249_14_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box28249_14_gram6_run box28249_14_gram6_left_eq box28249_14_gram6_right_eq box28249_14_gram7_checked box28249_14_gram8_checked

private def box28249_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram5_right.bind (run row28249Orientation.signs 1 0xa981))).map Grid.toRows)
private def box28249_14_gram13_run0 : Option (Grid 12) := box28249_14_gram13_run0Rows.map Grid.ofRows
private theorem box28249_14_gram13_run0_eq : (box28249_14_gram5_right.bind (run row28249Orientation.signs 1 0xa981)) = box28249_14_gram13_run0 := by decide +kernel

private theorem box28249_14_gram13_run : box28249_14_gram5_right.bind (run row28249Orientation.signs 1 0xa981) = box28249_14_gram13_run0 :=
  box28249_14_gram13_run0_eq

private def box28249_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram13_run0 0 0 0 7 (108146701759614) false).map Grid.toRows)
private def box28249_14_gram13_left : Option (Grid 12) := box28249_14_gram13_leftRows.map Grid.ofRows
private theorem box28249_14_gram13_left_eq : splitChild? row28249Orientation.signs box28249_14_gram13_run0 0 0 0 7 (108146701759614) false = box28249_14_gram13_left := by decide +kernel

private def box28249_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram13_run0 0 0 0 7 (108146701759614) true).map Grid.toRows)
private def box28249_14_gram13_right : Option (Grid 12) := box28249_14_gram13_rightRows.map Grid.ofRows
private theorem box28249_14_gram13_right_eq : splitChild? row28249Orientation.signs box28249_14_gram13_run0 0 0 0 7 (108146701759614) true = box28249_14_gram13_right := by decide +kernel

private def box28249_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram13_left.bind (run row28249Orientation.signs 8 0x8793a47071407394a4907190a9709740))).map Grid.toRows)
private def box28249_14_gram14_run0 : Option (Grid 12) := box28249_14_gram14_run0Rows.map Grid.ofRows
private theorem box28249_14_gram14_run0_eq : (box28249_14_gram13_left.bind (run row28249Orientation.signs 8 0x8793a47071407394a4907190a9709740)) = box28249_14_gram14_run0 := by decide +kernel

private theorem box28249_14_gram14_run : box28249_14_gram13_left.bind (run row28249Orientation.signs 8 0x8793a47071407394a4907190a9709740) = box28249_14_gram14_run0 :=
  box28249_14_gram14_run0_eq

private def box28249_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram14_run0 0 0 0 10 (-104172886272697) false).map Grid.toRows)
private def box28249_14_gram14_left : Option (Grid 12) := box28249_14_gram14_leftRows.map Grid.ofRows
private theorem box28249_14_gram14_left_eq : splitChild? row28249Orientation.signs box28249_14_gram14_run0 0 0 0 10 (-104172886272697) false = box28249_14_gram14_left := by decide +kernel

private def box28249_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram14_run0 0 0 0 10 (-104172886272697) true).map Grid.toRows)
private def box28249_14_gram14_right : Option (Grid 12) := box28249_14_gram14_rightRows.map Grid.ofRows
private theorem box28249_14_gram14_right_eq : splitChild? row28249Orientation.signs box28249_14_gram14_run0 0 0 0 10 (-104172886272697) true = box28249_14_gram14_right := by decide +kernel

private def box28249_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram14_left.bind (run row28249Orientation.signs 9 0xa08484939873807387a1a48187a0a190a470))).map Grid.toRows)
private def box28249_14_gram15_run0 : Option (Grid 12) := box28249_14_gram15_run0Rows.map Grid.ofRows
private theorem box28249_14_gram15_run0_eq : (box28249_14_gram14_left.bind (run row28249Orientation.signs 9 0xa08484939873807387a1a48187a0a190a470)) = box28249_14_gram15_run0 := by decide +kernel

private theorem box28249_14_gram15_run : box28249_14_gram14_left.bind (run row28249Orientation.signs 9 0xa08484939873807387a1a48187a0a190a470) = box28249_14_gram15_run0 :=
  box28249_14_gram15_run0_eq

def box28249_14_gram15 : Tree 12 := .close 9 0xa08484939873807387a1a48187a0a190a470
private theorem box28249_14_gram15_checked : box28249_14_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram15_run (by decide +kernel)

private def box28249_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram14_right.bind (run row28249Orientation.signs 15 0xa084a083807387a187a0a490a190a37073a880a3a983a970a470a370a340))).map Grid.toRows)
private def box28249_14_gram16_run0 : Option (Grid 12) := box28249_14_gram16_run0Rows.map Grid.ofRows
private theorem box28249_14_gram16_run0_eq : (box28249_14_gram14_right.bind (run row28249Orientation.signs 15 0xa084a083807387a187a0a490a190a37073a880a3a983a970a470a370a340)) = box28249_14_gram16_run0 := by decide +kernel

private theorem box28249_14_gram16_run : box28249_14_gram14_right.bind (run row28249Orientation.signs 15 0xa084a083807387a187a0a490a190a37073a880a3a983a970a470a370a340) = box28249_14_gram16_run0 :=
  box28249_14_gram16_run0_eq

def box28249_14_gram16 : Tree 12 := .close 15 0xa084a083807387a187a0a490a190a37073a880a3a983a970a470a370a340
private theorem box28249_14_gram16_checked : box28249_14_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box28249_14_gram16_run (by decide +kernel)

def box28249_14_gram14 : Tree 12 := .split 8 0x8793a47071407394a4907190a9709740 0 10 (-104172886272697) box28249_14_gram15 box28249_14_gram16
private theorem box28249_14_gram14_checked : box28249_14_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box28249_14_gram14_run box28249_14_gram14_left_eq box28249_14_gram14_right_eq box28249_14_gram15_checked box28249_14_gram16_checked

private def box28249_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram13_right.bind (run row28249Orientation.signs 3 0x52a7a2707320))).map Grid.toRows)
private def box28249_14_gram17_run0 : Option (Grid 12) := box28249_14_gram17_run0Rows.map Grid.ofRows
private theorem box28249_14_gram17_run0_eq : (box28249_14_gram13_right.bind (run row28249Orientation.signs 3 0x52a7a2707320)) = box28249_14_gram17_run0 := by decide +kernel

private theorem box28249_14_gram17_run : box28249_14_gram13_right.bind (run row28249Orientation.signs 3 0x52a7a2707320) = box28249_14_gram17_run0 :=
  box28249_14_gram17_run0_eq

private def box28249_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram17_run0 0 0 0 10 (-104172886272697) false).map Grid.toRows)
private def box28249_14_gram17_left : Option (Grid 12) := box28249_14_gram17_leftRows.map Grid.ofRows
private theorem box28249_14_gram17_left_eq : splitChild? row28249Orientation.signs box28249_14_gram17_run0 0 0 0 10 (-104172886272697) false = box28249_14_gram17_left := by decide +kernel

private def box28249_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram17_run0 0 0 0 10 (-104172886272697) true).map Grid.toRows)
private def box28249_14_gram17_right : Option (Grid 12) := box28249_14_gram17_rightRows.map Grid.ofRows
private theorem box28249_14_gram17_right_eq : splitChild? row28249Orientation.signs box28249_14_gram17_run0 0 0 0 10 (-104172886272697) true = box28249_14_gram17_right := by decide +kernel

private def box28249_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram17_left.bind (run row28249Orientation.signs 12 0xa2702130703232a0a270a320703232a0a370a270703232a0))).map Grid.toRows)
private def box28249_14_gram18_run0 : Option (Grid 12) := box28249_14_gram18_run0Rows.map Grid.ofRows
private theorem box28249_14_gram18_run0_eq : (box28249_14_gram17_left.bind (run row28249Orientation.signs 12 0xa2702130703232a0a270a320703232a0a370a270703232a0)) = box28249_14_gram18_run0 := by decide +kernel

private theorem box28249_14_gram18_run : box28249_14_gram17_left.bind (run row28249Orientation.signs 12 0xa2702130703232a0a270a320703232a0a370a270703232a0) = box28249_14_gram18_run0 :=
  box28249_14_gram18_run0_eq

private def box28249_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram18_run0 0 0 0 10 (-116032742659344) false).map Grid.toRows)
private def box28249_14_gram18_left : Option (Grid 12) := box28249_14_gram18_leftRows.map Grid.ofRows
private theorem box28249_14_gram18_left_eq : splitChild? row28249Orientation.signs box28249_14_gram18_run0 0 0 0 10 (-116032742659344) false = box28249_14_gram18_left := by decide +kernel

private def box28249_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram18_run0 0 0 0 10 (-116032742659344) true).map Grid.toRows)
private def box28249_14_gram18_right : Option (Grid 12) := box28249_14_gram18_rightRows.map Grid.ofRows
private theorem box28249_14_gram18_right_eq : splitChild? row28249Orientation.signs box28249_14_gram18_run0 0 0 0 10 (-116032742659344) true = box28249_14_gram18_right := by decide +kernel

private def box28249_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram18_left.bind (run row28249Orientation.signs 32 0x52b8b29682a352a3a273a3828532852192a032a0a270b950a23081302130a320951050a9b0a895a382a352a380a3a98352732173ba53a382703295a132a0a190a270a9407140a430a230a32075a382a3a983a382703282a032a0a270a32080a3a382703282a182a032a0a370a270a130a320))).map Grid.toRows)
private def box28249_14_gram19_run0 : Option (Grid 12) := box28249_14_gram19_run0Rows.map Grid.ofRows
private theorem box28249_14_gram19_run0_eq : (box28249_14_gram18_left.bind (run row28249Orientation.signs 32 0x52b8b29682a352a3a273a3828532852192a032a0a270b950a23081302130a320951050a9b0a895a382a352a380a3a98352732173ba53a382703295a132a0a190a270a9407140a430a230a32075a382a3a983a382703282a032a0a270a32080a3a382703282a182a032a0a370a270a130a320)) = box28249_14_gram19_run0 := by decide +kernel

private def box28249_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram19_run0.bind (run row28249Orientation.signs 25 0x52b8b29682a352a3a273a3828532852192a032a0a270b950a23081302130a320951050a9b0a895a382a352a380a3a9835273))).map Grid.toRows)
private def box28249_14_gram19_run32 : Option (Grid 12) := box28249_14_gram19_run32Rows.map Grid.ofRows
private theorem box28249_14_gram19_run32_eq : (box28249_14_gram19_run0.bind (run row28249Orientation.signs 25 0x52b8b29682a352a3a273a3828532852192a032a0a270b950a23081302130a320951050a9b0a895a382a352a380a3a9835273)) = box28249_14_gram19_run32 := by decide +kernel

private theorem box28249_14_gram19_run : box28249_14_gram18_left.bind (run row28249Orientation.signs 57 0x52b8b29682a352a3a273a3828532852192a032a0a270b950a23081302130a320951050a9b0a895a382a352a380a3a98352732173ba53a382703295a132a0a190a270a9407140a430a230a32075a382a3a983a382703282a032a0a270a32080a3a382703282a182a032a0a370a270a130a320) = box28249_14_gram19_run32 :=
  run_from_eq row28249Orientation.signs 32 25 0x52b8b29682a352a3a273a3828532852192a032a0a270b950a23081302130a320951050a9b0a895a382a352a380a3a98352732173ba53a382703295a132a0a190a270a9407140a430a230a32075a382a3a983a382703282a032a0a270a32080a3a382703282a182a032a0a370a270a130a320 box28249_14_gram19_run0_eq (box28249_14_gram19_run32_eq)

def box28249_14_gram19 : Tree 12 := .close 57 0x52b8b29682a352a3a273a3828532852192a032a0a270b950a23081302130a320951050a9b0a895a382a352a380a3a98352732173ba53a382703295a132a0a190a270a9407140a430a230a32075a382a3a983a382703282a032a0a270a32080a3a382703282a182a032a0a370a270a130a320
private theorem box28249_14_gram19_checked : box28249_14_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram19_run (by decide +kernel)

private def box28249_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram18_right.bind (run row28249Orientation.signs 32 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5b1a575a382a321737692a3827632813295a187a092a032a0ba90a190a97097407140a2309510b3a8b0a882a380a3a9832173a38250a1974132a0ba90a190a270a9402130a320b0a882a380a3a983a3827132703282a032a0a2702130a32080a3a382703282a182a032a0a2707140a430a1302130a3207032ba8132a0a370a270))).map Grid.toRows)
private def box28249_14_gram20_run0 : Option (Grid 12) := box28249_14_gram20_run0Rows.map Grid.ofRows
private theorem box28249_14_gram20_run0_eq : (box28249_14_gram18_right.bind (run row28249Orientation.signs 32 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5b1a575a382a321737692a3827632813295a187a092a032a0ba90a190a97097407140a2309510b3a8b0a882a380a3a9832173a38250a1974132a0ba90a190a270a9402130a320b0a882a380a3a983a3827132703282a032a0a2702130a32080a3a382703282a182a032a0a2707140a430a1302130a3207032ba8132a0a370a270)) = box28249_14_gram20_run0 := by decide +kernel

private def box28249_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram20_run0.bind (run row28249Orientation.signs 32 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5b1a575a382a321737692a3827632813295a187a092a032a0ba90a190a97097407140a2309510b3a8b0a882a380a3a9832173a38250a1974132a0ba90a190a270))).map Grid.toRows)
private def box28249_14_gram20_run32 : Option (Grid 12) := box28249_14_gram20_run32Rows.map Grid.ofRows
private theorem box28249_14_gram20_run32_eq : (box28249_14_gram20_run0.bind (run row28249Orientation.signs 32 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5b1a575a382a321737692a3827632813295a187a092a032a0ba90a190a97097407140a2309510b3a8b0a882a380a3a9832173a38250a1974132a0ba90a190a270)) = box28249_14_gram20_run32 := by decide +kernel

private def box28249_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram20_run32.bind (run row28249Orientation.signs 10 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5))).map Grid.toRows)
private def box28249_14_gram20_run64 : Option (Grid 12) := box28249_14_gram20_run64Rows.map Grid.ofRows
private theorem box28249_14_gram20_run64_eq : (box28249_14_gram20_run32.bind (run row28249Orientation.signs 10 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5)) = box28249_14_gram20_run64 := by decide +kernel

private theorem box28249_14_gram20_run : box28249_14_gram18_right.bind (run row28249Orientation.signs 74 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5b1a575a382a321737692a3827632813295a187a092a032a0ba90a190a97097407140a2309510b3a8b0a882a380a3a9832173a38250a1974132a0ba90a190a270a9402130a320b0a882a380a3a983a3827132703282a032a0a2702130a32080a3a382703282a182a032a0a2707140a430a1302130a3207032ba8132a0a370a270) = box28249_14_gram20_run64 :=
  run_from_eq row28249Orientation.signs 32 42 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5b1a575a382a321737692a3827632813295a187a092a032a0ba90a190a97097407140a2309510b3a8b0a882a380a3a9832173a38250a1974132a0ba90a190a270a9402130a320b0a882a380a3a983a3827132703282a032a0a2702130a32080a3a382703282a182a032a0a2707140a430a1302130a3207032ba8132a0a370a270 box28249_14_gram20_run0_eq (run_from_eq row28249Orientation.signs 32 10 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5b1a575a382a321737692a3827632813295a187a092a032a0ba90a190a97097407140a2309510b3a8b0a882a380a3a9832173a38250a1974132a0ba90a190a270 box28249_14_gram20_run32_eq (box28249_14_gram20_run64_eq))

def box28249_14_gram20 : Tree 12 := .close 74 0x312032baa2b821b8b2a8b387b796b296b9a5b7a5b1a575a382a321737692a3827632813295a187a092a032a0ba90a190a97097407140a2309510b3a8b0a882a380a3a9832173a38250a1974132a0ba90a190a270a9402130a320b0a882a380a3a983a3827132703282a032a0a2702130a32080a3a382703282a182a032a0a2707140a430a1302130a3207032ba8132a0a370a270
private theorem box28249_14_gram20_checked : box28249_14_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box28249_14_gram20_run (by decide +kernel)

def box28249_14_gram18 : Tree 12 := .split 12 0xa2702130703232a0a270a320703232a0a370a270703232a0 0 10 (-116032742659344) box28249_14_gram19 box28249_14_gram20
private theorem box28249_14_gram18_checked : box28249_14_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box28249_14_gram18_run box28249_14_gram18_left_eq box28249_14_gram18_right_eq box28249_14_gram19_checked box28249_14_gram20_checked

private def box28249_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram17_right.bind (run row28249Orientation.signs 7 0x703232a0a2709740703232a0a370))).map Grid.toRows)
private def box28249_14_gram21_run0 : Option (Grid 12) := box28249_14_gram21_run0Rows.map Grid.ofRows
private theorem box28249_14_gram21_run0_eq : (box28249_14_gram17_right.bind (run row28249Orientation.signs 7 0x703232a0a2709740703232a0a370)) = box28249_14_gram21_run0 := by decide +kernel

private theorem box28249_14_gram21_run : box28249_14_gram17_right.bind (run row28249Orientation.signs 7 0x703232a0a2709740703232a0a370) = box28249_14_gram21_run0 :=
  box28249_14_gram21_run0_eq

private def box28249_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram21_run0 0 0 0 10 (-92313029886050) false).map Grid.toRows)
private def box28249_14_gram21_left : Option (Grid 12) := box28249_14_gram21_leftRows.map Grid.ofRows
private theorem box28249_14_gram21_left_eq : splitChild? row28249Orientation.signs box28249_14_gram21_run0 0 0 0 10 (-92313029886050) false = box28249_14_gram21_left := by decide +kernel

private def box28249_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram21_run0 0 0 0 10 (-92313029886050) true).map Grid.toRows)
private def box28249_14_gram21_right : Option (Grid 12) := box28249_14_gram21_rightRows.map Grid.ofRows
private theorem box28249_14_gram21_right_eq : splitChild? row28249Orientation.signs box28249_14_gram21_run0 0 0 0 10 (-92313029886050) true = box28249_14_gram21_right := by decide +kernel

private def box28249_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram21_left.bind (run row28249Orientation.signs 32 0xb2a3ba83a273a3b2b3a2b382ba32b296b9a5ba32b3a8b296a382b9a195a182a1957192a082a032a0ba90a190a970a2709740a3209510b0a8b1a5703275a150a1ba81974132a0a190a970a370a270a94097407140a430713270322130a32032a0a270a320))).map Grid.toRows)
private def box28249_14_gram22_run0 : Option (Grid 12) := box28249_14_gram22_run0Rows.map Grid.ofRows
private theorem box28249_14_gram22_run0_eq : (box28249_14_gram21_left.bind (run row28249Orientation.signs 32 0xb2a3ba83a273a3b2b3a2b382ba32b296b9a5ba32b3a8b296a382b9a195a182a1957192a082a032a0ba90a190a970a2709740a3209510b0a8b1a5703275a150a1ba81974132a0a190a970a370a270a94097407140a430713270322130a32032a0a270a320)) = box28249_14_gram22_run0 := by decide +kernel

private def box28249_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram22_run0.bind (run row28249Orientation.signs 18 0xb2a3ba83a273a3b2b3a2b382ba32b296b9a5ba32b3a8b296a382b9a195a182a1957192a0))).map Grid.toRows)
private def box28249_14_gram22_run32 : Option (Grid 12) := box28249_14_gram22_run32Rows.map Grid.ofRows
private theorem box28249_14_gram22_run32_eq : (box28249_14_gram22_run0.bind (run row28249Orientation.signs 18 0xb2a3ba83a273a3b2b3a2b382ba32b296b9a5ba32b3a8b296a382b9a195a182a1957192a0)) = box28249_14_gram22_run32 := by decide +kernel

private theorem box28249_14_gram22_run : box28249_14_gram21_left.bind (run row28249Orientation.signs 50 0xb2a3ba83a273a3b2b3a2b382ba32b296b9a5ba32b3a8b296a382b9a195a182a1957192a082a032a0ba90a190a970a2709740a3209510b0a8b1a5703275a150a1ba81974132a0a190a970a370a270a94097407140a430713270322130a32032a0a270a320) = box28249_14_gram22_run32 :=
  run_from_eq row28249Orientation.signs 32 18 0xb2a3ba83a273a3b2b3a2b382ba32b296b9a5ba32b3a8b296a382b9a195a182a1957192a082a032a0ba90a190a970a2709740a3209510b0a8b1a5703275a150a1ba81974132a0a190a970a370a270a94097407140a430713270322130a32032a0a270a320 box28249_14_gram22_run0_eq (box28249_14_gram22_run32_eq)

def box28249_14_gram22 : Tree 12 := .close 50 0xb2a3ba83a273a3b2b3a2b382ba32b296b9a5ba32b3a8b296a382b9a195a182a1957192a082a032a0ba90a190a970a2709740a3209510b0a8b1a5703275a150a1ba81974132a0a190a970a370a270a94097407140a430713270322130a32032a0a270a320
private theorem box28249_14_gram22_checked : box28249_14_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram22_run (by decide +kernel)

private def box28249_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram21_right.bind (run row28249Orientation.signs 32 0xb1a2b18282b182a0a190a970a2709740b296b1a580a3b983b3a29741ba2192a0a1302130a320b296217371327032b9a132a0a190a970a370a270a94097407140a4302130a320b1a57032ba8192a032a0a190a970a370a270a940a430))).map Grid.toRows)
private def box28249_14_gram23_run0 : Option (Grid 12) := box28249_14_gram23_run0Rows.map Grid.ofRows
private theorem box28249_14_gram23_run0_eq : (box28249_14_gram21_right.bind (run row28249Orientation.signs 32 0xb1a2b18282b182a0a190a970a2709740b296b1a580a3b983b3a29741ba2192a0a1302130a320b296217371327032b9a132a0a190a970a370a270a94097407140a4302130a320b1a57032ba8192a032a0a190a970a370a270a940a430)) = box28249_14_gram23_run0 := by decide +kernel

private def box28249_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram23_run0.bind (run row28249Orientation.signs 14 0xb1a2b18282b182a0a190a970a2709740b296b1a580a3b983b3a29741))).map Grid.toRows)
private def box28249_14_gram23_run32 : Option (Grid 12) := box28249_14_gram23_run32Rows.map Grid.ofRows
private theorem box28249_14_gram23_run32_eq : (box28249_14_gram23_run0.bind (run row28249Orientation.signs 14 0xb1a2b18282b182a0a190a970a2709740b296b1a580a3b983b3a29741)) = box28249_14_gram23_run32 := by decide +kernel

private theorem box28249_14_gram23_run : box28249_14_gram21_right.bind (run row28249Orientation.signs 46 0xb1a2b18282b182a0a190a970a2709740b296b1a580a3b983b3a29741ba2192a0a1302130a320b296217371327032b9a132a0a190a970a370a270a94097407140a4302130a320b1a57032ba8192a032a0a190a970a370a270a940a430) = box28249_14_gram23_run32 :=
  run_from_eq row28249Orientation.signs 32 14 0xb1a2b18282b182a0a190a970a2709740b296b1a580a3b983b3a29741ba2192a0a1302130a320b296217371327032b9a132a0a190a970a370a270a94097407140a4302130a320b1a57032ba8192a032a0a190a970a370a270a940a430 box28249_14_gram23_run0_eq (box28249_14_gram23_run32_eq)

def box28249_14_gram23 : Tree 12 := .close 46 0xb1a2b18282b182a0a190a970a2709740b296b1a580a3b983b3a29741ba2192a0a1302130a320b296217371327032b9a132a0a190a970a370a270a94097407140a4302130a320b1a57032ba8192a032a0a190a970a370a270a940a430
private theorem box28249_14_gram23_checked : box28249_14_gram23.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box28249_14_gram23_run (by decide +kernel)

def box28249_14_gram21 : Tree 12 := .split 7 0x703232a0a2709740703232a0a370 0 10 (-92313029886050) box28249_14_gram22 box28249_14_gram23
private theorem box28249_14_gram21_checked : box28249_14_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box28249_14_gram21_run box28249_14_gram21_left_eq box28249_14_gram21_right_eq box28249_14_gram22_checked box28249_14_gram23_checked

def box28249_14_gram17 : Tree 12 := .split 3 0x52a7a2707320 0 10 (-104172886272697) box28249_14_gram18 box28249_14_gram21
private theorem box28249_14_gram17_checked : box28249_14_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box28249_14_gram17_run box28249_14_gram17_left_eq box28249_14_gram17_right_eq box28249_14_gram18_checked box28249_14_gram21_checked

def box28249_14_gram13 : Tree 12 := .split 1 0xa981 0 7 (108146701759614) box28249_14_gram14 box28249_14_gram17
private theorem box28249_14_gram13_checked : box28249_14_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box28249_14_gram13_run box28249_14_gram13_left_eq box28249_14_gram13_right_eq box28249_14_gram14_checked box28249_14_gram17_checked

def box28249_14_gram5 : Tree 12 := .split 1 0x7032 0 10 (-127892599045990) box28249_14_gram6 box28249_14_gram13
private theorem box28249_14_gram5_checked : box28249_14_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_14_gram5_run box28249_14_gram5_left_eq box28249_14_gram5_right_eq box28249_14_gram6_checked box28249_14_gram13_checked

def box28249_14_gram1 : Tree 12 := .split 0 0x0 0 7 (82523017796489) box28249_14_gram2 box28249_14_gram5
theorem box28249_14_gram1_checked : box28249_14_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_14_gram1_run box28249_14_gram1_left_eq box28249_14_gram1_right_eq box28249_14_gram2_checked box28249_14_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
