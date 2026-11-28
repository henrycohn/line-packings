module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram653_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_24_gram683_run0 : Option (Grid 12) := box12112_24_gram683_run0Rows.map Grid.ofRows
private theorem box12112_24_gram683_run0_eq : (box12112_24_gram653_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_24_gram683_run0 := by decide +kernel

private theorem box12112_24_gram683_run : box12112_24_gram653_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_24_gram683_run0 :=
  box12112_24_gram683_run0_eq

private def box12112_24_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram683_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram683_left : Option (Grid 12) := box12112_24_gram683_leftRows.map Grid.ofRows
private theorem box12112_24_gram683_left_eq : splitChild? row12112Orientation.signs box12112_24_gram683_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram683_left := by decide +kernel

private def box12112_24_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram683_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram683_right : Option (Grid 12) := box12112_24_gram683_rightRows.map Grid.ofRows
private theorem box12112_24_gram683_right_eq : splitChild? row12112Orientation.signs box12112_24_gram683_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram683_right := by decide +kernel

private def box12112_24_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram683_left.bind (run row12112Orientation.signs 1 0xb173))).map Grid.toRows)
private def box12112_24_gram684_run0 : Option (Grid 12) := box12112_24_gram684_run0Rows.map Grid.ofRows
private theorem box12112_24_gram684_run0_eq : (box12112_24_gram683_left.bind (run row12112Orientation.signs 1 0xb173)) = box12112_24_gram684_run0 := by decide +kernel

private theorem box12112_24_gram684_run : box12112_24_gram683_left.bind (run row12112Orientation.signs 1 0xb173) = box12112_24_gram684_run0 :=
  box12112_24_gram684_run0_eq

private def box12112_24_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram684_run0 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram684_left : Option (Grid 12) := box12112_24_gram684_leftRows.map Grid.ofRows
private theorem box12112_24_gram684_left_eq : splitChild? row12112Orientation.signs box12112_24_gram684_run0 0 0 2 3 (39387517609917) false = box12112_24_gram684_left := by decide +kernel

private def box12112_24_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram684_run0 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram684_right : Option (Grid 12) := box12112_24_gram684_rightRows.map Grid.ofRows
private theorem box12112_24_gram684_right_eq : splitChild? row12112Orientation.signs box12112_24_gram684_run0 0 0 2 3 (39387517609917) true = box12112_24_gram684_right := by decide +kernel

private def box12112_24_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram684_left.bind (run row12112Orientation.signs 13 0x7285b263b37275327285b263b3727532421072857283b2632130))).map Grid.toRows)
private def box12112_24_gram685_run0 : Option (Grid 12) := box12112_24_gram685_run0Rows.map Grid.ofRows
private theorem box12112_24_gram685_run0_eq : (box12112_24_gram684_left.bind (run row12112Orientation.signs 13 0x7285b263b37275327285b263b3727532421072857283b2632130)) = box12112_24_gram685_run0 := by decide +kernel

private theorem box12112_24_gram685_run : box12112_24_gram684_left.bind (run row12112Orientation.signs 13 0x7285b263b37275327285b263b3727532421072857283b2632130) = box12112_24_gram685_run0 :=
  box12112_24_gram685_run0_eq

private def box12112_24_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram685_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram685_left : Option (Grid 12) := box12112_24_gram685_leftRows.map Grid.ofRows
private theorem box12112_24_gram685_left_eq : splitChild? row12112Orientation.signs box12112_24_gram685_run0 0 0 3 6 (54727129396237) false = box12112_24_gram685_left := by decide +kernel

private def box12112_24_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram685_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram685_right : Option (Grid 12) := box12112_24_gram685_rightRows.map Grid.ofRows
private theorem box12112_24_gram685_right_eq : splitChild? row12112Orientation.signs box12112_24_gram685_run0 0 0 3 6 (54727129396237) true = box12112_24_gram685_right := by decide +kernel

private def box12112_24_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram685_left.bind (run row12112Orientation.signs 12 0xa3b6a6b2b372b263b372b263b372b2635163b37265326132))).map Grid.toRows)
private def box12112_24_gram686_run0 : Option (Grid 12) := box12112_24_gram686_run0Rows.map Grid.ofRows
private theorem box12112_24_gram686_run0_eq : (box12112_24_gram685_left.bind (run row12112Orientation.signs 12 0xa3b6a6b2b372b263b372b263b372b2635163b37265326132)) = box12112_24_gram686_run0 := by decide +kernel

private theorem box12112_24_gram686_run : box12112_24_gram685_left.bind (run row12112Orientation.signs 12 0xa3b6a6b2b372b263b372b263b372b2635163b37265326132) = box12112_24_gram686_run0 :=
  box12112_24_gram686_run0_eq

private def box12112_24_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram686_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram686_left : Option (Grid 12) := box12112_24_gram686_leftRows.map Grid.ofRows
private theorem box12112_24_gram686_left_eq : splitChild? row12112Orientation.signs box12112_24_gram686_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram686_left := by decide +kernel

private def box12112_24_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram686_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram686_right : Option (Grid 12) := box12112_24_gram686_rightRows.map Grid.ofRows
private theorem box12112_24_gram686_right_eq : splitChild? row12112Orientation.signs box12112_24_gram686_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram686_right := by decide +kernel

private def box12112_24_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram686_left.bind (run row12112Orientation.signs 6 0xb263b3727285753272835082))).map Grid.toRows)
private def box12112_24_gram687_run0 : Option (Grid 12) := box12112_24_gram687_run0Rows.map Grid.ofRows
private theorem box12112_24_gram687_run0_eq : (box12112_24_gram686_left.bind (run row12112Orientation.signs 6 0xb263b3727285753272835082)) = box12112_24_gram687_run0 := by decide +kernel

private theorem box12112_24_gram687_run : box12112_24_gram686_left.bind (run row12112Orientation.signs 6 0xb263b3727285753272835082) = box12112_24_gram687_run0 :=
  box12112_24_gram687_run0_eq

private def box12112_24_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram687_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram687_left : Option (Grid 12) := box12112_24_gram687_leftRows.map Grid.ofRows
private theorem box12112_24_gram687_left_eq : splitChild? row12112Orientation.signs box12112_24_gram687_run0 0 0 2 3 (32987839547187) false = box12112_24_gram687_left := by decide +kernel

private def box12112_24_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram687_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram687_right : Option (Grid 12) := box12112_24_gram687_rightRows.map Grid.ofRows
private theorem box12112_24_gram687_right_eq : splitChild? row12112Orientation.signs box12112_24_gram687_run0 0 0 2 3 (32987839547187) true = box12112_24_gram687_right := by decide +kernel

private def box12112_24_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram687_left.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a34142314310a15443b2b3724251405154baa3b5b4324251421054baa3b6b563b26351635063b372b36265326132513260322130))).map Grid.toRows)
private def box12112_24_gram688_run0 : Option (Grid 12) := box12112_24_gram688_run0Rows.map Grid.ofRows
private theorem box12112_24_gram688_run0_eq : (box12112_24_gram687_left.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a34142314310a15443b2b3724251405154baa3b5b4324251421054baa3b6b563b26351635063b372b36265326132513260322130)) = box12112_24_gram688_run0 := by decide +kernel

private theorem box12112_24_gram688_run : box12112_24_gram687_left.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a34142314310a15443b2b3724251405154baa3b5b4324251421054baa3b6b563b26351635063b372b36265326132513260322130) = box12112_24_gram688_run0 :=
  box12112_24_gram688_run0_eq

def box12112_24_gram688 : Tree 12 := .close 30 0xb1a4b432b132a132a34142314310a15443b2b3724251405154baa3b5b4324251421054baa3b6b563b26351635063b372b36265326132513260322130
private theorem box12112_24_gram688_checked : box12112_24_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram687_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram688_run (by decide +kernel)

private def box12112_24_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram687_right.bind (run row12112Orientation.signs 32 0x51bab1a4a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b5b563b263b0635063b8325132b032803260322130))).map Grid.toRows)
private def box12112_24_gram689_run0 : Option (Grid 12) := box12112_24_gram689_run0Rows.map Grid.ofRows
private theorem box12112_24_gram689_run0_eq : (box12112_24_gram687_right.bind (run row12112Orientation.signs 32 0x51bab1a4a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b5b563b263b0635063b8325132b032803260322130)) = box12112_24_gram689_run0 := by decide +kernel

private def box12112_24_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram689_run0.bind (run row12112Orientation.signs 4 0x51bab1a4a152b432))).map Grid.toRows)
private def box12112_24_gram689_run32 : Option (Grid 12) := box12112_24_gram689_run32Rows.map Grid.ofRows
private theorem box12112_24_gram689_run32_eq : (box12112_24_gram689_run0.bind (run row12112Orientation.signs 4 0x51bab1a4a152b432)) = box12112_24_gram689_run32 := by decide +kernel

private theorem box12112_24_gram689_run : box12112_24_gram687_right.bind (run row12112Orientation.signs 36 0x51bab1a4a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b5b563b263b0635063b8325132b032803260322130) = box12112_24_gram689_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a4a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b5b563b263b0635063b8325132b032803260322130 box12112_24_gram689_run0_eq (box12112_24_gram689_run32_eq)

def box12112_24_gram689 : Tree 12 := .close 36 0x51bab1a4a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b5b563b263b0635063b8325132b032803260322130
private theorem box12112_24_gram689_checked : box12112_24_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram687_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram689_run (by decide +kernel)

def box12112_24_gram687 : Tree 12 := .split 6 0xb263b3727285753272835082 2 3 (32987839547187) box12112_24_gram688 box12112_24_gram689
private theorem box12112_24_gram687_checked : box12112_24_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram686_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram687_run box12112_24_gram687_left_eq box12112_24_gram687_right_eq box12112_24_gram688_checked box12112_24_gram689_checked

private def box12112_24_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram686_right.bind (run row12112Orientation.signs 32 0x5431431054ba51bab1a543b2b532b132a1324251403154baa2b8a186a8b5a3b5a365b863b563b263a6b243b2b372b8326532b4325132a2b8429653869286a8b5a285b863b563b2638163b37286326532728353828652))).map Grid.toRows)
private def box12112_24_gram690_run0 : Option (Grid 12) := box12112_24_gram690_run0Rows.map Grid.ofRows
private theorem box12112_24_gram690_run0_eq : (box12112_24_gram686_right.bind (run row12112Orientation.signs 32 0x5431431054ba51bab1a543b2b532b132a1324251403154baa2b8a186a8b5a3b5a365b863b563b263a6b243b2b372b8326532b4325132a2b8429653869286a8b5a285b863b563b2638163b37286326532728353828652)) = box12112_24_gram690_run0 := by decide +kernel

private def box12112_24_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram690_run0.bind (run row12112Orientation.signs 11 0x5431431054ba51bab1a543b2b532b132a13242514031))).map Grid.toRows)
private def box12112_24_gram690_run32 : Option (Grid 12) := box12112_24_gram690_run32Rows.map Grid.ofRows
private theorem box12112_24_gram690_run32_eq : (box12112_24_gram690_run0.bind (run row12112Orientation.signs 11 0x5431431054ba51bab1a543b2b532b132a13242514031)) = box12112_24_gram690_run32 := by decide +kernel

private theorem box12112_24_gram690_run : box12112_24_gram686_right.bind (run row12112Orientation.signs 43 0x5431431054ba51bab1a543b2b532b132a1324251403154baa2b8a186a8b5a3b5a365b863b563b263a6b243b2b372b8326532b4325132a2b8429653869286a8b5a285b863b563b2638163b37286326532728353828652) = box12112_24_gram690_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x5431431054ba51bab1a543b2b532b132a1324251403154baa2b8a186a8b5a3b5a365b863b563b263a6b243b2b372b8326532b4325132a2b8429653869286a8b5a285b863b563b2638163b37286326532728353828652 box12112_24_gram690_run0_eq (box12112_24_gram690_run32_eq)

def box12112_24_gram690 : Tree 12 := .close 43 0x5431431054ba51bab1a543b2b532b132a1324251403154baa2b8a186a8b5a3b5a365b863b563b263a6b243b2b372b8326532b4325132a2b8429653869286a8b5a285b863b563b2638163b37286326532728353828652
private theorem box12112_24_gram690_checked : box12112_24_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram686_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram690_run (by decide +kernel)

def box12112_24_gram686 : Tree 12 := .split 12 0xa3b6a6b2b372b263b372b263b372b2635163b37265326132 2 8 (-151587809946826) box12112_24_gram687 box12112_24_gram690
private theorem box12112_24_gram686_checked : box12112_24_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram685_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram686_run box12112_24_gram686_left_eq box12112_24_gram686_right_eq box12112_24_gram687_checked box12112_24_gram690_checked

private def box12112_24_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram685_right.bind (run row12112Orientation.signs 28 0x728572b37563b26376b3b372a152a2b8a3b6a8b57285b873b5637563b2637263a6b2b372b362728576837563b2635163b372b36265326132))).map Grid.toRows)
private def box12112_24_gram691_run0 : Option (Grid 12) := box12112_24_gram691_run0Rows.map Grid.ofRows
private theorem box12112_24_gram691_run0_eq : (box12112_24_gram685_right.bind (run row12112Orientation.signs 28 0x728572b37563b26376b3b372a152a2b8a3b6a8b57285b873b5637563b2637263a6b2b372b362728576837563b2635163b372b36265326132)) = box12112_24_gram691_run0 := by decide +kernel

private theorem box12112_24_gram691_run : box12112_24_gram685_right.bind (run row12112Orientation.signs 28 0x728572b37563b26376b3b372a152a2b8a3b6a8b57285b873b5637563b2637263a6b2b372b362728576837563b2635163b372b36265326132) = box12112_24_gram691_run0 :=
  box12112_24_gram691_run0_eq

private def box12112_24_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram691_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram691_left : Option (Grid 12) := box12112_24_gram691_leftRows.map Grid.ofRows
private theorem box12112_24_gram691_left_eq : splitChild? row12112Orientation.signs box12112_24_gram691_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram691_left := by decide +kernel

private def box12112_24_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram691_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram691_right : Option (Grid 12) := box12112_24_gram691_rightRows.map Grid.ofRows
private theorem box12112_24_gram691_right_eq : splitChild? row12112Orientation.signs box12112_24_gram691_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram691_right := by decide +kernel

private def box12112_24_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram691_left.bind (run row12112Orientation.signs 32 0xb372a1327132a3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b532a3b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a285728572b37563b26376b2b372b362))).map Grid.toRows)
private def box12112_24_gram692_run0 : Option (Grid 12) := box12112_24_gram692_run0Rows.map Grid.ofRows
private theorem box12112_24_gram692_run0_eq : (box12112_24_gram691_left.bind (run row12112Orientation.signs 32 0xb372a1327132a3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b532a3b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a285728572b37563b26376b2b372b362)) = box12112_24_gram692_run0 := by decide +kernel

private def box12112_24_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram692_run0.bind (run row12112Orientation.signs 16 0xb372a1327132a3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b532a3b8))).map Grid.toRows)
private def box12112_24_gram692_run32 : Option (Grid 12) := box12112_24_gram692_run32Rows.map Grid.ofRows
private theorem box12112_24_gram692_run32_eq : (box12112_24_gram692_run0.bind (run row12112Orientation.signs 16 0xb372a1327132a3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b532a3b8)) = box12112_24_gram692_run32 := by decide +kernel

private theorem box12112_24_gram692_run : box12112_24_gram691_left.bind (run row12112Orientation.signs 48 0xb372a1327132a3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b532a3b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a285728572b37563b26376b2b372b362) = box12112_24_gram692_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb372a1327132a3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b532a3b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a285728572b37563b26376b2b372b362 box12112_24_gram692_run0_eq (box12112_24_gram692_run32_eq)

private def box12112_24_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram692_run32 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram692_left : Option (Grid 12) := box12112_24_gram692_leftRows.map Grid.ofRows
private theorem box12112_24_gram692_left_eq : splitChild? row12112Orientation.signs box12112_24_gram692_run32 0 0 2 3 (32987839547187) false = box12112_24_gram692_left := by decide +kernel

private def box12112_24_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram692_run32 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram692_right : Option (Grid 12) := box12112_24_gram692_rightRows.map Grid.ofRows
private theorem box12112_24_gram692_right_eq : splitChild? row12112Orientation.signs box12112_24_gram692_run32 0 0 2 3 (32987839547187) true = box12112_24_gram692_right := by decide +kernel

private def box12112_24_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram692_left.bind (run row12112Orientation.signs 5 0x51bab132a13251322130))).map Grid.toRows)
private def box12112_24_gram693_run0 : Option (Grid 12) := box12112_24_gram693_run0Rows.map Grid.ofRows
private theorem box12112_24_gram693_run0_eq : (box12112_24_gram692_left.bind (run row12112Orientation.signs 5 0x51bab132a13251322130)) = box12112_24_gram693_run0 := by decide +kernel

private theorem box12112_24_gram693_run : box12112_24_gram692_left.bind (run row12112Orientation.signs 5 0x51bab132a13251322130) = box12112_24_gram693_run0 :=
  box12112_24_gram693_run0_eq

def box12112_24_gram693 : Tree 12 := .close 5 0x51bab132a13251322130
private theorem box12112_24_gram693_checked : box12112_24_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram692_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram693_run (by decide +kernel)

private def box12112_24_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram692_right.bind (run row12112Orientation.signs 11 0x21a5a194a2b3b263b3629162613251329271a3212130))).map Grid.toRows)
private def box12112_24_gram694_run0 : Option (Grid 12) := box12112_24_gram694_run0Rows.map Grid.ofRows
private theorem box12112_24_gram694_run0_eq : (box12112_24_gram692_right.bind (run row12112Orientation.signs 11 0x21a5a194a2b3b263b3629162613251329271a3212130)) = box12112_24_gram694_run0 := by decide +kernel

private theorem box12112_24_gram694_run : box12112_24_gram692_right.bind (run row12112Orientation.signs 11 0x21a5a194a2b3b263b3629162613251329271a3212130) = box12112_24_gram694_run0 :=
  box12112_24_gram694_run0_eq

def box12112_24_gram694 : Tree 12 := .close 11 0x21a5a194a2b3b263b3629162613251329271a3212130
private theorem box12112_24_gram694_checked : box12112_24_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram692_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram694_run (by decide +kernel)

def box12112_24_gram692 : Tree 12 := .split 48 0xb372a1327132a3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b532a3b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a285728572b37563b26376b2b372b362 2 3 (32987839547187) box12112_24_gram693 box12112_24_gram694
private theorem box12112_24_gram692_checked : box12112_24_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram691_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram692_run box12112_24_gram692_left_eq box12112_24_gram692_right_eq box12112_24_gram693_checked box12112_24_gram694_checked

private def box12112_24_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram691_right.bind (run row12112Orientation.signs 11 0x32b6b283b873b372b362b83272b37283b263b372b362))).map Grid.toRows)
private def box12112_24_gram695_run0 : Option (Grid 12) := box12112_24_gram695_run0Rows.map Grid.ofRows
private theorem box12112_24_gram695_run0_eq : (box12112_24_gram691_right.bind (run row12112Orientation.signs 11 0x32b6b283b873b372b362b83272b37283b263b372b362)) = box12112_24_gram695_run0 := by decide +kernel

private theorem box12112_24_gram695_run : box12112_24_gram691_right.bind (run row12112Orientation.signs 11 0x32b6b283b873b372b362b83272b37283b263b372b362) = box12112_24_gram695_run0 :=
  box12112_24_gram695_run0_eq

def box12112_24_gram695 : Tree 12 := .close 11 0x32b6b283b873b372b362b83272b37283b263b372b362
private theorem box12112_24_gram695_checked : box12112_24_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram691_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram695_run (by decide +kernel)

def box12112_24_gram691 : Tree 12 := .split 28 0x728572b37563b26376b3b372a152a2b8a3b6a8b57285b873b5637563b2637263a6b2b372b362728576837563b2635163b372b36265326132 2 8 (-151587809946826) box12112_24_gram692 box12112_24_gram695
private theorem box12112_24_gram691_checked : box12112_24_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram685_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram691_run box12112_24_gram691_left_eq box12112_24_gram691_right_eq box12112_24_gram692_checked box12112_24_gram695_checked

def box12112_24_gram685 : Tree 12 := .split 13 0x7285b263b37275327285b263b3727532421072857283b2632130 3 6 (54727129396237) box12112_24_gram686 box12112_24_gram691
private theorem box12112_24_gram685_checked : box12112_24_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram684_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram685_run box12112_24_gram685_left_eq box12112_24_gram685_right_eq box12112_24_gram686_checked box12112_24_gram691_checked

private def box12112_24_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram684_right.bind (run row12112Orientation.signs 11 0xb263b372917275327285753272857283b26351322130))).map Grid.toRows)
private def box12112_24_gram696_run0 : Option (Grid 12) := box12112_24_gram696_run0Rows.map Grid.ofRows
private theorem box12112_24_gram696_run0_eq : (box12112_24_gram684_right.bind (run row12112Orientation.signs 11 0xb263b372917275327285753272857283b26351322130)) = box12112_24_gram696_run0 := by decide +kernel

private theorem box12112_24_gram696_run : box12112_24_gram684_right.bind (run row12112Orientation.signs 11 0xb263b372917275327285753272857283b26351322130) = box12112_24_gram696_run0 :=
  box12112_24_gram696_run0_eq

private def box12112_24_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram696_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram696_left : Option (Grid 12) := box12112_24_gram696_leftRows.map Grid.ofRows
private theorem box12112_24_gram696_left_eq : splitChild? row12112Orientation.signs box12112_24_gram696_run0 0 0 3 6 (54727129396237) false = box12112_24_gram696_left := by decide +kernel

private def box12112_24_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram696_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram696_right : Option (Grid 12) := box12112_24_gram696_rightRows.map Grid.ofRows
private theorem box12112_24_gram696_right_eq : splitChild? row12112Orientation.signs box12112_24_gram696_run0 0 0 3 6 (54727129396237) true = box12112_24_gram696_right := by decide +kernel

private def box12112_24_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram696_left.bind (run row12112Orientation.signs 22 0xb132b032b263b372b263b372b263b372b263b372b263b372a05250328673b263b0635063b372763261326032))).map Grid.toRows)
private def box12112_24_gram697_run0 : Option (Grid 12) := box12112_24_gram697_run0Rows.map Grid.ofRows
private theorem box12112_24_gram697_run0_eq : (box12112_24_gram696_left.bind (run row12112Orientation.signs 22 0xb132b032b263b372b263b372b263b372b263b372b263b372a05250328673b263b0635063b372763261326032)) = box12112_24_gram697_run0 := by decide +kernel

private theorem box12112_24_gram697_run : box12112_24_gram696_left.bind (run row12112Orientation.signs 22 0xb132b032b263b372b263b372b263b372b263b372b263b372a05250328673b263b0635063b372763261326032) = box12112_24_gram697_run0 :=
  box12112_24_gram697_run0_eq

private def box12112_24_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram697_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram697_left : Option (Grid 12) := box12112_24_gram697_leftRows.map Grid.ofRows
private theorem box12112_24_gram697_left_eq : splitChild? row12112Orientation.signs box12112_24_gram697_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram697_left := by decide +kernel

private def box12112_24_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram697_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram697_right : Option (Grid 12) := box12112_24_gram697_rightRows.map Grid.ofRows
private theorem box12112_24_gram697_right_eq : splitChild? row12112Orientation.signs box12112_24_gram697_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram697_right := by decide +kernel

private def box12112_24_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram697_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382b082508280628152b8328132))).map Grid.toRows)
private def box12112_24_gram698_run0 : Option (Grid 12) := box12112_24_gram698_run0Rows.map Grid.ofRows
private theorem box12112_24_gram698_run0_eq : (box12112_24_gram697_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382b082508280628152b8328132)) = box12112_24_gram698_run0 := by decide +kernel

private def box12112_24_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram698_run0.bind (run row12112Orientation.signs 15 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132))).map Grid.toRows)
private def box12112_24_gram698_run32 : Option (Grid 12) := box12112_24_gram698_run32Rows.map Grid.ofRows
private theorem box12112_24_gram698_run32_eq : (box12112_24_gram698_run0.bind (run row12112Orientation.signs 15 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132)) = box12112_24_gram698_run32 := by decide +kernel

private theorem box12112_24_gram698_run : box12112_24_gram697_left.bind (run row12112Orientation.signs 47 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382b082508280628152b8328132) = box12112_24_gram698_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382b082508280628152b8328132 box12112_24_gram698_run0_eq (box12112_24_gram698_run32_eq)

def box12112_24_gram698 : Tree 12 := .close 47 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382b082508280628152b8328132
private theorem box12112_24_gram698_checked : box12112_24_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram697_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram698_run (by decide +kernel)

private def box12112_24_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram697_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285))).map Grid.toRows)
private def box12112_24_gram699_run0 : Option (Grid 12) := box12112_24_gram699_run0Rows.map Grid.ofRows
private theorem box12112_24_gram699_run0_eq : (box12112_24_gram697_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285)) = box12112_24_gram699_run0 := by decide +kernel

private theorem box12112_24_gram699_run : box12112_24_gram697_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285) = box12112_24_gram699_run0 :=
  box12112_24_gram699_run0_eq

private def box12112_24_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram699_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram699_left : Option (Grid 12) := box12112_24_gram699_leftRows.map Grid.ofRows
private theorem box12112_24_gram699_left_eq : splitChild? row12112Orientation.signs box12112_24_gram699_run0 0 0 2 3 (45787195672647) false = box12112_24_gram699_left := by decide +kernel

private def box12112_24_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram699_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram699_right : Option (Grid 12) := box12112_24_gram699_rightRows.map Grid.ofRows
private theorem box12112_24_gram699_right_eq : splitChild? row12112Orientation.signs box12112_24_gram699_run0 0 0 2 3 (45787195672647) true = box12112_24_gram699_right := by decide +kernel

private def box12112_24_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram699_left.bind (run row12112Orientation.signs 19 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b263b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_24_gram700_run0 : Option (Grid 12) := box12112_24_gram700_run0Rows.map Grid.ofRows
private theorem box12112_24_gram700_run0_eq : (box12112_24_gram699_left.bind (run row12112Orientation.signs 19 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b263b37291626532b1326132513292712130)) = box12112_24_gram700_run0 := by decide +kernel

private theorem box12112_24_gram700_run : box12112_24_gram699_left.bind (run row12112Orientation.signs 19 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b263b37291626532b1326132513292712130) = box12112_24_gram700_run0 :=
  box12112_24_gram700_run0_eq

def box12112_24_gram700 : Tree 12 := .close 19 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b263b37291626532b1326132513292712130
private theorem box12112_24_gram700_checked : box12112_24_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram699_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram700_run (by decide +kernel)

private def box12112_24_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram699_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram701_run0 : Option (Grid 12) := box12112_24_gram701_run0Rows.map Grid.ofRows
private theorem box12112_24_gram701_run0_eq : (box12112_24_gram699_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_24_gram701_run0 := by decide +kernel

private theorem box12112_24_gram701_run : box12112_24_gram699_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_24_gram701_run0 :=
  box12112_24_gram701_run0_eq

def box12112_24_gram701 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_24_gram701_checked : box12112_24_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram699_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram701_run (by decide +kernel)

def box12112_24_gram699 : Tree 12 := .split 4 0xb372b263b3727285 2 3 (45787195672647) box12112_24_gram700 box12112_24_gram701
private theorem box12112_24_gram699_checked : box12112_24_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram697_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram699_run box12112_24_gram699_left_eq box12112_24_gram699_right_eq box12112_24_gram700_checked box12112_24_gram701_checked

def box12112_24_gram697 : Tree 12 := .split 22 0xb132b032b263b372b263b372b263b372b263b372b263b372a05250328673b263b0635063b372763261326032 2 8 (-151587809946826) box12112_24_gram698 box12112_24_gram699
private theorem box12112_24_gram697_checked : box12112_24_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram696_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram697_run box12112_24_gram697_left_eq box12112_24_gram697_right_eq box12112_24_gram698_checked box12112_24_gram699_checked

private def box12112_24_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram696_right.bind (run row12112Orientation.signs 2 0x50636032))).map Grid.toRows)
private def box12112_24_gram702_run0 : Option (Grid 12) := box12112_24_gram702_run0Rows.map Grid.ofRows
private theorem box12112_24_gram702_run0_eq : (box12112_24_gram696_right.bind (run row12112Orientation.signs 2 0x50636032)) = box12112_24_gram702_run0 := by decide +kernel

private theorem box12112_24_gram702_run : box12112_24_gram696_right.bind (run row12112Orientation.signs 2 0x50636032) = box12112_24_gram702_run0 :=
  box12112_24_gram702_run0_eq

private def box12112_24_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram702_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram702_left : Option (Grid 12) := box12112_24_gram702_leftRows.map Grid.ofRows
private theorem box12112_24_gram702_left_eq : splitChild? row12112Orientation.signs box12112_24_gram702_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram702_left := by decide +kernel

private def box12112_24_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram702_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram702_right : Option (Grid 12) := box12112_24_gram702_rightRows.map Grid.ofRows
private theorem box12112_24_gram702_right_eq : splitChild? row12112Orientation.signs box12112_24_gram702_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram702_right := by decide +kernel

private def box12112_24_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram702_left.bind (run row12112Orientation.signs 27 0xb1a5a194b563b263b3729172b132713272857563b26376b2b37272857563b26376b2b372b263b37265325120a2857285728353825082))).map Grid.toRows)
private def box12112_24_gram703_run0 : Option (Grid 12) := box12112_24_gram703_run0Rows.map Grid.ofRows
private theorem box12112_24_gram703_run0_eq : (box12112_24_gram702_left.bind (run row12112Orientation.signs 27 0xb1a5a194b563b263b3729172b132713272857563b26376b2b37272857563b26376b2b372b263b37265325120a2857285728353825082)) = box12112_24_gram703_run0 := by decide +kernel

private theorem box12112_24_gram703_run : box12112_24_gram702_left.bind (run row12112Orientation.signs 27 0xb1a5a194b563b263b3729172b132713272857563b26376b2b37272857563b26376b2b372b263b37265325120a2857285728353825082) = box12112_24_gram703_run0 :=
  box12112_24_gram703_run0_eq

private def box12112_24_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram703_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram703_left : Option (Grid 12) := box12112_24_gram703_leftRows.map Grid.ofRows
private theorem box12112_24_gram703_left_eq : splitChild? row12112Orientation.signs box12112_24_gram703_run0 0 0 2 3 (45787195672647) false = box12112_24_gram703_left := by decide +kernel

private def box12112_24_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram703_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram703_right : Option (Grid 12) := box12112_24_gram703_rightRows.map Grid.ofRows
private theorem box12112_24_gram703_right_eq : splitChild? row12112Orientation.signs box12112_24_gram703_run0 0 0 2 3 (45787195672647) true = box12112_24_gram703_right := by decide +kernel

private def box12112_24_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram703_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b5635382b3729162a1526532b13261325132a2b192712130))).map Grid.toRows)
private def box12112_24_gram704_run0 : Option (Grid 12) := box12112_24_gram704_run0Rows.map Grid.ofRows
private theorem box12112_24_gram704_run0_eq : (box12112_24_gram703_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b5635382b3729162a1526532b13261325132a2b192712130)) = box12112_24_gram704_run0 := by decide +kernel

private theorem box12112_24_gram704_run : box12112_24_gram703_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b5635382b3729162a1526532b13261325132a2b192712130) = box12112_24_gram704_run0 :=
  box12112_24_gram704_run0_eq

def box12112_24_gram704 : Tree 12 := .close 15 0x51bab1a5a194b5635382b3729162a1526532b13261325132a2b192712130
private theorem box12112_24_gram704_checked : box12112_24_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram703_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram704_run (by decide +kernel)

private def box12112_24_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram703_right.bind (run row12112Orientation.signs 10 0xb1a5a1949162a152b13261325132a2b192712130))).map Grid.toRows)
private def box12112_24_gram705_run0 : Option (Grid 12) := box12112_24_gram705_run0Rows.map Grid.ofRows
private theorem box12112_24_gram705_run0_eq : (box12112_24_gram703_right.bind (run row12112Orientation.signs 10 0xb1a5a1949162a152b13261325132a2b192712130)) = box12112_24_gram705_run0 := by decide +kernel

private theorem box12112_24_gram705_run : box12112_24_gram703_right.bind (run row12112Orientation.signs 10 0xb1a5a1949162a152b13261325132a2b192712130) = box12112_24_gram705_run0 :=
  box12112_24_gram705_run0_eq

def box12112_24_gram705 : Tree 12 := .close 10 0xb1a5a1949162a152b13261325132a2b192712130
private theorem box12112_24_gram705_checked : box12112_24_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram703_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram705_run (by decide +kernel)

def box12112_24_gram703 : Tree 12 := .split 27 0xb1a5a194b563b263b3729172b132713272857563b26376b2b37272857563b26376b2b372b263b37265325120a2857285728353825082 2 3 (45787195672647) box12112_24_gram704 box12112_24_gram705
private theorem box12112_24_gram703_checked : box12112_24_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram702_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram703_run box12112_24_gram703_left_eq box12112_24_gram703_right_eq box12112_24_gram704_checked box12112_24_gram705_checked

private def box12112_24_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram702_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b063b3727285))).map Grid.toRows)
private def box12112_24_gram706_run0 : Option (Grid 12) := box12112_24_gram706_run0Rows.map Grid.ofRows
private theorem box12112_24_gram706_run0_eq : (box12112_24_gram702_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b063b3727285)) = box12112_24_gram706_run0 := by decide +kernel

private theorem box12112_24_gram706_run : box12112_24_gram702_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b063b3727285) = box12112_24_gram706_run0 :=
  box12112_24_gram706_run0_eq

private def box12112_24_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram706_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram706_left : Option (Grid 12) := box12112_24_gram706_leftRows.map Grid.ofRows
private theorem box12112_24_gram706_left_eq : splitChild? row12112Orientation.signs box12112_24_gram706_run0 0 0 2 3 (45787195672647) false = box12112_24_gram706_left := by decide +kernel

private def box12112_24_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram706_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram706_right : Option (Grid 12) := box12112_24_gram706_rightRows.map Grid.ofRows
private theorem box12112_24_gram706_right_eq : splitChild? row12112Orientation.signs box12112_24_gram706_run0 0 0 2 3 (45787195672647) true = box12112_24_gram706_right := by decide +kernel

private def box12112_24_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram706_left.bind (run row12112Orientation.signs 27 0xb2a1a251a15051baa2b8a0b8a8b5b1a5a194b873b563b263b372b3629162b062a05280526532b13261325132b0326032503292712130))).map Grid.toRows)
private def box12112_24_gram707_run0 : Option (Grid 12) := box12112_24_gram707_run0Rows.map Grid.ofRows
private theorem box12112_24_gram707_run0_eq : (box12112_24_gram706_left.bind (run row12112Orientation.signs 27 0xb2a1a251a15051baa2b8a0b8a8b5b1a5a194b873b563b263b372b3629162b062a05280526532b13261325132b0326032503292712130)) = box12112_24_gram707_run0 := by decide +kernel

private theorem box12112_24_gram707_run : box12112_24_gram706_left.bind (run row12112Orientation.signs 27 0xb2a1a251a15051baa2b8a0b8a8b5b1a5a194b873b563b263b372b3629162b062a05280526532b13261325132b0326032503292712130) = box12112_24_gram707_run0 :=
  box12112_24_gram707_run0_eq

def box12112_24_gram707 : Tree 12 := .close 27 0xb2a1a251a15051baa2b8a0b8a8b5b1a5a194b873b563b263b372b3629162b062a05280526532b13261325132b0326032503292712130
private theorem box12112_24_gram707_checked : box12112_24_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram706_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram707_run (by decide +kernel)

private def box12112_24_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram706_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5639162b1326132513292712130))).map Grid.toRows)
private def box12112_24_gram708_run0 : Option (Grid 12) := box12112_24_gram708_run0Rows.map Grid.ofRows
private theorem box12112_24_gram708_run0_eq : (box12112_24_gram706_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5639162b1326132513292712130)) = box12112_24_gram708_run0 := by decide +kernel

private theorem box12112_24_gram708_run : box12112_24_gram706_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5639162b1326132513292712130) = box12112_24_gram708_run0 :=
  box12112_24_gram708_run0_eq

def box12112_24_gram708 : Tree 12 := .close 9 0xb1a5a194b5639162b1326132513292712130
private theorem box12112_24_gram708_checked : box12112_24_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram706_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram708_run (by decide +kernel)

def box12112_24_gram706 : Tree 12 := .split 8 0xb263b372b263b372b263b063b3727285 2 3 (45787195672647) box12112_24_gram707 box12112_24_gram708
private theorem box12112_24_gram706_checked : box12112_24_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram702_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram706_run box12112_24_gram706_left_eq box12112_24_gram706_right_eq box12112_24_gram707_checked box12112_24_gram708_checked

def box12112_24_gram702 : Tree 12 := .split 2 0x50636032 2 8 (-151587809946826) box12112_24_gram703 box12112_24_gram706
private theorem box12112_24_gram702_checked : box12112_24_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram696_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram702_run box12112_24_gram702_left_eq box12112_24_gram702_right_eq box12112_24_gram703_checked box12112_24_gram706_checked

def box12112_24_gram696 : Tree 12 := .split 11 0xb263b372917275327285753272857283b26351322130 3 6 (54727129396237) box12112_24_gram697 box12112_24_gram702
private theorem box12112_24_gram696_checked : box12112_24_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram684_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram696_run box12112_24_gram696_left_eq box12112_24_gram696_right_eq box12112_24_gram697_checked box12112_24_gram702_checked

def box12112_24_gram684 : Tree 12 := .split 1 0xb173 2 3 (39387517609917) box12112_24_gram685 box12112_24_gram696
private theorem box12112_24_gram684_checked : box12112_24_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram683_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram684_run box12112_24_gram684_left_eq box12112_24_gram684_right_eq box12112_24_gram685_checked box12112_24_gram696_checked

private def box12112_24_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram683_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b173b2637285))).map Grid.toRows)
private def box12112_24_gram709_run0 : Option (Grid 12) := box12112_24_gram709_run0Rows.map Grid.ofRows
private theorem box12112_24_gram709_run0_eq : (box12112_24_gram683_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b173b2637285)) = box12112_24_gram709_run0 := by decide +kernel

private theorem box12112_24_gram709_run : box12112_24_gram683_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b173b2637285) = box12112_24_gram709_run0 :=
  box12112_24_gram709_run0_eq

private def box12112_24_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram709_run0 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram709_left : Option (Grid 12) := box12112_24_gram709_leftRows.map Grid.ofRows
private theorem box12112_24_gram709_left_eq : splitChild? row12112Orientation.signs box12112_24_gram709_run0 0 0 2 3 (39387517609917) false = box12112_24_gram709_left := by decide +kernel

private def box12112_24_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram709_run0 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram709_right : Option (Grid 12) := box12112_24_gram709_rightRows.map Grid.ofRows
private theorem box12112_24_gram709_right_eq : splitChild? row12112Orientation.signs box12112_24_gram709_run0 0 0 2 3 (39387517609917) true = box12112_24_gram709_right := by decide +kernel

private def box12112_24_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram709_left.bind (run row12112Orientation.signs 31 0xb1a5a165b5635163a1526532b13261325132a6b8a2b85386a8b5b863b563b263a6b26382b372b83286326532a26586b37283b26372635382b372b8322130))).map Grid.toRows)
private def box12112_24_gram710_run0 : Option (Grid 12) := box12112_24_gram710_run0Rows.map Grid.ofRows
private theorem box12112_24_gram710_run0_eq : (box12112_24_gram709_left.bind (run row12112Orientation.signs 31 0xb1a5a165b5635163a1526532b13261325132a6b8a2b85386a8b5b863b563b263a6b26382b372b83286326532a26586b37283b26372635382b372b8322130)) = box12112_24_gram710_run0 := by decide +kernel

private theorem box12112_24_gram710_run : box12112_24_gram709_left.bind (run row12112Orientation.signs 31 0xb1a5a165b5635163a1526532b13261325132a6b8a2b85386a8b5b863b563b263a6b26382b372b83286326532a26586b37283b26372635382b372b8322130) = box12112_24_gram710_run0 :=
  box12112_24_gram710_run0_eq

def box12112_24_gram710 : Tree 12 := .close 31 0xb1a5a165b5635163a1526532b13261325132a6b8a2b85386a8b5b863b563b263a6b26382b372b83286326532a26586b37283b26372635382b372b8322130
private theorem box12112_24_gram710_checked : box12112_24_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram709_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram710_run (by decide +kernel)

private def box12112_24_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram709_right.bind (run row12112Orientation.signs 10 0xb372b832b263b3728673b263b372763272832130))).map Grid.toRows)
private def box12112_24_gram711_run0 : Option (Grid 12) := box12112_24_gram711_run0Rows.map Grid.ofRows
private theorem box12112_24_gram711_run0_eq : (box12112_24_gram709_right.bind (run row12112Orientation.signs 10 0xb372b832b263b3728673b263b372763272832130)) = box12112_24_gram711_run0 := by decide +kernel

private theorem box12112_24_gram711_run : box12112_24_gram709_right.bind (run row12112Orientation.signs 10 0xb372b832b263b3728673b263b372763272832130) = box12112_24_gram711_run0 :=
  box12112_24_gram711_run0_eq

private def box12112_24_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram711_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram711_left : Option (Grid 12) := box12112_24_gram711_leftRows.map Grid.ofRows
private theorem box12112_24_gram711_left_eq : splitChild? row12112Orientation.signs box12112_24_gram711_run0 0 0 3 6 (54727129396237) false = box12112_24_gram711_left := by decide +kernel

private def box12112_24_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram711_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram711_right : Option (Grid 12) := box12112_24_gram711_rightRows.map Grid.ofRows
private theorem box12112_24_gram711_right_eq : splitChild? row12112Orientation.signs box12112_24_gram711_run0 0 0 3 6 (54727129396237) true = box12112_24_gram711_right := by decide +kernel

private def box12112_24_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram711_left.bind (run row12112Orientation.signs 27 0xb1a4a154b4a2a152a2b142b15461425151ba54969586b1a5b563a1526532b1325132a2b85386a8b5a265b863b563b263863265326132))).map Grid.toRows)
private def box12112_24_gram712_run0 : Option (Grid 12) := box12112_24_gram712_run0Rows.map Grid.ofRows
private theorem box12112_24_gram712_run0_eq : (box12112_24_gram711_left.bind (run row12112Orientation.signs 27 0xb1a4a154b4a2a152a2b142b15461425151ba54969586b1a5b563a1526532b1325132a2b85386a8b5a265b863b563b263863265326132)) = box12112_24_gram712_run0 := by decide +kernel

private theorem box12112_24_gram712_run : box12112_24_gram711_left.bind (run row12112Orientation.signs 27 0xb1a4a154b4a2a152a2b142b15461425151ba54969586b1a5b563a1526532b1325132a2b85386a8b5a265b863b563b263863265326132) = box12112_24_gram712_run0 :=
  box12112_24_gram712_run0_eq

def box12112_24_gram712 : Tree 12 := .close 27 0xb1a4a154b4a2a152a2b142b15461425151ba54969586b1a5b563a1526532b1325132a2b85386a8b5a265b863b563b263863265326132
private theorem box12112_24_gram712_checked : box12112_24_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram711_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram712_run (by decide +kernel)

private def box12112_24_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram711_right.bind (run row12112Orientation.signs 22 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b863b563b2637263b37286327683867372636532))).map Grid.toRows)
private def box12112_24_gram713_run0 : Option (Grid 12) := box12112_24_gram713_run0Rows.map Grid.ofRows
private theorem box12112_24_gram713_run0_eq : (box12112_24_gram711_right.bind (run row12112Orientation.signs 22 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b863b563b2637263b37286327683867372636532)) = box12112_24_gram713_run0 := by decide +kernel

private theorem box12112_24_gram713_run : box12112_24_gram711_right.bind (run row12112Orientation.signs 22 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b863b563b2637263b37286327683867372636532) = box12112_24_gram713_run0 :=
  box12112_24_gram713_run0_eq

def box12112_24_gram713 : Tree 12 := .close 22 0x51baa1b5b1a5b563b372a1526532b1325132a2b85386a8b5b863b563b2637263b37286327683867372636532
private theorem box12112_24_gram713_checked : box12112_24_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram711_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram713_run (by decide +kernel)

def box12112_24_gram711 : Tree 12 := .split 10 0xb372b832b263b3728673b263b372763272832130 3 6 (54727129396237) box12112_24_gram712 box12112_24_gram713
private theorem box12112_24_gram711_checked : box12112_24_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram709_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram711_run box12112_24_gram711_left_eq box12112_24_gram711_right_eq box12112_24_gram712_checked box12112_24_gram713_checked

def box12112_24_gram709 : Tree 12 := .split 8 0xb263b372b263b3727283b173b2637285 2 3 (39387517609917) box12112_24_gram710 box12112_24_gram711
private theorem box12112_24_gram709_checked : box12112_24_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram683_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram709_run box12112_24_gram709_left_eq box12112_24_gram709_right_eq box12112_24_gram710_checked box12112_24_gram711_checked

def box12112_24_gram683 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-140224205541156) box12112_24_gram684 box12112_24_gram709
theorem box12112_24_gram683_checked : box12112_24_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram653_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram683_run box12112_24_gram683_left_eq box12112_24_gram683_right_eq box12112_24_gram684_checked box12112_24_gram709_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
