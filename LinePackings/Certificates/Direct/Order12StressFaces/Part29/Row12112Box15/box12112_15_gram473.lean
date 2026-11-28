module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_15_gram473_run : box12112_15_gram472_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram472_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram472_left

private def box12112_15_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram472_left 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram473_left : Option (Grid 12) := box12112_15_gram473_leftRows.map Grid.ofRows
private theorem box12112_15_gram473_left_eq : splitChild? row12112Orientation.signs box12112_15_gram472_left 0 0 2 8 (-137347822306155) false = box12112_15_gram473_left := by decide +kernel

private def box12112_15_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram472_left 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram473_right : Option (Grid 12) := box12112_15_gram473_rightRows.map Grid.ofRows
private theorem box12112_15_gram473_right_eq : splitChild? row12112Orientation.signs box12112_15_gram472_left 0 0 2 8 (-137347822306155) true = box12112_15_gram473_right := by decide +kernel

private def box12112_15_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram473_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_15_gram474_run0 : Option (Grid 12) := box12112_15_gram474_run0Rows.map Grid.ofRows
private theorem box12112_15_gram474_run0_eq : (box12112_15_gram473_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_15_gram474_run0 := by decide +kernel

private theorem box12112_15_gram474_run : box12112_15_gram473_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_15_gram474_run0 :=
  box12112_15_gram474_run0_eq

private def box12112_15_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram474_run0 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram474_left : Option (Grid 12) := box12112_15_gram474_leftRows.map Grid.ofRows
private theorem box12112_15_gram474_left_eq : splitChild? row12112Orientation.signs box12112_15_gram474_run0 0 0 2 3 (63717362443012) false = box12112_15_gram474_left := by decide +kernel

private def box12112_15_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram474_run0 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram474_right : Option (Grid 12) := box12112_15_gram474_rightRows.map Grid.ofRows
private theorem box12112_15_gram474_right_eq : splitChild? row12112Orientation.signs box12112_15_gram474_run0 0 0 2 3 (63717362443012) true = box12112_15_gram474_right := by decide +kernel

private def box12112_15_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram474_left.bind (run row12112Orientation.signs 32 0xb196b1a591a4b983b583b873b563b3729362a152a2b19271b321b1a57285b563b263b372b1727132b32175bab1a57285b563b263b372b263b372a72175217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130))).map Grid.toRows)
private def box12112_15_gram475_run0 : Option (Grid 12) := box12112_15_gram475_run0Rows.map Grid.ofRows
private theorem box12112_15_gram475_run0_eq : (box12112_15_gram474_left.bind (run row12112Orientation.signs 32 0xb196b1a591a4b983b583b873b563b3729362a152a2b19271b321b1a57285b563b263b372b1727132b32175bab1a57285b563b263b372b263b372a72175217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130)) = box12112_15_gram475_run0 := by decide +kernel

private def box12112_15_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram475_run0.bind (run row12112Orientation.signs 20 0xb196b1a591a4b983b583b873b563b3729362a152a2b19271b321b1a57285b563b263b372b1727132))).map Grid.toRows)
private def box12112_15_gram475_run32 : Option (Grid 12) := box12112_15_gram475_run32Rows.map Grid.ofRows
private theorem box12112_15_gram475_run32_eq : (box12112_15_gram475_run0.bind (run row12112Orientation.signs 20 0xb196b1a591a4b983b583b873b563b3729362a152a2b19271b321b1a57285b563b263b372b1727132)) = box12112_15_gram475_run32 := by decide +kernel

private theorem box12112_15_gram475_run : box12112_15_gram474_left.bind (run row12112Orientation.signs 52 0xb196b1a591a4b983b583b873b563b3729362a152a2b19271b321b1a57285b563b263b372b1727132b32175bab1a57285b563b263b372b263b372a72175217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130) = box12112_15_gram475_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb196b1a591a4b983b583b873b563b3729362a152a2b19271b321b1a57285b563b263b372b1727132b32175bab1a57285b563b263b372b263b372a72175217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130 box12112_15_gram475_run0_eq (box12112_15_gram475_run32_eq)

def box12112_15_gram475 : Tree 12 := .close 52 0xb196b1a591a4b983b583b873b563b3729362a152a2b19271b321b1a57285b563b263b372b1727132b32175bab1a57285b563b263b372b263b372a72175217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130
private theorem box12112_15_gram475_checked : box12112_15_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram474_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram475_run (by decide +kernel)

private def box12112_15_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram474_right.bind (run row12112Orientation.signs 11 0x31988196918386739362815286328132613292712130))).map Grid.toRows)
private def box12112_15_gram476_run0 : Option (Grid 12) := box12112_15_gram476_run0Rows.map Grid.ofRows
private theorem box12112_15_gram476_run0_eq : (box12112_15_gram474_right.bind (run row12112Orientation.signs 11 0x31988196918386739362815286328132613292712130)) = box12112_15_gram476_run0 := by decide +kernel

private theorem box12112_15_gram476_run : box12112_15_gram474_right.bind (run row12112Orientation.signs 11 0x31988196918386739362815286328132613292712130) = box12112_15_gram476_run0 :=
  box12112_15_gram476_run0_eq

def box12112_15_gram476 : Tree 12 := .close 11 0x31988196918386739362815286328132613292712130
private theorem box12112_15_gram476_checked : box12112_15_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram474_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram476_run (by decide +kernel)

def box12112_15_gram474 : Tree 12 := .split 5 0x72857521728575217283 2 3 (63717362443012) box12112_15_gram475 box12112_15_gram476
private theorem box12112_15_gram474_checked : box12112_15_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram473_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram474_run box12112_15_gram474_left_eq box12112_15_gram474_right_eq box12112_15_gram475_checked box12112_15_gram476_checked

private theorem box12112_15_gram477_run : box12112_15_gram473_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram473_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram473_right

private def box12112_15_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram473_right 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram477_left : Option (Grid 12) := box12112_15_gram477_leftRows.map Grid.ofRows
private theorem box12112_15_gram477_left_eq : splitChild? row12112Orientation.signs box12112_15_gram473_right 0 0 2 3 (63717362443012) false = box12112_15_gram477_left := by decide +kernel

private def box12112_15_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram473_right 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram477_right : Option (Grid 12) := box12112_15_gram477_rightRows.map Grid.ofRows
private theorem box12112_15_gram477_right_eq : splitChild? row12112Orientation.signs box12112_15_gram473_right 0 0 2 3 (63717362443012) true = box12112_15_gram477_right := by decide +kernel

private def box12112_15_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram477_left.bind (run row12112Orientation.signs 6 0x7283b1628152613251322130))).map Grid.toRows)
private def box12112_15_gram478_run0 : Option (Grid 12) := box12112_15_gram478_run0Rows.map Grid.ofRows
private theorem box12112_15_gram478_run0_eq : (box12112_15_gram477_left.bind (run row12112Orientation.signs 6 0x7283b1628152613251322130)) = box12112_15_gram478_run0 := by decide +kernel

private theorem box12112_15_gram478_run : box12112_15_gram477_left.bind (run row12112Orientation.signs 6 0x7283b1628152613251322130) = box12112_15_gram478_run0 :=
  box12112_15_gram478_run0_eq

private def box12112_15_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram478_run0 0 0 3 6 (27468391284405) false).map Grid.toRows)
private def box12112_15_gram478_left : Option (Grid 12) := box12112_15_gram478_leftRows.map Grid.ofRows
private theorem box12112_15_gram478_left_eq : splitChild? row12112Orientation.signs box12112_15_gram478_run0 0 0 3 6 (27468391284405) false = box12112_15_gram478_left := by decide +kernel

private def box12112_15_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram478_run0 0 0 3 6 (27468391284405) true).map Grid.toRows)
private def box12112_15_gram478_right : Option (Grid 12) := box12112_15_gram478_rightRows.map Grid.ofRows
private theorem box12112_15_gram478_right_eq : splitChild? row12112Orientation.signs box12112_15_gram478_run0 0 0 3 6 (27468391284405) true = box12112_15_gram478_right := by decide +kernel

private def box12112_15_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram478_left.bind (run row12112Orientation.signs 5 0x728575637683b2636532))).map Grid.toRows)
private def box12112_15_gram479_run0 : Option (Grid 12) := box12112_15_gram479_run0Rows.map Grid.ofRows
private theorem box12112_15_gram479_run0_eq : (box12112_15_gram478_left.bind (run row12112Orientation.signs 5 0x728575637683b2636532)) = box12112_15_gram479_run0 := by decide +kernel

private theorem box12112_15_gram479_run : box12112_15_gram478_left.bind (run row12112Orientation.signs 5 0x728575637683b2636532) = box12112_15_gram479_run0 :=
  box12112_15_gram479_run0_eq

private def box12112_15_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram479_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram479_left : Option (Grid 12) := box12112_15_gram479_leftRows.map Grid.ofRows
private theorem box12112_15_gram479_left_eq : splitChild? row12112Orientation.signs box12112_15_gram479_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram479_left := by decide +kernel

private def box12112_15_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram479_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram479_right : Option (Grid 12) := box12112_15_gram479_rightRows.map Grid.ofRows
private theorem box12112_15_gram479_right_eq : splitChild? row12112Orientation.signs box12112_15_gram479_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram479_right := by decide +kernel

private def box12112_15_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram479_left.bind (run row12112Orientation.signs 28 0xb1a5a194b563b372b172917272b1b1a5a1949183b563b263b372b17293627132927172839183b263b3729362713292717285752172838132))).map Grid.toRows)
private def box12112_15_gram480_run0 : Option (Grid 12) := box12112_15_gram480_run0Rows.map Grid.ofRows
private theorem box12112_15_gram480_run0_eq : (box12112_15_gram479_left.bind (run row12112Orientation.signs 28 0xb1a5a194b563b372b172917272b1b1a5a1949183b563b263b372b17293627132927172839183b263b3729362713292717285752172838132)) = box12112_15_gram480_run0 := by decide +kernel

private theorem box12112_15_gram480_run : box12112_15_gram479_left.bind (run row12112Orientation.signs 28 0xb1a5a194b563b372b172917272b1b1a5a1949183b563b263b372b17293627132927172839183b263b3729362713292717285752172838132) = box12112_15_gram480_run0 :=
  box12112_15_gram480_run0_eq

def box12112_15_gram480 : Tree 12 := .close 28 0xb1a5a194b563b372b172917272b1b1a5a1949183b563b263b372b17293627132927172839183b263b3729362713292717285752172838132
private theorem box12112_15_gram480_checked : box12112_15_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram479_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram480_run (by decide +kernel)

private def box12112_15_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram479_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3726532a194728371835382918251828132))).map Grid.toRows)
private def box12112_15_gram481_run0 : Option (Grid 12) := box12112_15_gram481_run0Rows.map Grid.ofRows
private theorem box12112_15_gram481_run0_eq : (box12112_15_gram479_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3726532a194728371835382918251828132)) = box12112_15_gram481_run0 := by decide +kernel

private theorem box12112_15_gram481_run : box12112_15_gram479_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3726532a194728371835382918251828132) = box12112_15_gram481_run0 :=
  box12112_15_gram481_run0_eq

def box12112_15_gram481 : Tree 12 := .close 13 0x21b7b1a5b563b263b3726532a194728371835382918251828132
private theorem box12112_15_gram481_checked : box12112_15_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram479_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram481_run (by decide +kernel)

def box12112_15_gram479 : Tree 12 := .split 5 0x728575637683b2636532 2 8 (-125781897624852) box12112_15_gram480 box12112_15_gram481
private theorem box12112_15_gram479_checked : box12112_15_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram478_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram479_run box12112_15_gram479_left_eq box12112_15_gram479_right_eq box12112_15_gram480_checked box12112_15_gram481_checked

private def box12112_15_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram478_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b2637285756376836532))).map Grid.toRows)
private def box12112_15_gram482_run0 : Option (Grid 12) := box12112_15_gram482_run0Rows.map Grid.ofRows
private theorem box12112_15_gram482_run0_eq : (box12112_15_gram478_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b2637285756376836532)) = box12112_15_gram482_run0 := by decide +kernel

private theorem box12112_15_gram482_run : box12112_15_gram478_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b2637285756376836532) = box12112_15_gram482_run0 :=
  box12112_15_gram482_run0_eq

private def box12112_15_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram482_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram482_left : Option (Grid 12) := box12112_15_gram482_leftRows.map Grid.ofRows
private theorem box12112_15_gram482_left_eq : splitChild? row12112Orientation.signs box12112_15_gram482_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram482_left := by decide +kernel

private def box12112_15_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram482_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram482_right : Option (Grid 12) := box12112_15_gram482_rightRows.map Grid.ofRows
private theorem box12112_15_gram482_right_eq : splitChild? row12112Orientation.signs box12112_15_gram482_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram482_right := by decide +kernel

private def box12112_15_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram482_left.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b1a57285a1949183b563b263b372b172936275327132927172857283b263b3728132))).map Grid.toRows)
private def box12112_15_gram483_run0 : Option (Grid 12) := box12112_15_gram483_run0Rows.map Grid.ofRows
private theorem box12112_15_gram483_run0_eq : (box12112_15_gram482_left.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b1a57285a1949183b563b263b372b172936275327132927172857283b263b3728132)) = box12112_15_gram483_run0 := by decide +kernel

private theorem box12112_15_gram483_run : box12112_15_gram482_left.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b1a57285a1949183b563b263b372b172936275327132927172857283b263b3728132) = box12112_15_gram483_run0 :=
  box12112_15_gram483_run0_eq

def box12112_15_gram483 : Tree 12 := .close 30 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b1a57285a1949183b563b263b372b172936275327132927172857283b263b3728132
private theorem box12112_15_gram483_checked : box12112_15_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram482_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram483_run (by decide +kernel)

private def box12112_15_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram482_right.bind (run row12112Orientation.signs 15 0xb273b263b372b321b1a5a1947283b563b263538291825182b372b1328132))).map Grid.toRows)
private def box12112_15_gram484_run0 : Option (Grid 12) := box12112_15_gram484_run0Rows.map Grid.ofRows
private theorem box12112_15_gram484_run0_eq : (box12112_15_gram482_right.bind (run row12112Orientation.signs 15 0xb273b263b372b321b1a5a1947283b563b263538291825182b372b1328132)) = box12112_15_gram484_run0 := by decide +kernel

private theorem box12112_15_gram484_run : box12112_15_gram482_right.bind (run row12112Orientation.signs 15 0xb273b263b372b321b1a5a1947283b563b263538291825182b372b1328132) = box12112_15_gram484_run0 :=
  box12112_15_gram484_run0_eq

def box12112_15_gram484 : Tree 12 := .close 15 0xb273b263b372b321b1a5a1947283b563b263538291825182b372b1328132
private theorem box12112_15_gram484_checked : box12112_15_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram482_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram484_run (by decide +kernel)

def box12112_15_gram482 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b2637285756376836532 2 8 (-125781897624852) box12112_15_gram483 box12112_15_gram484
private theorem box12112_15_gram482_checked : box12112_15_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram478_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram482_run box12112_15_gram482_left_eq box12112_15_gram482_right_eq box12112_15_gram483_checked box12112_15_gram484_checked

def box12112_15_gram478 : Tree 12 := .split 6 0x7283b1628152613251322130 3 6 (27468391284405) box12112_15_gram479 box12112_15_gram482
private theorem box12112_15_gram478_checked : box12112_15_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram477_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram478_run box12112_15_gram478_left_eq box12112_15_gram478_right_eq box12112_15_gram479_checked box12112_15_gram482_checked

private def box12112_15_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram477_right.bind (run row12112Orientation.signs 14 0x7285927175217285752172837183b162865281528132613251322130))).map Grid.toRows)
private def box12112_15_gram485_run0 : Option (Grid 12) := box12112_15_gram485_run0Rows.map Grid.ofRows
private theorem box12112_15_gram485_run0_eq : (box12112_15_gram477_right.bind (run row12112Orientation.signs 14 0x7285927175217285752172837183b162865281528132613251322130)) = box12112_15_gram485_run0 := by decide +kernel

private theorem box12112_15_gram485_run : box12112_15_gram477_right.bind (run row12112Orientation.signs 14 0x7285927175217285752172837183b162865281528132613251322130) = box12112_15_gram485_run0 :=
  box12112_15_gram485_run0_eq

private def box12112_15_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram485_run0 0 0 3 6 (27468391284405) false).map Grid.toRows)
private def box12112_15_gram485_left : Option (Grid 12) := box12112_15_gram485_leftRows.map Grid.ofRows
private theorem box12112_15_gram485_left_eq : splitChild? row12112Orientation.signs box12112_15_gram485_run0 0 0 3 6 (27468391284405) false = box12112_15_gram485_left := by decide +kernel

private def box12112_15_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram485_run0 0 0 3 6 (27468391284405) true).map Grid.toRows)
private def box12112_15_gram485_right : Option (Grid 12) := box12112_15_gram485_rightRows.map Grid.ofRows
private theorem box12112_15_gram485_right_eq : splitChild? row12112Orientation.signs box12112_15_gram485_run0 0 0 3 6 (27468391284405) true = box12112_15_gram485_right := by decide +kernel

private def box12112_15_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram485_left.bind (run row12112Orientation.signs 11 0x869090717063a1947683918393629062863261326032))).map Grid.toRows)
private def box12112_15_gram486_run0 : Option (Grid 12) := box12112_15_gram486_run0Rows.map Grid.ofRows
private theorem box12112_15_gram486_run0_eq : (box12112_15_gram485_left.bind (run row12112Orientation.signs 11 0x869090717063a1947683918393629062863261326032)) = box12112_15_gram486_run0 := by decide +kernel

private theorem box12112_15_gram486_run : box12112_15_gram485_left.bind (run row12112Orientation.signs 11 0x869090717063a1947683918393629062863261326032) = box12112_15_gram486_run0 :=
  box12112_15_gram486_run0_eq

private def box12112_15_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram486_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram486_left : Option (Grid 12) := box12112_15_gram486_leftRows.map Grid.ofRows
private theorem box12112_15_gram486_left_eq : splitChild? row12112Orientation.signs box12112_15_gram486_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram486_left := by decide +kernel

private def box12112_15_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram486_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram486_right : Option (Grid 12) := box12112_15_gram486_rightRows.map Grid.ofRows
private theorem box12112_15_gram486_right_eq : splitChild? row12112Orientation.signs box12112_15_gram486_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram486_right := by decide +kernel

private def box12112_15_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram486_left.bind (run row12112Orientation.signs 19 0x6194648384914391869081939183806386929362906292719071928672839183718386328132))).map Grid.toRows)
private def box12112_15_gram487_run0 : Option (Grid 12) := box12112_15_gram487_run0Rows.map Grid.ofRows
private theorem box12112_15_gram487_run0_eq : (box12112_15_gram486_left.bind (run row12112Orientation.signs 19 0x6194648384914391869081939183806386929362906292719071928672839183718386328132)) = box12112_15_gram487_run0 := by decide +kernel

private theorem box12112_15_gram487_run : box12112_15_gram486_left.bind (run row12112Orientation.signs 19 0x6194648384914391869081939183806386929362906292719071928672839183718386328132) = box12112_15_gram487_run0 :=
  box12112_15_gram487_run0_eq

def box12112_15_gram487 : Tree 12 := .close 19 0x6194648384914391869081939183806386929362906292719071928672839183718386328132
private theorem box12112_15_gram487_checked : box12112_15_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram486_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram487_run (by decide +kernel)

private def box12112_15_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram486_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727285b263b372752172857183b26381528132))).map Grid.toRows)
private def box12112_15_gram488_run0 : Option (Grid 12) := box12112_15_gram488_run0Rows.map Grid.ofRows
private theorem box12112_15_gram488_run0_eq : (box12112_15_gram486_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727285b263b372752172857183b26381528132)) = box12112_15_gram488_run0 := by decide +kernel

private theorem box12112_15_gram488_run : box12112_15_gram486_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727285b263b372752172857183b26381528132) = box12112_15_gram488_run0 :=
  box12112_15_gram488_run0_eq

private def box12112_15_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram488_run0 0 0 2 3 (70722160267994) false).map Grid.toRows)
private def box12112_15_gram488_left : Option (Grid 12) := box12112_15_gram488_leftRows.map Grid.ofRows
private theorem box12112_15_gram488_left_eq : splitChild? row12112Orientation.signs box12112_15_gram488_run0 0 0 2 3 (70722160267994) false = box12112_15_gram488_left := by decide +kernel

private def box12112_15_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram488_run0 0 0 2 3 (70722160267994) true).map Grid.toRows)
private def box12112_15_gram488_right : Option (Grid 12) := box12112_15_gram488_rightRows.map Grid.ofRows
private theorem box12112_15_gram488_right_eq : splitChild? row12112Orientation.signs box12112_15_gram488_run0 0 0 2 3 (70722160267994) true = box12112_15_gram488_right := by decide +kernel

private def box12112_15_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram488_left.bind (run row12112Orientation.signs 13 0x21b7b1a572837183b563b26353825182b3726532813251322130))).map Grid.toRows)
private def box12112_15_gram489_run0 : Option (Grid 12) := box12112_15_gram489_run0Rows.map Grid.ofRows
private theorem box12112_15_gram489_run0_eq : (box12112_15_gram488_left.bind (run row12112Orientation.signs 13 0x21b7b1a572837183b563b26353825182b3726532813251322130)) = box12112_15_gram489_run0 := by decide +kernel

private theorem box12112_15_gram489_run : box12112_15_gram488_left.bind (run row12112Orientation.signs 13 0x21b7b1a572837183b563b26353825182b3726532813251322130) = box12112_15_gram489_run0 :=
  box12112_15_gram489_run0_eq

def box12112_15_gram489 : Tree 12 := .close 13 0x21b7b1a572837183b563b26353825182b3726532813251322130
private theorem box12112_15_gram489_checked : box12112_15_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram489_run (by decide +kernel)

private def box12112_15_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram488_right.bind (run row12112Orientation.signs 19 0x9164649164818690648081638063849186909183806393629062815286328132613260322130))).map Grid.toRows)
private def box12112_15_gram490_run0 : Option (Grid 12) := box12112_15_gram490_run0Rows.map Grid.ofRows
private theorem box12112_15_gram490_run0_eq : (box12112_15_gram488_right.bind (run row12112Orientation.signs 19 0x9164649164818690648081638063849186909183806393629062815286328132613260322130)) = box12112_15_gram490_run0 := by decide +kernel

private theorem box12112_15_gram490_run : box12112_15_gram488_right.bind (run row12112Orientation.signs 19 0x9164649164818690648081638063849186909183806393629062815286328132613260322130) = box12112_15_gram490_run0 :=
  box12112_15_gram490_run0_eq

def box12112_15_gram490 : Tree 12 := .close 19 0x9164649164818690648081638063849186909183806393629062815286328132613260322130
private theorem box12112_15_gram490_checked : box12112_15_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram490_run (by decide +kernel)

def box12112_15_gram488 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b3727285b263b372752172857183b26381528132 2 3 (70722160267994) box12112_15_gram489 box12112_15_gram490
private theorem box12112_15_gram488_checked : box12112_15_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram486_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram488_run box12112_15_gram488_left_eq box12112_15_gram488_right_eq box12112_15_gram489_checked box12112_15_gram490_checked

def box12112_15_gram486 : Tree 12 := .split 11 0x869090717063a1947683918393629062863261326032 2 8 (-125781897624852) box12112_15_gram487 box12112_15_gram488
private theorem box12112_15_gram486_checked : box12112_15_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram485_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram486_run box12112_15_gram486_left_eq box12112_15_gram486_right_eq box12112_15_gram487_checked box12112_15_gram488_checked

private def box12112_15_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram485_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265326132))).map Grid.toRows)
private def box12112_15_gram491_run0 : Option (Grid 12) := box12112_15_gram491_run0Rows.map Grid.ofRows
private theorem box12112_15_gram491_run0_eq : (box12112_15_gram485_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265326132)) = box12112_15_gram491_run0 := by decide +kernel

private theorem box12112_15_gram491_run : box12112_15_gram485_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265326132) = box12112_15_gram491_run0 :=
  box12112_15_gram491_run0_eq

private def box12112_15_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram491_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram491_left : Option (Grid 12) := box12112_15_gram491_leftRows.map Grid.ofRows
private theorem box12112_15_gram491_left_eq : splitChild? row12112Orientation.signs box12112_15_gram491_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram491_left := by decide +kernel

private def box12112_15_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram491_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram491_right : Option (Grid 12) := box12112_15_gram491_rightRows.map Grid.ofRows
private theorem box12112_15_gram491_right_eq : splitChild? row12112Orientation.signs box12112_15_gram491_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram491_right := by decide +kernel

private def box12112_15_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram491_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a653b372a152a2b1a321a3b7b1a5b563b263b372b172a152a2b1a341a721b321b1a57285b563b263b372b1724391a25175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_15_gram492_run0 : Option (Grid 12) := box12112_15_gram492_run0Rows.map Grid.ofRows
private theorem box12112_15_gram492_run0_eq : (box12112_15_gram491_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a653b372a152a2b1a321a3b7b1a5b563b263b372b172a152a2b1a341a721b321b1a57285b563b263b372b1724391a25175217285a194728391837183b263b37281528132)) = box12112_15_gram492_run0 := by decide +kernel

private def box12112_15_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram492_run0.bind (run row12112Orientation.signs 4 0x61a4a6b3a653b372))).map Grid.toRows)
private def box12112_15_gram492_run32 : Option (Grid 12) := box12112_15_gram492_run32Rows.map Grid.ofRows
private theorem box12112_15_gram492_run32_eq : (box12112_15_gram492_run0.bind (run row12112Orientation.signs 4 0x61a4a6b3a653b372)) = box12112_15_gram492_run32 := by decide +kernel

private theorem box12112_15_gram492_run : box12112_15_gram491_left.bind (run row12112Orientation.signs 36 0x61a4a6b3a653b372a152a2b1a321a3b7b1a5b563b263b372b172a152a2b1a341a721b321b1a57285b563b263b372b1724391a25175217285a194728391837183b263b37281528132) = box12112_15_gram492_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x61a4a6b3a653b372a152a2b1a321a3b7b1a5b563b263b372b172a152a2b1a341a721b321b1a57285b563b263b372b1724391a25175217285a194728391837183b263b37281528132 box12112_15_gram492_run0_eq (box12112_15_gram492_run32_eq)

def box12112_15_gram492 : Tree 12 := .close 36 0x61a4a6b3a653b372a152a2b1a321a3b7b1a5b563b263b372b172a152a2b1a341a721b321b1a57285b563b263b372b1724391a25175217285a194728391837183b263b37281528132
private theorem box12112_15_gram492_checked : box12112_15_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram492_run (by decide +kernel)

private def box12112_15_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram491_right.bind (run row12112Orientation.signs 25 0xb1a5b563b263b372b263b372b172b263b372b263b372b263b37240317285b263b372439175217285a1949183718381528132))).map Grid.toRows)
private def box12112_15_gram493_run0 : Option (Grid 12) := box12112_15_gram493_run0Rows.map Grid.ofRows
private theorem box12112_15_gram493_run0_eq : (box12112_15_gram491_right.bind (run row12112Orientation.signs 25 0xb1a5b563b263b372b263b372b172b263b372b263b372b263b37240317285b263b372439175217285a1949183718381528132)) = box12112_15_gram493_run0 := by decide +kernel

private theorem box12112_15_gram493_run : box12112_15_gram491_right.bind (run row12112Orientation.signs 25 0xb1a5b563b263b372b263b372b172b263b372b263b372b263b37240317285b263b372439175217285a1949183718381528132) = box12112_15_gram493_run0 :=
  box12112_15_gram493_run0_eq

private def box12112_15_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram493_run0 0 0 2 3 (70722160267994) false).map Grid.toRows)
private def box12112_15_gram493_left : Option (Grid 12) := box12112_15_gram493_leftRows.map Grid.ofRows
private theorem box12112_15_gram493_left_eq : splitChild? row12112Orientation.signs box12112_15_gram493_run0 0 0 2 3 (70722160267994) false = box12112_15_gram493_left := by decide +kernel

private def box12112_15_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram493_run0 0 0 2 3 (70722160267994) true).map Grid.toRows)
private def box12112_15_gram493_right : Option (Grid 12) := box12112_15_gram493_rightRows.map Grid.ofRows
private theorem box12112_15_gram493_right_eq : splitChild? row12112Orientation.signs box12112_15_gram493_run0 0 0 2 3 (70722160267994) true = box12112_15_gram493_right := by decide +kernel

private def box12112_15_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram493_left.bind (run row12112Orientation.signs 7 0x21b7b1a572837183813251322130))).map Grid.toRows)
private def box12112_15_gram494_run0 : Option (Grid 12) := box12112_15_gram494_run0Rows.map Grid.ofRows
private theorem box12112_15_gram494_run0_eq : (box12112_15_gram493_left.bind (run row12112Orientation.signs 7 0x21b7b1a572837183813251322130)) = box12112_15_gram494_run0 := by decide +kernel

private theorem box12112_15_gram494_run : box12112_15_gram493_left.bind (run row12112Orientation.signs 7 0x21b7b1a572837183813251322130) = box12112_15_gram494_run0 :=
  box12112_15_gram494_run0_eq

def box12112_15_gram494 : Tree 12 := .close 7 0x21b7b1a572837183813251322130
private theorem box12112_15_gram494_checked : box12112_15_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram493_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram494_run (by decide +kernel)

private def box12112_15_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram493_right.bind (run row12112Orientation.signs 32 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285728391837183b563b2634253b372b1729362a15281526532813271325132a2b192717521b3212130))).map Grid.toRows)
private def box12112_15_gram495_run0 : Option (Grid 12) := box12112_15_gram495_run0Rows.map Grid.ofRows
private theorem box12112_15_gram495_run0_eq : (box12112_15_gram493_right.bind (run row12112Orientation.signs 32 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285728391837183b563b2634253b372b1729362a15281526532813271325132a2b192717521b3212130)) = box12112_15_gram495_run0 := by decide +kernel

private def box12112_15_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram495_run0.bind (run row12112Orientation.signs 6 0x21b77285b1a4a194b263a982))).map Grid.toRows)
private def box12112_15_gram495_run32 : Option (Grid 12) := box12112_15_gram495_run32Rows.map Grid.ofRows
private theorem box12112_15_gram495_run32_eq : (box12112_15_gram495_run0.bind (run row12112Orientation.signs 6 0x21b77285b1a4a194b263a982)) = box12112_15_gram495_run32 := by decide +kernel

private theorem box12112_15_gram495_run : box12112_15_gram493_right.bind (run row12112Orientation.signs 38 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285728391837183b563b2634253b372b1729362a15281526532813271325132a2b192717521b3212130) = box12112_15_gram495_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285728391837183b563b2634253b372b1729362a15281526532813271325132a2b192717521b3212130 box12112_15_gram495_run0_eq (box12112_15_gram495_run32_eq)

def box12112_15_gram495 : Tree 12 := .close 38 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285728391837183b563b2634253b372b1729362a15281526532813271325132a2b192717521b3212130
private theorem box12112_15_gram495_checked : box12112_15_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram493_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram495_run (by decide +kernel)

def box12112_15_gram493 : Tree 12 := .split 25 0xb1a5b563b263b372b263b372b172b263b372b263b372b263b37240317285b263b372439175217285a1949183718381528132 2 3 (70722160267994) box12112_15_gram494 box12112_15_gram495
private theorem box12112_15_gram493_checked : box12112_15_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram491_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram493_run box12112_15_gram493_left_eq box12112_15_gram493_right_eq box12112_15_gram494_checked box12112_15_gram495_checked

def box12112_15_gram491 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265326132 2 8 (-125781897624852) box12112_15_gram492 box12112_15_gram493
private theorem box12112_15_gram491_checked : box12112_15_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram485_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram491_run box12112_15_gram491_left_eq box12112_15_gram491_right_eq box12112_15_gram492_checked box12112_15_gram493_checked

def box12112_15_gram485 : Tree 12 := .split 14 0x7285927175217285752172837183b162865281528132613251322130 3 6 (27468391284405) box12112_15_gram486 box12112_15_gram491
private theorem box12112_15_gram485_checked : box12112_15_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram477_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram485_run box12112_15_gram485_left_eq box12112_15_gram485_right_eq box12112_15_gram486_checked box12112_15_gram491_checked

def box12112_15_gram477 : Tree 12 := .split 0 0x0 2 3 (63717362443012) box12112_15_gram478 box12112_15_gram485
private theorem box12112_15_gram477_checked : box12112_15_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram473_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram477_run box12112_15_gram477_left_eq box12112_15_gram477_right_eq box12112_15_gram478_checked box12112_15_gram485_checked

def box12112_15_gram473 : Tree 12 := .split 0 0x0 2 8 (-137347822306155) box12112_15_gram474 box12112_15_gram477
theorem box12112_15_gram473_checked : box12112_15_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram472_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram473_run box12112_15_gram473_left_eq box12112_15_gram473_right_eq box12112_15_gram474_checked box12112_15_gram477_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
