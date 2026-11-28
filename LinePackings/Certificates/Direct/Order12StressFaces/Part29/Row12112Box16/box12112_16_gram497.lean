module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_16_gram497_run : box12112_16_gram496_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram496_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram496_left

private def box12112_16_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram496_left 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram497_left : Option (Grid 12) := box12112_16_gram497_leftRows.map Grid.ofRows
private theorem box12112_16_gram497_left_eq : splitChild? row12112Orientation.signs box12112_16_gram496_left 0 0 2 8 (-137666693116436) false = box12112_16_gram497_left := by decide +kernel

private def box12112_16_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram496_left 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram497_right : Option (Grid 12) := box12112_16_gram497_rightRows.map Grid.ofRows
private theorem box12112_16_gram497_right_eq : splitChild? row12112Orientation.signs box12112_16_gram496_left 0 0 2 8 (-137666693116436) true = box12112_16_gram497_right := by decide +kernel

private def box12112_16_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram497_left.bind (run row12112Orientation.signs 11 0x72859183936292717521728575217285752172838132))).map Grid.toRows)
private def box12112_16_gram498_run0 : Option (Grid 12) := box12112_16_gram498_run0Rows.map Grid.ofRows
private theorem box12112_16_gram498_run0_eq : (box12112_16_gram497_left.bind (run row12112Orientation.signs 11 0x72859183936292717521728575217285752172838132)) = box12112_16_gram498_run0 := by decide +kernel

private theorem box12112_16_gram498_run : box12112_16_gram497_left.bind (run row12112Orientation.signs 11 0x72859183936292717521728575217285752172838132) = box12112_16_gram498_run0 :=
  box12112_16_gram498_run0_eq

private def box12112_16_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram498_run0 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram498_left : Option (Grid 12) := box12112_16_gram498_leftRows.map Grid.ofRows
private theorem box12112_16_gram498_left_eq : splitChild? row12112Orientation.signs box12112_16_gram498_run0 0 0 2 3 (63865195054313) false = box12112_16_gram498_left := by decide +kernel

private def box12112_16_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram498_run0 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram498_right : Option (Grid 12) := box12112_16_gram498_rightRows.map Grid.ofRows
private theorem box12112_16_gram498_right_eq : splitChild? row12112Orientation.signs box12112_16_gram498_run0 0 0 2 3 (63865195054313) true = box12112_16_gram498_right := by decide +kernel

private def box12112_16_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram498_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372b1727521b263b37271327285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130))).map Grid.toRows)
private def box12112_16_gram499_run0 : Option (Grid 12) := box12112_16_gram499_run0Rows.map Grid.ofRows
private theorem box12112_16_gram499_run0_eq : (box12112_16_gram498_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372b1727521b263b37271327285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130)) = box12112_16_gram499_run0 := by decide +kernel

private def box12112_16_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram499_run0.bind (run row12112Orientation.signs 10 0x51bab1a5b563b372a152a2b1b321b1a5b563b263))).map Grid.toRows)
private def box12112_16_gram499_run32 : Option (Grid 12) := box12112_16_gram499_run32Rows.map Grid.ofRows
private theorem box12112_16_gram499_run32_eq : (box12112_16_gram499_run0.bind (run row12112Orientation.signs 10 0x51bab1a5b563b372a152a2b1b321b1a5b563b263)) = box12112_16_gram499_run32 := by decide +kernel

private theorem box12112_16_gram499_run : box12112_16_gram498_left.bind (run row12112Orientation.signs 42 0x51bab1a5b563b372a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372b1727521b263b37271327285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130) = box12112_16_gram499_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51bab1a5b563b372a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372b1727521b263b37271327285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130 box12112_16_gram499_run0_eq (box12112_16_gram499_run32_eq)

def box12112_16_gram499 : Tree 12 := .close 42 0x51bab1a5b563b372a152a2b1b321b1a5b563b263b372b172b321b1a57285b563b263b372b1727521b263b37271327285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130
private theorem box12112_16_gram499_checked : box12112_16_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram498_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram499_run (by decide +kernel)

private def box12112_16_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram498_right.bind (run row12112Orientation.signs 16 0x2187829681969286728391837183867393628152863281326132513292712130))).map Grid.toRows)
private def box12112_16_gram500_run0 : Option (Grid 12) := box12112_16_gram500_run0Rows.map Grid.ofRows
private theorem box12112_16_gram500_run0_eq : (box12112_16_gram498_right.bind (run row12112Orientation.signs 16 0x2187829681969286728391837183867393628152863281326132513292712130)) = box12112_16_gram500_run0 := by decide +kernel

private theorem box12112_16_gram500_run : box12112_16_gram498_right.bind (run row12112Orientation.signs 16 0x2187829681969286728391837183867393628152863281326132513292712130) = box12112_16_gram500_run0 :=
  box12112_16_gram500_run0_eq

def box12112_16_gram500 : Tree 12 := .close 16 0x2187829681969286728391837183867393628152863281326132513292712130
private theorem box12112_16_gram500_checked : box12112_16_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram498_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram500_run (by decide +kernel)

def box12112_16_gram498 : Tree 12 := .split 11 0x72859183936292717521728575217285752172838132 2 3 (63865195054313) box12112_16_gram499 box12112_16_gram500
private theorem box12112_16_gram498_checked : box12112_16_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram497_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram498_run box12112_16_gram498_left_eq box12112_16_gram498_right_eq box12112_16_gram499_checked box12112_16_gram500_checked

private theorem box12112_16_gram501_run : box12112_16_gram497_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram497_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram497_right

private def box12112_16_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram497_right 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram501_left : Option (Grid 12) := box12112_16_gram501_leftRows.map Grid.ofRows
private theorem box12112_16_gram501_left_eq : splitChild? row12112Orientation.signs box12112_16_gram497_right 0 0 2 3 (63865195054313) false = box12112_16_gram501_left := by decide +kernel

private def box12112_16_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram497_right 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram501_right : Option (Grid 12) := box12112_16_gram501_rightRows.map Grid.ofRows
private theorem box12112_16_gram501_right_eq : splitChild? row12112Orientation.signs box12112_16_gram497_right 0 0 2 3 (63865195054313) true = box12112_16_gram501_right := by decide +kernel

private def box12112_16_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram501_left.bind (run row12112Orientation.signs 6 0x7283b1628152613251322130))).map Grid.toRows)
private def box12112_16_gram502_run0 : Option (Grid 12) := box12112_16_gram502_run0Rows.map Grid.ofRows
private theorem box12112_16_gram502_run0_eq : (box12112_16_gram501_left.bind (run row12112Orientation.signs 6 0x7283b1628152613251322130)) = box12112_16_gram502_run0 := by decide +kernel

private theorem box12112_16_gram502_run : box12112_16_gram501_left.bind (run row12112Orientation.signs 6 0x7283b1628152613251322130) = box12112_16_gram502_run0 :=
  box12112_16_gram502_run0_eq

private def box12112_16_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram502_run0 0 0 3 6 (27866141072741) false).map Grid.toRows)
private def box12112_16_gram502_left : Option (Grid 12) := box12112_16_gram502_leftRows.map Grid.ofRows
private theorem box12112_16_gram502_left_eq : splitChild? row12112Orientation.signs box12112_16_gram502_run0 0 0 3 6 (27866141072741) false = box12112_16_gram502_left := by decide +kernel

private def box12112_16_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram502_run0 0 0 3 6 (27866141072741) true).map Grid.toRows)
private def box12112_16_gram502_right : Option (Grid 12) := box12112_16_gram502_rightRows.map Grid.ofRows
private theorem box12112_16_gram502_right_eq : splitChild? row12112Orientation.signs box12112_16_gram502_run0 0 0 3 6 (27866141072741) true = box12112_16_gram502_right := by decide +kernel

private def box12112_16_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram502_left.bind (run row12112Orientation.signs 5 0x728575637683b2636532))).map Grid.toRows)
private def box12112_16_gram503_run0 : Option (Grid 12) := box12112_16_gram503_run0Rows.map Grid.ofRows
private theorem box12112_16_gram503_run0_eq : (box12112_16_gram502_left.bind (run row12112Orientation.signs 5 0x728575637683b2636532)) = box12112_16_gram503_run0 := by decide +kernel

private theorem box12112_16_gram503_run : box12112_16_gram502_left.bind (run row12112Orientation.signs 5 0x728575637683b2636532) = box12112_16_gram503_run0 :=
  box12112_16_gram503_run0_eq

private def box12112_16_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram503_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram503_left : Option (Grid 12) := box12112_16_gram503_leftRows.map Grid.ofRows
private theorem box12112_16_gram503_left_eq : splitChild? row12112Orientation.signs box12112_16_gram503_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram503_left := by decide +kernel

private def box12112_16_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram503_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram503_right : Option (Grid 12) := box12112_16_gram503_rightRows.map Grid.ofRows
private theorem box12112_16_gram503_right_eq : splitChild? row12112Orientation.signs box12112_16_gram503_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram503_right := by decide +kernel

private def box12112_16_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram503_left.bind (run row12112Orientation.signs 30 0x91a49183817371b2a1527132a2b172b1b1a5a1949183b563b263b372b1729362713292717283b263b3727285b263b372753271327285752172838132))).map Grid.toRows)
private def box12112_16_gram504_run0 : Option (Grid 12) := box12112_16_gram504_run0Rows.map Grid.ofRows
private theorem box12112_16_gram504_run0_eq : (box12112_16_gram503_left.bind (run row12112Orientation.signs 30 0x91a49183817371b2a1527132a2b172b1b1a5a1949183b563b263b372b1729362713292717283b263b3727285b263b372753271327285752172838132)) = box12112_16_gram504_run0 := by decide +kernel

private theorem box12112_16_gram504_run : box12112_16_gram503_left.bind (run row12112Orientation.signs 30 0x91a49183817371b2a1527132a2b172b1b1a5a1949183b563b263b372b1729362713292717283b263b3727285b263b372753271327285752172838132) = box12112_16_gram504_run0 :=
  box12112_16_gram504_run0_eq

def box12112_16_gram504 : Tree 12 := .close 30 0x91a49183817371b2a1527132a2b172b1b1a5a1949183b563b263b372b1729362713292717283b263b3727285b263b372753271327285752172838132
private theorem box12112_16_gram504_checked : box12112_16_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram503_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram504_run (by decide +kernel)

private def box12112_16_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram503_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b372653271325132a1947283538291828132))).map Grid.toRows)
private def box12112_16_gram505_run0 : Option (Grid 12) := box12112_16_gram505_run0Rows.map Grid.ofRows
private theorem box12112_16_gram505_run0_eq : (box12112_16_gram503_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b372653271325132a1947283538291828132)) = box12112_16_gram505_run0 := by decide +kernel

private theorem box12112_16_gram505_run : box12112_16_gram503_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b372653271325132a1947283538291828132) = box12112_16_gram505_run0 :=
  box12112_16_gram505_run0_eq

def box12112_16_gram505 : Tree 12 := .close 13 0x21b7b1a5b563b263b372653271325132a1947283538291828132
private theorem box12112_16_gram505_checked : box12112_16_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram503_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram505_run (by decide +kernel)

def box12112_16_gram503 : Tree 12 := .split 5 0x728575637683b2636532 2 8 (-126123127244602) box12112_16_gram504 box12112_16_gram505
private theorem box12112_16_gram503_checked : box12112_16_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram502_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram503_run box12112_16_gram503_left_eq box12112_16_gram503_right_eq box12112_16_gram504_checked box12112_16_gram505_checked

private def box12112_16_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram502_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372728575637683b26386526532))).map Grid.toRows)
private def box12112_16_gram506_run0 : Option (Grid 12) := box12112_16_gram506_run0Rows.map Grid.ofRows
private theorem box12112_16_gram506_run0_eq : (box12112_16_gram502_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372728575637683b26386526532)) = box12112_16_gram506_run0 := by decide +kernel

private theorem box12112_16_gram506_run : box12112_16_gram502_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372728575637683b26386526532) = box12112_16_gram506_run0 :=
  box12112_16_gram506_run0_eq

private def box12112_16_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram506_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram506_left : Option (Grid 12) := box12112_16_gram506_leftRows.map Grid.ofRows
private theorem box12112_16_gram506_left_eq : splitChild? row12112Orientation.signs box12112_16_gram506_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram506_left := by decide +kernel

private def box12112_16_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram506_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram506_right : Option (Grid 12) := box12112_16_gram506_rightRows.map Grid.ofRows
private theorem box12112_16_gram506_right_eq : splitChild? row12112Orientation.signs box12112_16_gram506_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram506_right := by decide +kernel

private def box12112_16_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram506_left.bind (run row12112Orientation.signs 30 0x51bab1a5a194918381b2a152b132a2b1b1a5b873b563b263b372b321b1a57285a1949183b563b263b372b17293627532927172857283b263b3728132))).map Grid.toRows)
private def box12112_16_gram507_run0 : Option (Grid 12) := box12112_16_gram507_run0Rows.map Grid.ofRows
private theorem box12112_16_gram507_run0_eq : (box12112_16_gram506_left.bind (run row12112Orientation.signs 30 0x51bab1a5a194918381b2a152b132a2b1b1a5b873b563b263b372b321b1a57285a1949183b563b263b372b17293627532927172857283b263b3728132)) = box12112_16_gram507_run0 := by decide +kernel

private theorem box12112_16_gram507_run : box12112_16_gram506_left.bind (run row12112Orientation.signs 30 0x51bab1a5a194918381b2a152b132a2b1b1a5b873b563b263b372b321b1a57285a1949183b563b263b372b17293627532927172857283b263b3728132) = box12112_16_gram507_run0 :=
  box12112_16_gram507_run0_eq

def box12112_16_gram507 : Tree 12 := .close 30 0x51bab1a5a194918381b2a152b132a2b1b1a5b873b563b263b372b321b1a57285a1949183b563b263b372b17293627532927172857283b263b3728132
private theorem box12112_16_gram507_checked : box12112_16_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram506_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram507_run (by decide +kernel)

private def box12112_16_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram506_right.bind (run row12112Orientation.signs 13 0xb1a5b563b372b172653271325386a19472839182518286328132))).map Grid.toRows)
private def box12112_16_gram508_run0 : Option (Grid 12) := box12112_16_gram508_run0Rows.map Grid.ofRows
private theorem box12112_16_gram508_run0_eq : (box12112_16_gram506_right.bind (run row12112Orientation.signs 13 0xb1a5b563b372b172653271325386a19472839182518286328132)) = box12112_16_gram508_run0 := by decide +kernel

private theorem box12112_16_gram508_run : box12112_16_gram506_right.bind (run row12112Orientation.signs 13 0xb1a5b563b372b172653271325386a19472839182518286328132) = box12112_16_gram508_run0 :=
  box12112_16_gram508_run0_eq

def box12112_16_gram508 : Tree 12 := .close 13 0xb1a5b563b372b172653271325386a19472839182518286328132
private theorem box12112_16_gram508_checked : box12112_16_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram508_run (by decide +kernel)

def box12112_16_gram506 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372728575637683b26386526532 2 8 (-126123127244602) box12112_16_gram507 box12112_16_gram508
private theorem box12112_16_gram506_checked : box12112_16_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram502_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram506_run box12112_16_gram506_left_eq box12112_16_gram506_right_eq box12112_16_gram507_checked box12112_16_gram508_checked

def box12112_16_gram502 : Tree 12 := .split 6 0x7283b1628152613251322130 3 6 (27866141072741) box12112_16_gram503 box12112_16_gram506
private theorem box12112_16_gram502_checked : box12112_16_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram501_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram502_run box12112_16_gram502_left_eq box12112_16_gram502_right_eq box12112_16_gram503_checked box12112_16_gram506_checked

private def box12112_16_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram501_right.bind (run row12112Orientation.signs 14 0x72859271752172857521728371834253b16281528132613251322130))).map Grid.toRows)
private def box12112_16_gram509_run0 : Option (Grid 12) := box12112_16_gram509_run0Rows.map Grid.ofRows
private theorem box12112_16_gram509_run0_eq : (box12112_16_gram501_right.bind (run row12112Orientation.signs 14 0x72859271752172857521728371834253b16281528132613251322130)) = box12112_16_gram509_run0 := by decide +kernel

private theorem box12112_16_gram509_run : box12112_16_gram501_right.bind (run row12112Orientation.signs 14 0x72859271752172857521728371834253b16281528132613251322130) = box12112_16_gram509_run0 :=
  box12112_16_gram509_run0_eq

private def box12112_16_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram509_run0 0 0 3 6 (27866141072741) false).map Grid.toRows)
private def box12112_16_gram509_left : Option (Grid 12) := box12112_16_gram509_leftRows.map Grid.ofRows
private theorem box12112_16_gram509_left_eq : splitChild? row12112Orientation.signs box12112_16_gram509_run0 0 0 3 6 (27866141072741) false = box12112_16_gram509_left := by decide +kernel

private def box12112_16_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram509_run0 0 0 3 6 (27866141072741) true).map Grid.toRows)
private def box12112_16_gram509_right : Option (Grid 12) := box12112_16_gram509_rightRows.map Grid.ofRows
private theorem box12112_16_gram509_right_eq : splitChild? row12112Orientation.signs box12112_16_gram509_run0 0 0 3 6 (27866141072741) true = box12112_16_gram509_right := by decide +kernel

private def box12112_16_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram509_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032))).map Grid.toRows)
private def box12112_16_gram510_run0 : Option (Grid 12) := box12112_16_gram510_run0Rows.map Grid.ofRows
private theorem box12112_16_gram510_run0_eq : (box12112_16_gram509_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032)) = box12112_16_gram510_run0 := by decide +kernel

private theorem box12112_16_gram510_run : box12112_16_gram509_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032) = box12112_16_gram510_run0 :=
  box12112_16_gram510_run0_eq

private def box12112_16_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram510_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram510_left : Option (Grid 12) := box12112_16_gram510_leftRows.map Grid.ofRows
private theorem box12112_16_gram510_left_eq : splitChild? row12112Orientation.signs box12112_16_gram510_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram510_left := by decide +kernel

private def box12112_16_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram510_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram510_right : Option (Grid 12) := box12112_16_gram510_rightRows.map Grid.ofRows
private theorem box12112_16_gram510_right_eq : splitChild? row12112Orientation.signs box12112_16_gram510_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram510_right := by decide +kernel

private def box12112_16_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram510_left.bind (run row12112Orientation.signs 21 0x619464838491439186908193918381638063869293629062927190719286728572839183718386328132))).map Grid.toRows)
private def box12112_16_gram511_run0 : Option (Grid 12) := box12112_16_gram511_run0Rows.map Grid.ofRows
private theorem box12112_16_gram511_run0_eq : (box12112_16_gram510_left.bind (run row12112Orientation.signs 21 0x619464838491439186908193918381638063869293629062927190719286728572839183718386328132)) = box12112_16_gram511_run0 := by decide +kernel

private theorem box12112_16_gram511_run : box12112_16_gram510_left.bind (run row12112Orientation.signs 21 0x619464838491439186908193918381638063869293629062927190719286728572839183718386328132) = box12112_16_gram511_run0 :=
  box12112_16_gram511_run0_eq

def box12112_16_gram511 : Tree 12 := .close 21 0x619464838491439186908193918381638063869293629062927190719286728572839183718386328132
private theorem box12112_16_gram511_checked : box12112_16_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram510_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram511_run (by decide +kernel)

private def box12112_16_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram510_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b3729071752172857183b26381528132))).map Grid.toRows)
private def box12112_16_gram512_run0 : Option (Grid 12) := box12112_16_gram512_run0Rows.map Grid.ofRows
private theorem box12112_16_gram512_run0_eq : (box12112_16_gram510_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b3729071752172857183b26381528132)) = box12112_16_gram512_run0 := by decide +kernel

private theorem box12112_16_gram512_run : box12112_16_gram510_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b3729071752172857183b26381528132) = box12112_16_gram512_run0 :=
  box12112_16_gram512_run0_eq

private def box12112_16_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram512_run0 0 0 2 3 (70804221830350) false).map Grid.toRows)
private def box12112_16_gram512_left : Option (Grid 12) := box12112_16_gram512_leftRows.map Grid.ofRows
private theorem box12112_16_gram512_left_eq : splitChild? row12112Orientation.signs box12112_16_gram512_run0 0 0 2 3 (70804221830350) false = box12112_16_gram512_left := by decide +kernel

private def box12112_16_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram512_run0 0 0 2 3 (70804221830350) true).map Grid.toRows)
private def box12112_16_gram512_right : Option (Grid 12) := box12112_16_gram512_rightRows.map Grid.ofRows
private theorem box12112_16_gram512_right_eq : splitChild? row12112Orientation.signs box12112_16_gram512_run0 0 0 2 3 (70804221830350) true = box12112_16_gram512_right := by decide +kernel

private def box12112_16_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram512_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a572837183b563b26381635382b372b172863265328132613251322130))).map Grid.toRows)
private def box12112_16_gram513_run0 : Option (Grid 12) := box12112_16_gram513_run0Rows.map Grid.ofRows
private theorem box12112_16_gram513_run0_eq : (box12112_16_gram512_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a572837183b563b26381635382b372b172863265328132613251322130)) = box12112_16_gram513_run0 := by decide +kernel

private theorem box12112_16_gram513_run : box12112_16_gram512_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a572837183b563b26381635382b372b172863265328132613251322130) = box12112_16_gram513_run0 :=
  box12112_16_gram513_run0_eq

def box12112_16_gram513 : Tree 12 := .close 18 0xb172713272b1b1a572837183b563b26381635382b372b172863265328132613251322130
private theorem box12112_16_gram513_checked : box12112_16_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram512_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram513_run (by decide +kernel)

private def box12112_16_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram512_right.bind (run row12112Orientation.signs 22 0x9164649164818690648081638063849190718690918380637063936290628152863281326132603292712130))).map Grid.toRows)
private def box12112_16_gram514_run0 : Option (Grid 12) := box12112_16_gram514_run0Rows.map Grid.ofRows
private theorem box12112_16_gram514_run0_eq : (box12112_16_gram512_right.bind (run row12112Orientation.signs 22 0x9164649164818690648081638063849190718690918380637063936290628152863281326132603292712130)) = box12112_16_gram514_run0 := by decide +kernel

private theorem box12112_16_gram514_run : box12112_16_gram512_right.bind (run row12112Orientation.signs 22 0x9164649164818690648081638063849190718690918380637063936290628152863281326132603292712130) = box12112_16_gram514_run0 :=
  box12112_16_gram514_run0_eq

def box12112_16_gram514 : Tree 12 := .close 22 0x9164649164818690648081638063849190718690918380637063936290628152863281326132603292712130
private theorem box12112_16_gram514_checked : box12112_16_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram512_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram514_run (by decide +kernel)

def box12112_16_gram512 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b3729071752172857183b26381528132 2 3 (70804221830350) box12112_16_gram513 box12112_16_gram514
private theorem box12112_16_gram512_checked : box12112_16_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram512_run box12112_16_gram512_left_eq box12112_16_gram512_right_eq box12112_16_gram513_checked box12112_16_gram514_checked

def box12112_16_gram510 : Tree 12 := .split 12 0x869090717063a19476839183867393629062863261326032 2 8 (-126123127244602) box12112_16_gram511 box12112_16_gram512
private theorem box12112_16_gram510_checked : box12112_16_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram509_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram510_run box12112_16_gram510_left_eq box12112_16_gram510_right_eq box12112_16_gram511_checked box12112_16_gram512_checked

private def box12112_16_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram509_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b26393626532))).map Grid.toRows)
private def box12112_16_gram515_run0 : Option (Grid 12) := box12112_16_gram515_run0Rows.map Grid.ofRows
private theorem box12112_16_gram515_run0_eq : (box12112_16_gram509_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b26393626532)) = box12112_16_gram515_run0 := by decide +kernel

private theorem box12112_16_gram515_run : box12112_16_gram509_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b26393626532) = box12112_16_gram515_run0 :=
  box12112_16_gram515_run0_eq

private def box12112_16_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram515_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram515_left : Option (Grid 12) := box12112_16_gram515_leftRows.map Grid.ofRows
private theorem box12112_16_gram515_left_eq : splitChild? row12112Orientation.signs box12112_16_gram515_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram515_left := by decide +kernel

private def box12112_16_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram515_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram515_right : Option (Grid 12) := box12112_16_gram515_rightRows.map Grid.ofRows
private theorem box12112_16_gram515_right_eq : splitChild? row12112Orientation.signs box12112_16_gram515_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram515_right := by decide +kernel

private def box12112_16_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram515_left.bind (run row12112Orientation.signs 31 0x21b7b1a4b263b453b372a152b432a2b154bab1a5b563b263b372b172b43243917285b263b3729362927175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_16_gram516_run0 : Option (Grid 12) := box12112_16_gram516_run0Rows.map Grid.ofRows
private theorem box12112_16_gram516_run0_eq : (box12112_16_gram515_left.bind (run row12112Orientation.signs 31 0x21b7b1a4b263b453b372a152b432a2b154bab1a5b563b263b372b172b43243917285b263b3729362927175217285a194728391837183b263b37281528132)) = box12112_16_gram516_run0 := by decide +kernel

private theorem box12112_16_gram516_run : box12112_16_gram515_left.bind (run row12112Orientation.signs 31 0x21b7b1a4b263b453b372a152b432a2b154bab1a5b563b263b372b172b43243917285b263b3729362927175217285a194728391837183b263b37281528132) = box12112_16_gram516_run0 :=
  box12112_16_gram516_run0_eq

def box12112_16_gram516 : Tree 12 := .close 31 0x21b7b1a4b263b453b372a152b432a2b154bab1a5b563b263b372b172b43243917285b263b3729362927175217285a194728391837183b263b37281528132
private theorem box12112_16_gram516_checked : box12112_16_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram515_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram516_run (by decide +kernel)

private def box12112_16_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram515_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3724031b263b37243917285b263b37293629271752172859183718381528132))).map Grid.toRows)
private def box12112_16_gram517_run0 : Option (Grid 12) := box12112_16_gram517_run0Rows.map Grid.ofRows
private theorem box12112_16_gram517_run0_eq : (box12112_16_gram515_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3724031b263b37243917285b263b37293629271752172859183718381528132)) = box12112_16_gram517_run0 := by decide +kernel

private theorem box12112_16_gram517_run : box12112_16_gram515_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3724031b263b37243917285b263b37293629271752172859183718381528132) = box12112_16_gram517_run0 :=
  box12112_16_gram517_run0_eq

private def box12112_16_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram517_run0 0 0 2 3 (70804221830350) false).map Grid.toRows)
private def box12112_16_gram517_left : Option (Grid 12) := box12112_16_gram517_leftRows.map Grid.ofRows
private theorem box12112_16_gram517_left_eq : splitChild? row12112Orientation.signs box12112_16_gram517_run0 0 0 2 3 (70804221830350) false = box12112_16_gram517_left := by decide +kernel

private def box12112_16_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram517_run0 0 0 2 3 (70804221830350) true).map Grid.toRows)
private def box12112_16_gram517_right : Option (Grid 12) := box12112_16_gram517_rightRows.map Grid.ofRows
private theorem box12112_16_gram517_right_eq : splitChild? row12112Orientation.signs box12112_16_gram517_run0 0 0 2 3 (70804221830350) true = box12112_16_gram517_right := by decide +kernel

private def box12112_16_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram517_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b2635382b3726532713251322130))).map Grid.toRows)
private def box12112_16_gram518_run0 : Option (Grid 12) := box12112_16_gram518_run0Rows.map Grid.ofRows
private theorem box12112_16_gram518_run0_eq : (box12112_16_gram517_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b2635382b3726532713251322130)) = box12112_16_gram518_run0 := by decide +kernel

private theorem box12112_16_gram518_run : box12112_16_gram517_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b2635382b3726532713251322130) = box12112_16_gram518_run0 :=
  box12112_16_gram518_run0_eq

def box12112_16_gram518 : Tree 12 := .close 12 0x21b7b1a5a1947283b563b2635382b3726532713251322130
private theorem box12112_16_gram518_checked : box12112_16_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram517_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram518_run (by decide +kernel)

private def box12112_16_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram517_right.bind (run row12112Orientation.signs 32 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130))).map Grid.toRows)
private def box12112_16_gram519_run0 : Option (Grid 12) := box12112_16_gram519_run0Rows.map Grid.ofRows
private theorem box12112_16_gram519_run0_eq : (box12112_16_gram517_right.bind (run row12112Orientation.signs 32 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130)) = box12112_16_gram519_run0 := by decide +kernel

private def box12112_16_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram519_run0.bind (run row12112Orientation.signs 12 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982))).map Grid.toRows)
private def box12112_16_gram519_run32 : Option (Grid 12) := box12112_16_gram519_run32Rows.map Grid.ofRows
private theorem box12112_16_gram519_run32_eq : (box12112_16_gram519_run0.bind (run row12112Orientation.signs 12 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982)) = box12112_16_gram519_run32 := by decide +kernel

private theorem box12112_16_gram519_run : box12112_16_gram517_right.bind (run row12112Orientation.signs 44 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130) = box12112_16_gram519_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130 box12112_16_gram519_run0_eq (box12112_16_gram519_run32_eq)

def box12112_16_gram519 : Tree 12 := .close 44 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130
private theorem box12112_16_gram519_checked : box12112_16_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram517_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram519_run (by decide +kernel)

def box12112_16_gram517 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b3724031b263b37243917285b263b37293629271752172859183718381528132 2 3 (70804221830350) box12112_16_gram518 box12112_16_gram519
private theorem box12112_16_gram517_checked : box12112_16_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram517_run box12112_16_gram517_left_eq box12112_16_gram517_right_eq box12112_16_gram518_checked box12112_16_gram519_checked

def box12112_16_gram515 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b26393626532 2 8 (-126123127244602) box12112_16_gram516 box12112_16_gram517
private theorem box12112_16_gram515_checked : box12112_16_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram509_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram515_run box12112_16_gram515_left_eq box12112_16_gram515_right_eq box12112_16_gram516_checked box12112_16_gram517_checked

def box12112_16_gram509 : Tree 12 := .split 14 0x72859271752172857521728371834253b16281528132613251322130 3 6 (27866141072741) box12112_16_gram510 box12112_16_gram515
private theorem box12112_16_gram509_checked : box12112_16_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram501_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram509_run box12112_16_gram509_left_eq box12112_16_gram509_right_eq box12112_16_gram510_checked box12112_16_gram515_checked

def box12112_16_gram501 : Tree 12 := .split 0 0x0 2 3 (63865195054313) box12112_16_gram502 box12112_16_gram509
private theorem box12112_16_gram501_checked : box12112_16_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram497_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram501_run box12112_16_gram501_left_eq box12112_16_gram501_right_eq box12112_16_gram502_checked box12112_16_gram509_checked

def box12112_16_gram497 : Tree 12 := .split 0 0x0 2 8 (-137666693116436) box12112_16_gram498 box12112_16_gram501
theorem box12112_16_gram497_checked : box12112_16_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram496_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram497_run box12112_16_gram497_left_eq box12112_16_gram497_right_eq box12112_16_gram498_checked box12112_16_gram501_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
