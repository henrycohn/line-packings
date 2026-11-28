module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram546_left.bind (run row12112Orientation.signs 2 0x50636032))).map Grid.toRows)
private def box12112_18_gram547_run0 : Option (Grid 12) := box12112_18_gram547_run0Rows.map Grid.ofRows
private theorem box12112_18_gram547_run0_eq : (box12112_18_gram546_left.bind (run row12112Orientation.signs 2 0x50636032)) = box12112_18_gram547_run0 := by decide +kernel

private theorem box12112_18_gram547_run : box12112_18_gram546_left.bind (run row12112Orientation.signs 2 0x50636032) = box12112_18_gram547_run0 :=
  box12112_18_gram547_run0_eq

private def box12112_18_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram547_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram547_left : Option (Grid 12) := box12112_18_gram547_leftRows.map Grid.ofRows
private theorem box12112_18_gram547_left_eq : splitChild? row12112Orientation.signs box12112_18_gram547_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram547_left := by decide +kernel

private def box12112_18_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram547_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram547_right : Option (Grid 12) := box12112_18_gram547_rightRows.map Grid.ofRows
private theorem box12112_18_gram547_right_eq : splitChild? row12112Orientation.signs box12112_18_gram547_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram547_right := by decide +kernel

private def box12112_18_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram547_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_18_gram548_run0 : Option (Grid 12) := box12112_18_gram548_run0Rows.map Grid.ofRows
private theorem box12112_18_gram548_run0_eq : (box12112_18_gram547_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_18_gram548_run0 := by decide +kernel

private theorem box12112_18_gram548_run : box12112_18_gram547_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_18_gram548_run0 :=
  box12112_18_gram548_run0_eq

private def box12112_18_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram548_run0 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram548_left : Option (Grid 12) := box12112_18_gram548_leftRows.map Grid.ofRows
private theorem box12112_18_gram548_left_eq : splitChild? row12112Orientation.signs box12112_18_gram548_run0 0 0 2 3 (64156054037244) false = box12112_18_gram548_left := by decide +kernel

private def box12112_18_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram548_run0 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram548_right : Option (Grid 12) := box12112_18_gram548_rightRows.map Grid.ofRows
private theorem box12112_18_gram548_right_eq : splitChild? row12112Orientation.signs box12112_18_gram548_run0 0 0 2 3 (64156054037244) true = box12112_18_gram548_right := by decide +kernel

private def box12112_18_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram548_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b172b1327132b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130))).map Grid.toRows)
private def box12112_18_gram549_run0 : Option (Grid 12) := box12112_18_gram549_run0Rows.map Grid.ofRows
private theorem box12112_18_gram549_run0_eq : (box12112_18_gram548_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b172b1327132b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130)) = box12112_18_gram549_run0 := by decide +kernel

private def box12112_18_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram549_run0.bind (run row12112Orientation.signs 13 0xa1b2b1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321))).map Grid.toRows)
private def box12112_18_gram549_run32 : Option (Grid 12) := box12112_18_gram549_run32Rows.map Grid.ofRows
private theorem box12112_18_gram549_run32_eq : (box12112_18_gram549_run0.bind (run row12112Orientation.signs 13 0xa1b2b1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321)) = box12112_18_gram549_run32 := by decide +kernel

private theorem box12112_18_gram549_run : box12112_18_gram548_left.bind (run row12112Orientation.signs 45 0xa1b2b1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b172b1327132b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130) = box12112_18_gram549_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xa1b2b1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b172b1327132b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130 box12112_18_gram549_run0_eq (box12112_18_gram549_run32_eq)

def box12112_18_gram549 : Tree 12 := .close 45 0xa1b2b1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372b172b1327132b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130
private theorem box12112_18_gram549_checked : box12112_18_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram548_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram549_run (by decide +kernel)

private def box12112_18_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram548_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130))).map Grid.toRows)
private def box12112_18_gram550_run0 : Option (Grid 12) := box12112_18_gram550_run0Rows.map Grid.ofRows
private theorem box12112_18_gram550_run0_eq : (box12112_18_gram548_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130)) = box12112_18_gram550_run0 := by decide +kernel

private theorem box12112_18_gram550_run : box12112_18_gram548_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130) = box12112_18_gram550_run0 :=
  box12112_18_gram550_run0_eq

def box12112_18_gram550 : Tree 12 := .close 8 0x81969183936286328132613292712130
private theorem box12112_18_gram550_checked : box12112_18_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram548_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram550_run (by decide +kernel)

def box12112_18_gram548 : Tree 12 := .split 5 0x72857521728575217283 2 3 (64156054037244) box12112_18_gram549 box12112_18_gram550
private theorem box12112_18_gram548_checked : box12112_18_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram547_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram548_run box12112_18_gram548_left_eq box12112_18_gram548_right_eq box12112_18_gram549_checked box12112_18_gram550_checked

private theorem box12112_18_gram551_run : box12112_18_gram547_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram547_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram547_right

private def box12112_18_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram547_right 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram551_left : Option (Grid 12) := box12112_18_gram551_leftRows.map Grid.ofRows
private theorem box12112_18_gram551_left_eq : splitChild? row12112Orientation.signs box12112_18_gram547_right 0 0 2 3 (64156054037244) false = box12112_18_gram551_left := by decide +kernel

private def box12112_18_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram547_right 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram551_right : Option (Grid 12) := box12112_18_gram551_rightRows.map Grid.ofRows
private theorem box12112_18_gram551_right_eq : splitChild? row12112Orientation.signs box12112_18_gram547_right 0 0 2 3 (64156054037244) true = box12112_18_gram551_right := by decide +kernel

private def box12112_18_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram551_left.bind (run row12112Orientation.signs 11 0x7285752172857283b162865281526532613251322130))).map Grid.toRows)
private def box12112_18_gram552_run0 : Option (Grid 12) := box12112_18_gram552_run0Rows.map Grid.ofRows
private theorem box12112_18_gram552_run0_eq : (box12112_18_gram551_left.bind (run row12112Orientation.signs 11 0x7285752172857283b162865281526532613251322130)) = box12112_18_gram552_run0 := by decide +kernel

private theorem box12112_18_gram552_run : box12112_18_gram551_left.bind (run row12112Orientation.signs 11 0x7285752172857283b162865281526532613251322130) = box12112_18_gram552_run0 :=
  box12112_18_gram552_run0_eq

private def box12112_18_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram552_run0 0 0 3 6 (28664644672305) false).map Grid.toRows)
private def box12112_18_gram552_left : Option (Grid 12) := box12112_18_gram552_leftRows.map Grid.ofRows
private theorem box12112_18_gram552_left_eq : splitChild? row12112Orientation.signs box12112_18_gram552_run0 0 0 3 6 (28664644672305) false = box12112_18_gram552_left := by decide +kernel

private def box12112_18_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram552_run0 0 0 3 6 (28664644672305) true).map Grid.toRows)
private def box12112_18_gram552_right : Option (Grid 12) := box12112_18_gram552_rightRows.map Grid.ofRows
private theorem box12112_18_gram552_right_eq : splitChild? row12112Orientation.signs box12112_18_gram552_run0 0 0 3 6 (28664644672305) true = box12112_18_gram552_right := by decide +kernel

private def box12112_18_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram552_left.bind (run row12112Orientation.signs 2 0xb2636532))).map Grid.toRows)
private def box12112_18_gram553_run0 : Option (Grid 12) := box12112_18_gram553_run0Rows.map Grid.ofRows
private theorem box12112_18_gram553_run0_eq : (box12112_18_gram552_left.bind (run row12112Orientation.signs 2 0xb2636532)) = box12112_18_gram553_run0 := by decide +kernel

private theorem box12112_18_gram553_run : box12112_18_gram552_left.bind (run row12112Orientation.signs 2 0xb2636532) = box12112_18_gram553_run0 :=
  box12112_18_gram553_run0_eq

private def box12112_18_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram553_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram553_left : Option (Grid 12) := box12112_18_gram553_leftRows.map Grid.ofRows
private theorem box12112_18_gram553_left_eq : splitChild? row12112Orientation.signs box12112_18_gram553_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram553_left := by decide +kernel

private def box12112_18_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram553_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram553_right : Option (Grid 12) := box12112_18_gram553_rightRows.map Grid.ofRows
private theorem box12112_18_gram553_right_eq : splitChild? row12112Orientation.signs box12112_18_gram553_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram553_right := by decide +kernel

private def box12112_18_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram553_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293627285b263b37271329271752172859183b263b37293627132927175217285b263b372753271327285752172857283718381528132))).map Grid.toRows)
private def box12112_18_gram554_run0 : Option (Grid 12) := box12112_18_gram554_run0Rows.map Grid.ofRows
private theorem box12112_18_gram554_run0_eq : (box12112_18_gram553_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293627285b263b37271329271752172859183b263b37293627132927175217285b263b372753271327285752172857283718381528132)) = box12112_18_gram554_run0 := by decide +kernel

private def box12112_18_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram554_run0.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194))).map Grid.toRows)
private def box12112_18_gram554_run32 : Option (Grid 12) := box12112_18_gram554_run32Rows.map Grid.ofRows
private theorem box12112_18_gram554_run32_eq : (box12112_18_gram554_run0.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194)) = box12112_18_gram554_run32 := by decide +kernel

private theorem box12112_18_gram554_run : box12112_18_gram553_left.bind (run row12112Orientation.signs 47 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293627285b263b37271329271752172859183b263b37293627132927175217285b263b372753271327285752172857283718381528132) = box12112_18_gram554_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293627285b263b37271329271752172859183b263b37293627132927175217285b263b372753271327285752172857283718381528132 box12112_18_gram554_run0_eq (box12112_18_gram554_run32_eq)

def box12112_18_gram554 : Tree 12 := .close 47 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293627285b263b37271329271752172859183b263b37293627132927175217285b263b372753271327285752172857283718381528132
private theorem box12112_18_gram554_checked : box12112_18_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram553_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram554_run (by decide +kernel)

private def box12112_18_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram553_right.bind (run row12112Orientation.signs 29 0xb196b986b1a586b3b983b873b563b372936251329271b3215386b1a5b563b263b3726532b132b376b276a1947683728353829182518286328132))).map Grid.toRows)
private def box12112_18_gram555_run0 : Option (Grid 12) := box12112_18_gram555_run0Rows.map Grid.ofRows
private theorem box12112_18_gram555_run0_eq : (box12112_18_gram553_right.bind (run row12112Orientation.signs 29 0xb196b986b1a586b3b983b873b563b372936251329271b3215386b1a5b563b263b3726532b132b376b276a1947683728353829182518286328132)) = box12112_18_gram555_run0 := by decide +kernel

private theorem box12112_18_gram555_run : box12112_18_gram553_right.bind (run row12112Orientation.signs 29 0xb196b986b1a586b3b983b873b563b372936251329271b3215386b1a5b563b263b3726532b132b376b276a1947683728353829182518286328132) = box12112_18_gram555_run0 :=
  box12112_18_gram555_run0_eq

def box12112_18_gram555 : Tree 12 := .close 29 0xb196b986b1a586b3b983b873b563b372936251329271b3215386b1a5b563b263b3726532b132b376b276a1947683728353829182518286328132
private theorem box12112_18_gram555_checked : box12112_18_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram553_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram555_run (by decide +kernel)

def box12112_18_gram553 : Tree 12 := .split 2 0xb2636532 2 8 (-126806222895173) box12112_18_gram554 box12112_18_gram555
private theorem box12112_18_gram553_checked : box12112_18_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram552_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram553_run box12112_18_gram553_left_eq box12112_18_gram553_right_eq box12112_18_gram554_checked box12112_18_gram555_checked

private def box12112_18_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram552_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532))).map Grid.toRows)
private def box12112_18_gram556_run0 : Option (Grid 12) := box12112_18_gram556_run0Rows.map Grid.ofRows
private theorem box12112_18_gram556_run0_eq : (box12112_18_gram552_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532)) = box12112_18_gram556_run0 := by decide +kernel

private theorem box12112_18_gram556_run : box12112_18_gram552_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532) = box12112_18_gram556_run0 :=
  box12112_18_gram556_run0_eq

private def box12112_18_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram556_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram556_left : Option (Grid 12) := box12112_18_gram556_leftRows.map Grid.ofRows
private theorem box12112_18_gram556_left_eq : splitChild? row12112Orientation.signs box12112_18_gram556_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram556_left := by decide +kernel

private def box12112_18_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram556_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram556_right : Option (Grid 12) := box12112_18_gram556_rightRows.map Grid.ofRows
private theorem box12112_18_gram556_right_eq : splitChild? row12112Orientation.signs box12112_18_gram556_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram556_right := by decide +kernel

private def box12112_18_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram556_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372b1729362753271329271b321b1a57285a1949183b563b263b372b172936275327132927172857283b263b3728132))).map Grid.toRows)
private def box12112_18_gram557_run0 : Option (Grid 12) := box12112_18_gram557_run0Rows.map Grid.ofRows
private theorem box12112_18_gram557_run0_eq : (box12112_18_gram556_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372b1729362753271329271b321b1a57285a1949183b563b263b372b172936275327132927172857283b263b3728132)) = box12112_18_gram557_run0 := by decide +kernel

private def box12112_18_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram557_run0.bind (run row12112Orientation.signs 17 0xa1b2b1a2a152b132a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b1))).map Grid.toRows)
private def box12112_18_gram557_run32 : Option (Grid 12) := box12112_18_gram557_run32Rows.map Grid.ofRows
private theorem box12112_18_gram557_run32_eq : (box12112_18_gram557_run0.bind (run row12112Orientation.signs 17 0xa1b2b1a2a152b132a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b1)) = box12112_18_gram557_run32 := by decide +kernel

private theorem box12112_18_gram557_run : box12112_18_gram556_left.bind (run row12112Orientation.signs 49 0xa1b2b1a2a152b132a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372b1729362753271329271b321b1a57285a1949183b563b263b372b172936275327132927172857283b263b3728132) = box12112_18_gram557_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xa1b2b1a2a152b132a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372b1729362753271329271b321b1a57285a1949183b563b263b372b172936275327132927172857283b263b3728132 box12112_18_gram557_run0_eq (box12112_18_gram557_run32_eq)

def box12112_18_gram557 : Tree 12 := .close 49 0xa1b2b1a2a152b132a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372b1729362753271329271b321b1a57285a1949183b563b263b372b172936275327132927172857283b263b3728132
private theorem box12112_18_gram557_checked : box12112_18_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram556_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram557_run (by decide +kernel)

private def box12112_18_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram556_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b37271325132a1947283538291828132))).map Grid.toRows)
private def box12112_18_gram558_run0 : Option (Grid 12) := box12112_18_gram558_run0Rows.map Grid.ofRows
private theorem box12112_18_gram558_run0_eq : (box12112_18_gram556_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b37271325132a1947283538291828132)) = box12112_18_gram558_run0 := by decide +kernel

private theorem box12112_18_gram558_run : box12112_18_gram556_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b37271325132a1947283538291828132) = box12112_18_gram558_run0 :=
  box12112_18_gram558_run0_eq

def box12112_18_gram558 : Tree 12 := .close 12 0x21b7b1a5b563b263b37271325132a1947283538291828132
private theorem box12112_18_gram558_checked : box12112_18_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram556_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram558_run (by decide +kernel)

def box12112_18_gram556 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532 2 8 (-126806222895173) box12112_18_gram557 box12112_18_gram558
private theorem box12112_18_gram556_checked : box12112_18_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram552_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram556_run box12112_18_gram556_left_eq box12112_18_gram556_right_eq box12112_18_gram557_checked box12112_18_gram558_checked

def box12112_18_gram552 : Tree 12 := .split 11 0x7285752172857283b162865281526532613251322130 3 6 (28664644672305) box12112_18_gram553 box12112_18_gram556
private theorem box12112_18_gram552_checked : box12112_18_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram551_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram552_run box12112_18_gram552_left_eq box12112_18_gram552_right_eq box12112_18_gram553_checked box12112_18_gram556_checked

private def box12112_18_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram551_right.bind (run row12112Orientation.signs 13 0x72857521728592717521728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_18_gram559_run0 : Option (Grid 12) := box12112_18_gram559_run0Rows.map Grid.ofRows
private theorem box12112_18_gram559_run0_eq : (box12112_18_gram551_right.bind (run row12112Orientation.signs 13 0x72857521728592717521728371834253b1628152813251322130)) = box12112_18_gram559_run0 := by decide +kernel

private theorem box12112_18_gram559_run : box12112_18_gram551_right.bind (run row12112Orientation.signs 13 0x72857521728592717521728371834253b1628152813251322130) = box12112_18_gram559_run0 :=
  box12112_18_gram559_run0_eq

private def box12112_18_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram559_run0 0 0 3 6 (28664644672305) false).map Grid.toRows)
private def box12112_18_gram559_left : Option (Grid 12) := box12112_18_gram559_leftRows.map Grid.ofRows
private theorem box12112_18_gram559_left_eq : splitChild? row12112Orientation.signs box12112_18_gram559_run0 0 0 3 6 (28664644672305) false = box12112_18_gram559_left := by decide +kernel

private def box12112_18_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram559_run0 0 0 3 6 (28664644672305) true).map Grid.toRows)
private def box12112_18_gram559_right : Option (Grid 12) := box12112_18_gram559_rightRows.map Grid.ofRows
private theorem box12112_18_gram559_right_eq : splitChild? row12112Orientation.signs box12112_18_gram559_run0 0 0 3 6 (28664644672305) true = box12112_18_gram559_right := by decide +kernel

private def box12112_18_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram559_left.bind (run row12112Orientation.signs 13 0x8690936292719071706376839183867393629062863261326032))).map Grid.toRows)
private def box12112_18_gram560_run0 : Option (Grid 12) := box12112_18_gram560_run0Rows.map Grid.ofRows
private theorem box12112_18_gram560_run0_eq : (box12112_18_gram559_left.bind (run row12112Orientation.signs 13 0x8690936292719071706376839183867393629062863261326032)) = box12112_18_gram560_run0 := by decide +kernel

private theorem box12112_18_gram560_run : box12112_18_gram559_left.bind (run row12112Orientation.signs 13 0x8690936292719071706376839183867393629062863261326032) = box12112_18_gram560_run0 :=
  box12112_18_gram560_run0_eq

private def box12112_18_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram560_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram560_left : Option (Grid 12) := box12112_18_gram560_leftRows.map Grid.ofRows
private theorem box12112_18_gram560_left_eq : splitChild? row12112Orientation.signs box12112_18_gram560_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram560_left := by decide +kernel

private def box12112_18_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram560_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram560_right : Option (Grid 12) := box12112_18_gram560_rightRows.map Grid.ofRows
private theorem box12112_18_gram560_right_eq : splitChild? row12112Orientation.signs box12112_18_gram560_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram560_right := by decide +kernel

private def box12112_18_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram560_left.bind (run row12112Orientation.signs 18 0x869186416198819681939183869293628491927192867285728391837183815286328132))).map Grid.toRows)
private def box12112_18_gram561_run0 : Option (Grid 12) := box12112_18_gram561_run0Rows.map Grid.ofRows
private theorem box12112_18_gram561_run0_eq : (box12112_18_gram560_left.bind (run row12112Orientation.signs 18 0x869186416198819681939183869293628491927192867285728391837183815286328132)) = box12112_18_gram561_run0 := by decide +kernel

private theorem box12112_18_gram561_run : box12112_18_gram560_left.bind (run row12112Orientation.signs 18 0x869186416198819681939183869293628491927192867285728391837183815286328132) = box12112_18_gram561_run0 :=
  box12112_18_gram561_run0_eq

def box12112_18_gram561 : Tree 12 := .close 18 0x869186416198819681939183869293628491927192867285728391837183815286328132
private theorem box12112_18_gram561_checked : box12112_18_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram560_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram561_run (by decide +kernel)

private def box12112_18_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram560_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391907172859183b2638132))).map Grid.toRows)
private def box12112_18_gram562_run0 : Option (Grid 12) := box12112_18_gram562_run0Rows.map Grid.ofRows
private theorem box12112_18_gram562_run0_eq : (box12112_18_gram560_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391907172859183b2638132)) = box12112_18_gram562_run0 := by decide +kernel

private theorem box12112_18_gram562_run : box12112_18_gram560_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391907172859183b2638132) = box12112_18_gram562_run0 :=
  box12112_18_gram562_run0_eq

private def box12112_18_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram562_run0 0 0 2 3 (70962495233132) false).map Grid.toRows)
private def box12112_18_gram562_left : Option (Grid 12) := box12112_18_gram562_leftRows.map Grid.ofRows
private theorem box12112_18_gram562_left_eq : splitChild? row12112Orientation.signs box12112_18_gram562_run0 0 0 2 3 (70962495233132) false = box12112_18_gram562_left := by decide +kernel

private def box12112_18_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram562_run0 0 0 2 3 (70962495233132) true).map Grid.toRows)
private def box12112_18_gram562_right : Option (Grid 12) := box12112_18_gram562_rightRows.map Grid.ofRows
private theorem box12112_18_gram562_right_eq : splitChild? row12112Orientation.signs box12112_18_gram562_run0 0 0 2 3 (70962495233132) true = box12112_18_gram562_right := by decide +kernel

private def box12112_18_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram562_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1726532713251327283b2635382b3722130))).map Grid.toRows)
private def box12112_18_gram563_run0 : Option (Grid 12) := box12112_18_gram563_run0Rows.map Grid.ofRows
private theorem box12112_18_gram563_run0_eq : (box12112_18_gram562_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1726532713251327283b2635382b3722130)) = box12112_18_gram563_run0 := by decide +kernel

private theorem box12112_18_gram563_run : box12112_18_gram562_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1726532713251327283b2635382b3722130) = box12112_18_gram563_run0 :=
  box12112_18_gram563_run0_eq

def box12112_18_gram563 : Tree 12 := .close 13 0xb1a5a194b563b372b1726532713251327283b2635382b3722130
private theorem box12112_18_gram563_checked : box12112_18_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram562_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram563_run (by decide +kernel)

private def box12112_18_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram562_right.bind (run row12112Orientation.signs 25 0x9164649164818690648081638063849190719031869091837183706393629062815280528632763281326132603250322130))).map Grid.toRows)
private def box12112_18_gram564_run0 : Option (Grid 12) := box12112_18_gram564_run0Rows.map Grid.ofRows
private theorem box12112_18_gram564_run0_eq : (box12112_18_gram562_right.bind (run row12112Orientation.signs 25 0x9164649164818690648081638063849190719031869091837183706393629062815280528632763281326132603250322130)) = box12112_18_gram564_run0 := by decide +kernel

private theorem box12112_18_gram564_run : box12112_18_gram562_right.bind (run row12112Orientation.signs 25 0x9164649164818690648081638063849190719031869091837183706393629062815280528632763281326132603250322130) = box12112_18_gram564_run0 :=
  box12112_18_gram564_run0_eq

def box12112_18_gram564 : Tree 12 := .close 25 0x9164649164818690648081638063849190719031869091837183706393629062815280528632763281326132603250322130
private theorem box12112_18_gram564_checked : box12112_18_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram562_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram564_run (by decide +kernel)

def box12112_18_gram562 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391907172859183b2638132 2 3 (70962495233132) box12112_18_gram563 box12112_18_gram564
private theorem box12112_18_gram562_checked : box12112_18_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram560_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram562_run box12112_18_gram562_left_eq box12112_18_gram562_right_eq box12112_18_gram563_checked box12112_18_gram564_checked

def box12112_18_gram560 : Tree 12 := .split 13 0x8690936292719071706376839183867393629062863261326032 2 8 (-126806222895173) box12112_18_gram561 box12112_18_gram562
private theorem box12112_18_gram560_checked : box12112_18_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram559_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram560_run box12112_18_gram560_left_eq box12112_18_gram560_right_eq box12112_18_gram561_checked box12112_18_gram562_checked

private def box12112_18_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram559_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919362927191838673b2639362906265326032))).map Grid.toRows)
private def box12112_18_gram565_run0 : Option (Grid 12) := box12112_18_gram565_run0Rows.map Grid.ofRows
private theorem box12112_18_gram565_run0_eq : (box12112_18_gram559_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919362927191838673b2639362906265326032)) = box12112_18_gram565_run0 := by decide +kernel

private theorem box12112_18_gram565_run : box12112_18_gram559_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919362927191838673b2639362906265326032) = box12112_18_gram565_run0 :=
  box12112_18_gram565_run0_eq

private def box12112_18_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram565_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram565_left : Option (Grid 12) := box12112_18_gram565_leftRows.map Grid.ofRows
private theorem box12112_18_gram565_left_eq : splitChild? row12112Orientation.signs box12112_18_gram565_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram565_left := by decide +kernel

private def box12112_18_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram565_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram565_right : Option (Grid 12) := box12112_18_gram565_rightRows.map Grid.ofRows
private theorem box12112_18_gram565_right_eq : splitChild? row12112Orientation.signs box12112_18_gram565_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram565_right := by decide +kernel

private def box12112_18_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram565_left.bind (run row12112Orientation.signs 32 0x643242b14251b241b4214321421054ba42969286b1a4b263b453b372b172a152b432a2b14031432186906430421054bab1a5b563b263b372b172b4324391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132))).map Grid.toRows)
private def box12112_18_gram566_run0 : Option (Grid 12) := box12112_18_gram566_run0Rows.map Grid.ofRows
private theorem box12112_18_gram566_run0_eq : (box12112_18_gram565_left.bind (run row12112Orientation.signs 32 0x643242b14251b241b4214321421054ba42969286b1a4b263b453b372b172a152b432a2b14031432186906430421054bab1a5b563b263b372b172b4324391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132)) = box12112_18_gram566_run0 := by decide +kernel

private def box12112_18_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram566_run0.bind (run row12112Orientation.signs 20 0x643242b14251b241b4214321421054ba42969286b1a4b263b453b372b172a152b432a2b140314321))).map Grid.toRows)
private def box12112_18_gram566_run32 : Option (Grid 12) := box12112_18_gram566_run32Rows.map Grid.ofRows
private theorem box12112_18_gram566_run32_eq : (box12112_18_gram566_run0.bind (run row12112Orientation.signs 20 0x643242b14251b241b4214321421054ba42969286b1a4b263b453b372b172a152b432a2b140314321)) = box12112_18_gram566_run32 := by decide +kernel

private theorem box12112_18_gram566_run : box12112_18_gram565_left.bind (run row12112Orientation.signs 52 0x643242b14251b241b4214321421054ba42969286b1a4b263b453b372b172a152b432a2b14031432186906430421054bab1a5b563b263b372b172b4324391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132) = box12112_18_gram566_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x643242b14251b241b4214321421054ba42969286b1a4b263b453b372b172a152b432a2b14031432186906430421054bab1a5b563b263b372b172b4324391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132 box12112_18_gram566_run0_eq (box12112_18_gram566_run32_eq)

def box12112_18_gram566 : Tree 12 := .close 52 0x643242b14251b241b4214321421054ba42969286b1a4b263b453b372b172a152b432a2b14031432186906430421054bab1a5b563b263b372b172b4324391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132
private theorem box12112_18_gram566_checked : box12112_18_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram565_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram566_run (by decide +kernel)

private def box12112_18_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram565_right.bind (run row12112Orientation.signs 12 0xb263b3724031b263b3724391728575219183718381528132))).map Grid.toRows)
private def box12112_18_gram567_run0 : Option (Grid 12) := box12112_18_gram567_run0Rows.map Grid.ofRows
private theorem box12112_18_gram567_run0_eq : (box12112_18_gram565_right.bind (run row12112Orientation.signs 12 0xb263b3724031b263b3724391728575219183718381528132)) = box12112_18_gram567_run0 := by decide +kernel

private theorem box12112_18_gram567_run : box12112_18_gram565_right.bind (run row12112Orientation.signs 12 0xb263b3724031b263b3724391728575219183718381528132) = box12112_18_gram567_run0 :=
  box12112_18_gram567_run0_eq

private def box12112_18_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram567_run0 0 0 2 3 (70962495233132) false).map Grid.toRows)
private def box12112_18_gram567_left : Option (Grid 12) := box12112_18_gram567_leftRows.map Grid.ofRows
private theorem box12112_18_gram567_left_eq : splitChild? row12112Orientation.signs box12112_18_gram567_run0 0 0 2 3 (70962495233132) false = box12112_18_gram567_left := by decide +kernel

private def box12112_18_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram567_run0 0 0 2 3 (70962495233132) true).map Grid.toRows)
private def box12112_18_gram567_right : Option (Grid 12) := box12112_18_gram567_rightRows.map Grid.ofRows
private theorem box12112_18_gram567_right_eq : splitChild? row12112Orientation.signs box12112_18_gram567_run0 0 0 2 3 (70962495233132) true = box12112_18_gram567_right := by decide +kernel

private def box12112_18_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram567_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a194728391837183b563b2635382b372936281526532b13251322130))).map Grid.toRows)
private def box12112_18_gram568_run0 : Option (Grid 12) := box12112_18_gram568_run0Rows.map Grid.ofRows
private theorem box12112_18_gram568_run0_eq : (box12112_18_gram567_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a194728391837183b563b2635382b372936281526532b13251322130)) = box12112_18_gram568_run0 := by decide +kernel

private theorem box12112_18_gram568_run : box12112_18_gram567_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a194728391837183b563b2635382b372936281526532b13251322130) = box12112_18_gram568_run0 :=
  box12112_18_gram568_run0_eq

def box12112_18_gram568 : Tree 12 := .close 18 0xb172713272b1b1a5a194728391837183b563b2635382b372936281526532b13251322130
private theorem box12112_18_gram568_checked : box12112_18_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram567_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram568_run (by decide +kernel)

private def box12112_18_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram567_right.bind (run row12112Orientation.signs 32 0xb164b463b372b172b432649143616451432154bab1a57285b563b2634253b372b4324391546175214210a194728391837183b2634253b3729362653281326132513292712130))).map Grid.toRows)
private def box12112_18_gram569_run0 : Option (Grid 12) := box12112_18_gram569_run0Rows.map Grid.ofRows
private theorem box12112_18_gram569_run0_eq : (box12112_18_gram567_right.bind (run row12112Orientation.signs 32 0xb164b463b372b172b432649143616451432154bab1a57285b563b2634253b372b4324391546175214210a194728391837183b2634253b3729362653281326132513292712130)) = box12112_18_gram569_run0 := by decide +kernel

private def box12112_18_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram569_run0.bind (run row12112Orientation.signs 3 0xb164b463b372))).map Grid.toRows)
private def box12112_18_gram569_run32 : Option (Grid 12) := box12112_18_gram569_run32Rows.map Grid.ofRows
private theorem box12112_18_gram569_run32_eq : (box12112_18_gram569_run0.bind (run row12112Orientation.signs 3 0xb164b463b372)) = box12112_18_gram569_run32 := by decide +kernel

private theorem box12112_18_gram569_run : box12112_18_gram567_right.bind (run row12112Orientation.signs 35 0xb164b463b372b172b432649143616451432154bab1a57285b563b2634253b372b4324391546175214210a194728391837183b2634253b3729362653281326132513292712130) = box12112_18_gram569_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb164b463b372b172b432649143616451432154bab1a57285b563b2634253b372b4324391546175214210a194728391837183b2634253b3729362653281326132513292712130 box12112_18_gram569_run0_eq (box12112_18_gram569_run32_eq)

def box12112_18_gram569 : Tree 12 := .close 35 0xb164b463b372b172b432649143616451432154bab1a57285b563b2634253b372b4324391546175214210a194728391837183b2634253b3729362653281326132513292712130
private theorem box12112_18_gram569_checked : box12112_18_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram567_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram569_run (by decide +kernel)

def box12112_18_gram567 : Tree 12 := .split 12 0xb263b3724031b263b3724391728575219183718381528132 2 3 (70962495233132) box12112_18_gram568 box12112_18_gram569
private theorem box12112_18_gram567_checked : box12112_18_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram565_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram567_run box12112_18_gram567_left_eq box12112_18_gram567_right_eq box12112_18_gram568_checked box12112_18_gram569_checked

def box12112_18_gram565 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919362927191838673b2639362906265326032 2 8 (-126806222895173) box12112_18_gram566 box12112_18_gram567
private theorem box12112_18_gram565_checked : box12112_18_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram559_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram565_run box12112_18_gram565_left_eq box12112_18_gram565_right_eq box12112_18_gram566_checked box12112_18_gram567_checked

def box12112_18_gram559 : Tree 12 := .split 13 0x72857521728592717521728371834253b1628152813251322130 3 6 (28664644672305) box12112_18_gram560 box12112_18_gram565
private theorem box12112_18_gram559_checked : box12112_18_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram551_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram559_run box12112_18_gram559_left_eq box12112_18_gram559_right_eq box12112_18_gram560_checked box12112_18_gram565_checked

def box12112_18_gram551 : Tree 12 := .split 0 0x0 2 3 (64156054037244) box12112_18_gram552 box12112_18_gram559
private theorem box12112_18_gram551_checked : box12112_18_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram547_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram551_run box12112_18_gram551_left_eq box12112_18_gram551_right_eq box12112_18_gram552_checked box12112_18_gram559_checked

def box12112_18_gram547 : Tree 12 := .split 2 0x50636032 2 8 (-138304980232202) box12112_18_gram548 box12112_18_gram551
theorem box12112_18_gram547_checked : box12112_18_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram546_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram547_run box12112_18_gram547_left_eq box12112_18_gram547_right_eq box12112_18_gram548_checked box12112_18_gram551_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
