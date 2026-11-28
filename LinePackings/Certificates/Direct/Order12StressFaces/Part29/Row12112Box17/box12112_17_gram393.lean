module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram361_right.bind (run row12112Orientation.signs 3 0x512050636532))).map Grid.toRows)
private def box12112_17_gram393_run0 : Option (Grid 12) := box12112_17_gram393_run0Rows.map Grid.ofRows
private theorem box12112_17_gram393_run0_eq : (box12112_17_gram361_right.bind (run row12112Orientation.signs 3 0x512050636532)) = box12112_17_gram393_run0 := by decide +kernel

private theorem box12112_17_gram393_run : box12112_17_gram361_right.bind (run row12112Orientation.signs 3 0x512050636532) = box12112_17_gram393_run0 :=
  box12112_17_gram393_run0_eq

private def box12112_17_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram393_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram393_left : Option (Grid 12) := box12112_17_gram393_leftRows.map Grid.ofRows
private theorem box12112_17_gram393_left_eq : splitChild? row12112Orientation.signs box12112_17_gram393_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram393_left := by decide +kernel

private def box12112_17_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram393_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram393_right : Option (Grid 12) := box12112_17_gram393_rightRows.map Grid.ofRows
private theorem box12112_17_gram393_right_eq : splitChild? row12112Orientation.signs box12112_17_gram393_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram393_right := by decide +kernel

private theorem box12112_17_gram394_run : box12112_17_gram393_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram393_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram393_left

private def box12112_17_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram393_left 0 0 2 3 (71331312363068) false).map Grid.toRows)
private def box12112_17_gram394_left : Option (Grid 12) := box12112_17_gram394_leftRows.map Grid.ofRows
private theorem box12112_17_gram394_left_eq : splitChild? row12112Orientation.signs box12112_17_gram393_left 0 0 2 3 (71331312363068) false = box12112_17_gram394_left := by decide +kernel

private def box12112_17_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram393_left 0 0 2 3 (71331312363068) true).map Grid.toRows)
private def box12112_17_gram394_right : Option (Grid 12) := box12112_17_gram394_rightRows.map Grid.ofRows
private theorem box12112_17_gram394_right_eq : splitChild? row12112Orientation.signs box12112_17_gram393_left 0 0 2 3 (71331312363068) true = box12112_17_gram394_right := by decide +kernel

private def box12112_17_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram394_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b27676837283726386327683b16286528152653251322130))).map Grid.toRows)
private def box12112_17_gram395_run0 : Option (Grid 12) := box12112_17_gram395_run0Rows.map Grid.ofRows
private theorem box12112_17_gram395_run0_eq : (box12112_17_gram394_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b27676837283726386327683b16286528152653251322130)) = box12112_17_gram395_run0 := by decide +kernel

private theorem box12112_17_gram395_run : box12112_17_gram394_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b27676837283726386327683b16286528152653251322130) = box12112_17_gram395_run0 :=
  box12112_17_gram395_run0_eq

private def box12112_17_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram395_run0 0 0 3 6 (4418503317507) false).map Grid.toRows)
private def box12112_17_gram395_left : Option (Grid 12) := box12112_17_gram395_leftRows.map Grid.ofRows
private theorem box12112_17_gram395_left_eq : splitChild? row12112Orientation.signs box12112_17_gram395_run0 0 0 3 6 (4418503317507) false = box12112_17_gram395_left := by decide +kernel

private def box12112_17_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram395_run0 0 0 3 6 (4418503317507) true).map Grid.toRows)
private def box12112_17_gram395_right : Option (Grid 12) := box12112_17_gram395_rightRows.map Grid.ofRows
private theorem box12112_17_gram395_right_eq : splitChild? row12112Orientation.signs box12112_17_gram395_run0 0 0 3 6 (4418503317507) true = box12112_17_gram395_right := by decide +kernel

private def box12112_17_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram395_left.bind (run row12112Orientation.signs 32 0xa2b85386a8b5b8738673b563b2637263b372a152b83265325386a28576b38673b2637263b372653251325386a8b576b3b8738673b563b2637263b3726532538676b3b2637263b3726532538676b3b2637263b37276b3b263b372))).map Grid.toRows)
private def box12112_17_gram396_run0 : Option (Grid 12) := box12112_17_gram396_run0Rows.map Grid.ofRows
private theorem box12112_17_gram396_run0_eq : (box12112_17_gram395_left.bind (run row12112Orientation.signs 32 0xa2b85386a8b5b8738673b563b2637263b372a152b83265325386a28576b38673b2637263b372653251325386a8b576b3b8738673b563b2637263b3726532538676b3b2637263b3726532538676b3b2637263b37276b3b263b372)) = box12112_17_gram396_run0 := by decide +kernel

private def box12112_17_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram396_run0.bind (run row12112Orientation.signs 13 0xa2b85386a8b5b8738673b563b2637263b372a152b83265325386))).map Grid.toRows)
private def box12112_17_gram396_run32 : Option (Grid 12) := box12112_17_gram396_run32Rows.map Grid.ofRows
private theorem box12112_17_gram396_run32_eq : (box12112_17_gram396_run0.bind (run row12112Orientation.signs 13 0xa2b85386a8b5b8738673b563b2637263b372a152b83265325386)) = box12112_17_gram396_run32 := by decide +kernel

private theorem box12112_17_gram396_run : box12112_17_gram395_left.bind (run row12112Orientation.signs 45 0xa2b85386a8b5b8738673b563b2637263b372a152b83265325386a28576b38673b2637263b372653251325386a8b576b3b8738673b563b2637263b3726532538676b3b2637263b3726532538676b3b2637263b37276b3b263b372) = box12112_17_gram396_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xa2b85386a8b5b8738673b563b2637263b372a152b83265325386a28576b38673b2637263b372653251325386a8b576b3b8738673b563b2637263b3726532538676b3b2637263b3726532538676b3b2637263b37276b3b263b372 box12112_17_gram396_run0_eq (box12112_17_gram396_run32_eq)

private def box12112_17_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram396_run32 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram396_left : Option (Grid 12) := box12112_17_gram396_leftRows.map Grid.ofRows
private theorem box12112_17_gram396_left_eq : splitChild? row12112Orientation.signs box12112_17_gram396_run32 0 0 2 8 (-103422215487223) false = box12112_17_gram396_left := by decide +kernel

private def box12112_17_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram396_run32 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram396_right : Option (Grid 12) := box12112_17_gram396_rightRows.map Grid.ofRows
private theorem box12112_17_gram396_right_eq : splitChild? row12112Orientation.signs box12112_17_gram396_run32 0 0 2 8 (-103422215487223) true = box12112_17_gram396_right := by decide +kernel

private def box12112_17_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram396_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538291825182b372a1526532b13281325132a251))).map Grid.toRows)
private def box12112_17_gram397_run0 : Option (Grid 12) := box12112_17_gram397_run0Rows.map Grid.ofRows
private theorem box12112_17_gram397_run0_eq : (box12112_17_gram396_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538291825182b372a1526532b13281325132a251)) = box12112_17_gram397_run0 := by decide +kernel

private theorem box12112_17_gram397_run : box12112_17_gram396_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538291825182b372a1526532b13281325132a251) = box12112_17_gram397_run0 :=
  box12112_17_gram397_run0_eq

def box12112_17_gram397 : Tree 12 := .close 14 0x51bab1a5a194b563538291825182b372a1526532b13281325132a251
private theorem box12112_17_gram397_checked : box12112_17_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram396_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram397_run (by decide +kernel)

private def box12112_17_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram396_right.bind (run row12112Orientation.signs 9 0x21b7b1a5a194728391825182b13281327132))).map Grid.toRows)
private def box12112_17_gram398_run0 : Option (Grid 12) := box12112_17_gram398_run0Rows.map Grid.ofRows
private theorem box12112_17_gram398_run0_eq : (box12112_17_gram396_right.bind (run row12112Orientation.signs 9 0x21b7b1a5a194728391825182b13281327132)) = box12112_17_gram398_run0 := by decide +kernel

private theorem box12112_17_gram398_run : box12112_17_gram396_right.bind (run row12112Orientation.signs 9 0x21b7b1a5a194728391825182b13281327132) = box12112_17_gram398_run0 :=
  box12112_17_gram398_run0_eq

def box12112_17_gram398 : Tree 12 := .close 9 0x21b7b1a5a194728391825182b13281327132
private theorem box12112_17_gram398_checked : box12112_17_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram396_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram398_run (by decide +kernel)

def box12112_17_gram396 : Tree 12 := .split 45 0xa2b85386a8b5b8738673b563b2637263b372a152b83265325386a28576b38673b2637263b372653251325386a8b576b3b8738673b563b2637263b3726532538676b3b2637263b3726532538676b3b2637263b37276b3b263b372 2 8 (-103422215487223) box12112_17_gram397 box12112_17_gram398
private theorem box12112_17_gram396_checked : box12112_17_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram395_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram396_run box12112_17_gram396_left_eq box12112_17_gram396_right_eq box12112_17_gram397_checked box12112_17_gram398_checked

private def box12112_17_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram395_right.bind (run row12112Orientation.signs 31 0xb1a5a154546154ba51bab1a5b563b372a1526532b1325132a2b8b3875386a8b5b873b863b563b26372636532b387538676b3b873b863b372863265326132))).map Grid.toRows)
private def box12112_17_gram399_run0 : Option (Grid 12) := box12112_17_gram399_run0Rows.map Grid.ofRows
private theorem box12112_17_gram399_run0_eq : (box12112_17_gram395_right.bind (run row12112Orientation.signs 31 0xb1a5a154546154ba51bab1a5b563b372a1526532b1325132a2b8b3875386a8b5b873b863b563b26372636532b387538676b3b873b863b372863265326132)) = box12112_17_gram399_run0 := by decide +kernel

private theorem box12112_17_gram399_run : box12112_17_gram395_right.bind (run row12112Orientation.signs 31 0xb1a5a154546154ba51bab1a5b563b372a1526532b1325132a2b8b3875386a8b5b873b863b563b26372636532b387538676b3b873b863b372863265326132) = box12112_17_gram399_run0 :=
  box12112_17_gram399_run0_eq

def box12112_17_gram399 : Tree 12 := .close 31 0xb1a5a154546154ba51bab1a5b563b372a1526532b1325132a2b8b3875386a8b5b873b863b563b26372636532b387538676b3b873b863b372863265326132
private theorem box12112_17_gram399_checked : box12112_17_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram399_run (by decide +kernel)

def box12112_17_gram395 : Tree 12 := .split 16 0xb263b372b263b372b27676837283726386327683b16286528152653251322130 3 6 (4418503317507) box12112_17_gram396 box12112_17_gram399
private theorem box12112_17_gram395_checked : box12112_17_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram394_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram395_run box12112_17_gram395_left_eq box12112_17_gram395_right_eq box12112_17_gram396_checked box12112_17_gram399_checked

private def box12112_17_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram394_right.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_17_gram400_run0 : Option (Grid 12) := box12112_17_gram400_run0Rows.map Grid.ofRows
private theorem box12112_17_gram400_run0_eq : (box12112_17_gram394_right.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_17_gram400_run0 := by decide +kernel

private theorem box12112_17_gram400_run : box12112_17_gram394_right.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_17_gram400_run0 :=
  box12112_17_gram400_run0_eq

private def box12112_17_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram400_run0 0 0 3 6 (4418503317507) false).map Grid.toRows)
private def box12112_17_gram400_left : Option (Grid 12) := box12112_17_gram400_leftRows.map Grid.ofRows
private theorem box12112_17_gram400_left_eq : splitChild? row12112Orientation.signs box12112_17_gram400_run0 0 0 3 6 (4418503317507) false = box12112_17_gram400_left := by decide +kernel

private def box12112_17_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram400_run0 0 0 3 6 (4418503317507) true).map Grid.toRows)
private def box12112_17_gram400_right : Option (Grid 12) := box12112_17_gram400_rightRows.map Grid.ofRows
private theorem box12112_17_gram400_right_eq : splitChild? row12112Orientation.signs box12112_17_gram400_run0 0 0 3 6 (4418503317507) true = box12112_17_gram400_right := by decide +kernel

private def box12112_17_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram400_left.bind (run row12112Orientation.signs 6 0x72639362b162906261326032))).map Grid.toRows)
private def box12112_17_gram401_run0 : Option (Grid 12) := box12112_17_gram401_run0Rows.map Grid.ofRows
private theorem box12112_17_gram401_run0_eq : (box12112_17_gram400_left.bind (run row12112Orientation.signs 6 0x72639362b162906261326032)) = box12112_17_gram401_run0 := by decide +kernel

private theorem box12112_17_gram401_run : box12112_17_gram400_left.bind (run row12112Orientation.signs 6 0x72639362b162906261326032) = box12112_17_gram401_run0 :=
  box12112_17_gram401_run0_eq

private def box12112_17_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram401_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram401_left : Option (Grid 12) := box12112_17_gram401_leftRows.map Grid.ofRows
private theorem box12112_17_gram401_left_eq : splitChild? row12112Orientation.signs box12112_17_gram401_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram401_left := by decide +kernel

private def box12112_17_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram401_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram401_right : Option (Grid 12) := box12112_17_gram401_rightRows.map Grid.ofRows
private theorem box12112_17_gram401_right_eq : splitChild? row12112Orientation.signs box12112_17_gram401_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram401_right := by decide +kernel

private def box12112_17_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram401_left.bind (run row12112Orientation.signs 21 0xb387b860b063b387b860b063b387b860b063b387b860b063b387b860b063907170637683918386328132))).map Grid.toRows)
private def box12112_17_gram402_run0 : Option (Grid 12) := box12112_17_gram402_run0Rows.map Grid.ofRows
private theorem box12112_17_gram402_run0_eq : (box12112_17_gram401_left.bind (run row12112Orientation.signs 21 0xb387b860b063b387b860b063b387b860b063b387b860b063b387b860b063907170637683918386328132)) = box12112_17_gram402_run0 := by decide +kernel

private theorem box12112_17_gram402_run : box12112_17_gram401_left.bind (run row12112Orientation.signs 21 0xb387b860b063b387b860b063b387b860b063b387b860b063b387b860b063907170637683918386328132) = box12112_17_gram402_run0 :=
  box12112_17_gram402_run0_eq

private def box12112_17_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram402_run0 0 0 2 3 (79424201392298) false).map Grid.toRows)
private def box12112_17_gram402_left : Option (Grid 12) := box12112_17_gram402_leftRows.map Grid.ofRows
private theorem box12112_17_gram402_left_eq : splitChild? row12112Orientation.signs box12112_17_gram402_run0 0 0 2 3 (79424201392298) false = box12112_17_gram402_left := by decide +kernel

private def box12112_17_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram402_run0 0 0 2 3 (79424201392298) true).map Grid.toRows)
private def box12112_17_gram402_right : Option (Grid 12) := box12112_17_gram402_rightRows.map Grid.ofRows
private theorem box12112_17_gram402_right_eq : splitChild? row12112Orientation.signs box12112_17_gram402_run0 0 0 2 3 (79424201392298) true = box12112_17_gram402_right := by decide +kernel

private def box12112_17_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram402_left.bind (run row12112Orientation.signs 29 0xb273b263b372b362b271b1a5a194b563b263a9825182b372b1726532813271329271a251a194728391837183b263538293628152813251322130))).map Grid.toRows)
private def box12112_17_gram403_run0 : Option (Grid 12) := box12112_17_gram403_run0Rows.map Grid.ofRows
private theorem box12112_17_gram403_run0_eq : (box12112_17_gram402_left.bind (run row12112Orientation.signs 29 0xb273b263b372b362b271b1a5a194b563b263a9825182b372b1726532813271329271a251a194728391837183b263538293628152813251322130)) = box12112_17_gram403_run0 := by decide +kernel

private theorem box12112_17_gram403_run : box12112_17_gram402_left.bind (run row12112Orientation.signs 29 0xb273b263b372b362b271b1a5a194b563b263a9825182b372b1726532813271329271a251a194728391837183b263538293628152813251322130) = box12112_17_gram403_run0 :=
  box12112_17_gram403_run0_eq

def box12112_17_gram403 : Tree 12 := .close 29 0xb273b263b372b362b271b1a5a194b563b263a9825182b372b1726532813271329271a251a194728391837183b263538293628152813251322130
private theorem box12112_17_gram403_checked : box12112_17_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram402_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram403_run (by decide +kernel)

private def box12112_17_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram402_right.bind (run row12112Orientation.signs 14 0x82969286927186907283918371838652815286328132513260322130))).map Grid.toRows)
private def box12112_17_gram404_run0 : Option (Grid 12) := box12112_17_gram404_run0Rows.map Grid.ofRows
private theorem box12112_17_gram404_run0_eq : (box12112_17_gram402_right.bind (run row12112Orientation.signs 14 0x82969286927186907283918371838652815286328132513260322130)) = box12112_17_gram404_run0 := by decide +kernel

private theorem box12112_17_gram404_run : box12112_17_gram402_right.bind (run row12112Orientation.signs 14 0x82969286927186907283918371838652815286328132513260322130) = box12112_17_gram404_run0 :=
  box12112_17_gram404_run0_eq

def box12112_17_gram404 : Tree 12 := .close 14 0x82969286927186907283918371838652815286328132513260322130
private theorem box12112_17_gram404_checked : box12112_17_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram402_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram404_run (by decide +kernel)

def box12112_17_gram402 : Tree 12 := .split 21 0xb387b860b063b387b860b063b387b860b063b387b860b063b387b860b063907170637683918386328132 2 3 (79424201392298) box12112_17_gram403 box12112_17_gram404
private theorem box12112_17_gram402_checked : box12112_17_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram402_run box12112_17_gram402_left_eq box12112_17_gram402_right_eq box12112_17_gram403_checked box12112_17_gram404_checked

private def box12112_17_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram401_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26372838652))).map Grid.toRows)
private def box12112_17_gram405_run0 : Option (Grid 12) := box12112_17_gram405_run0Rows.map Grid.ofRows
private theorem box12112_17_gram405_run0_eq : (box12112_17_gram401_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26372838652)) = box12112_17_gram405_run0 := by decide +kernel

private theorem box12112_17_gram405_run : box12112_17_gram401_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26372838652) = box12112_17_gram405_run0 :=
  box12112_17_gram405_run0_eq

private def box12112_17_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram405_run0 0 0 2 3 (79424201392298) false).map Grid.toRows)
private def box12112_17_gram405_left : Option (Grid 12) := box12112_17_gram405_leftRows.map Grid.ofRows
private theorem box12112_17_gram405_left_eq : splitChild? row12112Orientation.signs box12112_17_gram405_run0 0 0 2 3 (79424201392298) false = box12112_17_gram405_left := by decide +kernel

private def box12112_17_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram405_run0 0 0 2 3 (79424201392298) true).map Grid.toRows)
private def box12112_17_gram405_right : Option (Grid 12) := box12112_17_gram405_rightRows.map Grid.ofRows
private theorem box12112_17_gram405_right_eq : splitChild? row12112Orientation.signs box12112_17_gram405_run0 0 0 2 3 (79424201392298) true = box12112_17_gram405_right := by decide +kernel

private def box12112_17_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram405_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286326532813271325132))).map Grid.toRows)
private def box12112_17_gram406_run0 : Option (Grid 12) := box12112_17_gram406_run0Rows.map Grid.ofRows
private theorem box12112_17_gram406_run0_eq : (box12112_17_gram405_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286326532813271325132)) = box12112_17_gram406_run0 := by decide +kernel

private theorem box12112_17_gram406_run : box12112_17_gram405_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286326532813271325132) = box12112_17_gram406_run0 :=
  box12112_17_gram406_run0_eq

def box12112_17_gram406 : Tree 12 := .close 14 0xb1a5a194b5636582538291825182b372b17286326532813271325132
private theorem box12112_17_gram406_checked : box12112_17_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram405_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram406_run (by decide +kernel)

private def box12112_17_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram405_right.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130))).map Grid.toRows)
private def box12112_17_gram407_run0 : Option (Grid 12) := box12112_17_gram407_run0Rows.map Grid.ofRows
private theorem box12112_17_gram407_run0_eq : (box12112_17_gram405_right.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130)) = box12112_17_gram407_run0 := by decide +kernel

private theorem box12112_17_gram407_run : box12112_17_gram405_right.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130) = box12112_17_gram407_run0 :=
  box12112_17_gram407_run0_eq

def box12112_17_gram407 : Tree 12 := .close 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130
private theorem box12112_17_gram407_checked : box12112_17_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram405_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram407_run (by decide +kernel)

def box12112_17_gram405 : Tree 12 := .split 9 0xb263b372b263b372b263b372b26372838652 2 3 (79424201392298) box12112_17_gram406 box12112_17_gram407
private theorem box12112_17_gram405_checked : box12112_17_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram405_run box12112_17_gram405_left_eq box12112_17_gram405_right_eq box12112_17_gram406_checked box12112_17_gram407_checked

def box12112_17_gram401 : Tree 12 := .split 6 0x72639362b162906261326032 2 8 (-103422215487223) box12112_17_gram402 box12112_17_gram405
private theorem box12112_17_gram401_checked : box12112_17_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram400_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram401_run box12112_17_gram401_left_eq box12112_17_gram401_right_eq box12112_17_gram402_checked box12112_17_gram405_checked

private def box12112_17_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram400_right.bind (run row12112Orientation.signs 7 0x9362b16290628652653261326032))).map Grid.toRows)
private def box12112_17_gram408_run0 : Option (Grid 12) := box12112_17_gram408_run0Rows.map Grid.ofRows
private theorem box12112_17_gram408_run0_eq : (box12112_17_gram400_right.bind (run row12112Orientation.signs 7 0x9362b16290628652653261326032)) = box12112_17_gram408_run0 := by decide +kernel

private theorem box12112_17_gram408_run : box12112_17_gram400_right.bind (run row12112Orientation.signs 7 0x9362b16290628652653261326032) = box12112_17_gram408_run0 :=
  box12112_17_gram408_run0_eq

private def box12112_17_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram408_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram408_left : Option (Grid 12) := box12112_17_gram408_leftRows.map Grid.ofRows
private theorem box12112_17_gram408_left_eq : splitChild? row12112Orientation.signs box12112_17_gram408_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram408_left := by decide +kernel

private def box12112_17_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram408_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram408_right : Option (Grid 12) := box12112_17_gram408_rightRows.map Grid.ofRows
private theorem box12112_17_gram408_right_eq : splitChild? row12112Orientation.signs box12112_17_gram408_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram408_right := by decide +kernel

private def box12112_17_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram408_left.bind (run row12112Orientation.signs 10 0x7263768386909071706376837283918386328132))).map Grid.toRows)
private def box12112_17_gram409_run0 : Option (Grid 12) := box12112_17_gram409_run0Rows.map Grid.ofRows
private theorem box12112_17_gram409_run0_eq : (box12112_17_gram408_left.bind (run row12112Orientation.signs 10 0x7263768386909071706376837283918386328132)) = box12112_17_gram409_run0 := by decide +kernel

private theorem box12112_17_gram409_run : box12112_17_gram408_left.bind (run row12112Orientation.signs 10 0x7263768386909071706376837283918386328132) = box12112_17_gram409_run0 :=
  box12112_17_gram409_run0_eq

private def box12112_17_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram409_run0 0 0 2 3 (79424201392298) false).map Grid.toRows)
private def box12112_17_gram409_left : Option (Grid 12) := box12112_17_gram409_leftRows.map Grid.ofRows
private theorem box12112_17_gram409_left_eq : splitChild? row12112Orientation.signs box12112_17_gram409_run0 0 0 2 3 (79424201392298) false = box12112_17_gram409_left := by decide +kernel

private def box12112_17_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram409_run0 0 0 2 3 (79424201392298) true).map Grid.toRows)
private def box12112_17_gram409_right : Option (Grid 12) := box12112_17_gram409_rightRows.map Grid.ofRows
private theorem box12112_17_gram409_right_eq : splitChild? row12112Orientation.signs box12112_17_gram409_run0 0 0 2 3 (79424201392298) true = box12112_17_gram409_right := by decide +kernel

private def box12112_17_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram409_left.bind (run row12112Orientation.signs 20 0xb1a5a1949183b5635182b372b172936281327132b276768372838163658253828632513292712130))).map Grid.toRows)
private def box12112_17_gram410_run0 : Option (Grid 12) := box12112_17_gram410_run0Rows.map Grid.ofRows
private theorem box12112_17_gram410_run0_eq : (box12112_17_gram409_left.bind (run row12112Orientation.signs 20 0xb1a5a1949183b5635182b372b172936281327132b276768372838163658253828632513292712130)) = box12112_17_gram410_run0 := by decide +kernel

private theorem box12112_17_gram410_run : box12112_17_gram409_left.bind (run row12112Orientation.signs 20 0xb1a5a1949183b5635182b372b172936281327132b276768372838163658253828632513292712130) = box12112_17_gram410_run0 :=
  box12112_17_gram410_run0_eq

def box12112_17_gram410 : Tree 12 := .close 20 0xb1a5a1949183b5635182b372b172936281327132b276768372838163658253828632513292712130
private theorem box12112_17_gram410_checked : box12112_17_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram409_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram410_run (by decide +kernel)

private def box12112_17_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram409_right.bind (run row12112Orientation.signs 30 0x619464838491432186909183816393629062439192719071869042109286728391837183706342539362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_17_gram411_run0 : Option (Grid 12) := box12112_17_gram411_run0Rows.map Grid.ofRows
private theorem box12112_17_gram411_run0_eq : (box12112_17_gram409_right.bind (run row12112Orientation.signs 30 0x619464838491432186909183816393629062439192719071869042109286728391837183706342539362906281528632813261325132603292712130)) = box12112_17_gram411_run0 := by decide +kernel

private theorem box12112_17_gram411_run : box12112_17_gram409_right.bind (run row12112Orientation.signs 30 0x619464838491432186909183816393629062439192719071869042109286728391837183706342539362906281528632813261325132603292712130) = box12112_17_gram411_run0 :=
  box12112_17_gram411_run0_eq

def box12112_17_gram411 : Tree 12 := .close 30 0x619464838491432186909183816393629062439192719071869042109286728391837183706342539362906281528632813261325132603292712130
private theorem box12112_17_gram411_checked : box12112_17_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram409_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram411_run (by decide +kernel)

def box12112_17_gram409 : Tree 12 := .split 10 0x7263768386909071706376837283918386328132 2 3 (79424201392298) box12112_17_gram410 box12112_17_gram411
private theorem box12112_17_gram409_checked : box12112_17_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram408_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram409_run box12112_17_gram409_left_eq box12112_17_gram409_right_eq box12112_17_gram410_checked box12112_17_gram411_checked

private def box12112_17_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram408_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5b563a182b372b172a8b5b873b863b563b263b372b263b372a251b276a194768372837183726365829182518286328132513281307683538286528032))).map Grid.toRows)
private def box12112_17_gram412_run0 : Option (Grid 12) := box12112_17_gram412_run0Rows.map Grid.ofRows
private theorem box12112_17_gram412_run0_eq : (box12112_17_gram408_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5b563a182b372b172a8b5b873b863b563b263b372b263b372a251b276a194768372837183726365829182518286328132513281307683538286528032)) = box12112_17_gram412_run0 := by decide +kernel

private def box12112_17_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram412_run0.bind (run row12112Orientation.signs 4 0xb1a5a19491838152))).map Grid.toRows)
private def box12112_17_gram412_run32 : Option (Grid 12) := box12112_17_gram412_run32Rows.map Grid.ofRows
private theorem box12112_17_gram412_run32_eq : (box12112_17_gram412_run0.bind (run row12112Orientation.signs 4 0xb1a5a19491838152)) = box12112_17_gram412_run32 := by decide +kernel

private theorem box12112_17_gram412_run : box12112_17_gram408_right.bind (run row12112Orientation.signs 36 0xb1a5a1949183815251bab1a5b563a182b372b172a8b5b873b863b563b263b372b263b372a251b276a194768372837183726365829182518286328132513281307683538286528032) = box12112_17_gram412_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a1949183815251bab1a5b563a182b372b172a8b5b873b863b563b263b372b263b372a251b276a194768372837183726365829182518286328132513281307683538286528032 box12112_17_gram412_run0_eq (box12112_17_gram412_run32_eq)

def box12112_17_gram412 : Tree 12 := .close 36 0xb1a5a1949183815251bab1a5b563a182b372b172a8b5b873b863b563b263b372b263b372a251b276a194768372837183726365829182518286328132513281307683538286528032
private theorem box12112_17_gram412_checked : box12112_17_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram412_run (by decide +kernel)

def box12112_17_gram408 : Tree 12 := .split 7 0x9362b16290628652653261326032 2 8 (-103422215487223) box12112_17_gram409 box12112_17_gram412
private theorem box12112_17_gram408_checked : box12112_17_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram400_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram408_run box12112_17_gram408_left_eq box12112_17_gram408_right_eq box12112_17_gram409_checked box12112_17_gram412_checked

def box12112_17_gram400 : Tree 12 := .split 3 0x927172832130 3 6 (4418503317507) box12112_17_gram401 box12112_17_gram408
private theorem box12112_17_gram400_checked : box12112_17_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram394_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram400_run box12112_17_gram400_left_eq box12112_17_gram400_right_eq box12112_17_gram401_checked box12112_17_gram408_checked

def box12112_17_gram394 : Tree 12 := .split 0 0x0 2 3 (71331312363068) box12112_17_gram395 box12112_17_gram400
private theorem box12112_17_gram394_checked : box12112_17_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram393_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram394_run box12112_17_gram394_left_eq box12112_17_gram394_right_eq box12112_17_gram395_checked box12112_17_gram400_checked

private def box12112_17_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram393_right.bind (run row12112Orientation.signs 3 0x726376838652))).map Grid.toRows)
private def box12112_17_gram413_run0 : Option (Grid 12) := box12112_17_gram413_run0Rows.map Grid.ofRows
private theorem box12112_17_gram413_run0_eq : (box12112_17_gram393_right.bind (run row12112Orientation.signs 3 0x726376838652)) = box12112_17_gram413_run0 := by decide +kernel

private theorem box12112_17_gram413_run : box12112_17_gram393_right.bind (run row12112Orientation.signs 3 0x726376838652) = box12112_17_gram413_run0 :=
  box12112_17_gram413_run0_eq

private def box12112_17_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram413_run0 0 0 2 3 (71331312363068) false).map Grid.toRows)
private def box12112_17_gram413_left : Option (Grid 12) := box12112_17_gram413_leftRows.map Grid.ofRows
private theorem box12112_17_gram413_left_eq : splitChild? row12112Orientation.signs box12112_17_gram413_run0 0 0 2 3 (71331312363068) false = box12112_17_gram413_left := by decide +kernel

private def box12112_17_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram413_run0 0 0 2 3 (71331312363068) true).map Grid.toRows)
private def box12112_17_gram413_right : Option (Grid 12) := box12112_17_gram413_rightRows.map Grid.ofRows
private theorem box12112_17_gram413_right_eq : splitChild? row12112Orientation.signs box12112_17_gram413_run0 0 0 2 3 (71331312363068) true = box12112_17_gram413_right := by decide +kernel

private def box12112_17_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram413_left.bind (run row12112Orientation.signs 9 0x819484618163918261828632813261322130))).map Grid.toRows)
private def box12112_17_gram414_run0 : Option (Grid 12) := box12112_17_gram414_run0Rows.map Grid.ofRows
private theorem box12112_17_gram414_run0_eq : (box12112_17_gram413_left.bind (run row12112Orientation.signs 9 0x819484618163918261828632813261322130)) = box12112_17_gram414_run0 := by decide +kernel

private theorem box12112_17_gram414_run : box12112_17_gram413_left.bind (run row12112Orientation.signs 9 0x819484618163918261828632813261322130) = box12112_17_gram414_run0 :=
  box12112_17_gram414_run0_eq

def box12112_17_gram414 : Tree 12 := .close 9 0x819484618163918261828632813261322130
private theorem box12112_17_gram414_checked : box12112_17_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram413_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram414_run (by decide +kernel)

private def box12112_17_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram413_right.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3727081b2767683728353825182b1628632813251322130))).map Grid.toRows)
private def box12112_17_gram415_run0 : Option (Grid 12) := box12112_17_gram415_run0Rows.map Grid.ofRows
private theorem box12112_17_gram415_run0_eq : (box12112_17_gram413_right.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3727081b2767683728353825182b1628632813251322130)) = box12112_17_gram415_run0 := by decide +kernel

private def box12112_17_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram415_run0.bind (run row12112Orientation.signs 15 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_17_gram415_run32 : Option (Grid 12) := box12112_17_gram415_run32Rows.map Grid.ofRows
private theorem box12112_17_gram415_run32_eq : (box12112_17_gram415_run0.bind (run row12112Orientation.signs 15 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832)) = box12112_17_gram415_run32 := by decide +kernel

private theorem box12112_17_gram415_run : box12112_17_gram413_right.bind (run row12112Orientation.signs 47 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3727081b2767683728353825182b1628632813251322130) = box12112_17_gram415_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3727081b2767683728353825182b1628632813251322130 box12112_17_gram415_run0_eq (box12112_17_gram415_run32_eq)

private def box12112_17_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram415_run32 0 0 3 6 (4418503317507) false).map Grid.toRows)
private def box12112_17_gram415_left : Option (Grid 12) := box12112_17_gram415_leftRows.map Grid.ofRows
private theorem box12112_17_gram415_left_eq : splitChild? row12112Orientation.signs box12112_17_gram415_run32 0 0 3 6 (4418503317507) false = box12112_17_gram415_left := by decide +kernel

private def box12112_17_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram415_run32 0 0 3 6 (4418503317507) true).map Grid.toRows)
private def box12112_17_gram415_right : Option (Grid 12) := box12112_17_gram415_rightRows.map Grid.ofRows
private theorem box12112_17_gram415_right_eq : splitChild? row12112Orientation.signs box12112_17_gram415_run32 0 0 3 6 (4418503317507) true = box12112_17_gram415_right := by decide +kernel

private def box12112_17_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram415_left.bind (run row12112Orientation.signs 31 0x21b7b1a5a194b5639182653271325132817051ba538692868673b56372637063a1526532b132a2b8b3875386a8b586b376b3b873b863b563b26365326032))).map Grid.toRows)
private def box12112_17_gram416_run0 : Option (Grid 12) := box12112_17_gram416_run0Rows.map Grid.ofRows
private theorem box12112_17_gram416_run0_eq : (box12112_17_gram415_left.bind (run row12112Orientation.signs 31 0x21b7b1a5a194b5639182653271325132817051ba538692868673b56372637063a1526532b132a2b8b3875386a8b586b376b3b873b863b563b26365326032)) = box12112_17_gram416_run0 := by decide +kernel

private theorem box12112_17_gram416_run : box12112_17_gram415_left.bind (run row12112Orientation.signs 31 0x21b7b1a5a194b5639182653271325132817051ba538692868673b56372637063a1526532b132a2b8b3875386a8b586b376b3b873b863b563b26365326032) = box12112_17_gram416_run0 :=
  box12112_17_gram416_run0_eq

def box12112_17_gram416 : Tree 12 := .close 31 0x21b7b1a5a194b5639182653271325132817051ba538692868673b56372637063a1526532b132a2b8b3875386a8b586b376b3b873b863b563b26365326032
private theorem box12112_17_gram416_checked : box12112_17_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram416_run (by decide +kernel)

private def box12112_17_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram415_right.bind (run row12112Orientation.signs 6 0x819491828461816386326132))).map Grid.toRows)
private def box12112_17_gram417_run0 : Option (Grid 12) := box12112_17_gram417_run0Rows.map Grid.ofRows
private theorem box12112_17_gram417_run0_eq : (box12112_17_gram415_right.bind (run row12112Orientation.signs 6 0x819491828461816386326132)) = box12112_17_gram417_run0 := by decide +kernel

private theorem box12112_17_gram417_run : box12112_17_gram415_right.bind (run row12112Orientation.signs 6 0x819491828461816386326132) = box12112_17_gram417_run0 :=
  box12112_17_gram417_run0_eq

def box12112_17_gram417 : Tree 12 := .close 6 0x819491828461816386326132
private theorem box12112_17_gram417_checked : box12112_17_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram417_run (by decide +kernel)

def box12112_17_gram415 : Tree 12 := .split 47 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3727081b2767683728353825182b1628632813251322130 3 6 (4418503317507) box12112_17_gram416 box12112_17_gram417
private theorem box12112_17_gram415_checked : box12112_17_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram413_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram415_run box12112_17_gram415_left_eq box12112_17_gram415_right_eq box12112_17_gram416_checked box12112_17_gram417_checked

def box12112_17_gram413 : Tree 12 := .split 3 0x726376838652 2 3 (71331312363068) box12112_17_gram414 box12112_17_gram415
private theorem box12112_17_gram413_checked : box12112_17_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram393_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram413_run box12112_17_gram413_left_eq box12112_17_gram413_right_eq box12112_17_gram414_checked box12112_17_gram415_checked

def box12112_17_gram393 : Tree 12 := .split 3 0x512050636532 2 8 (-91901038730147) box12112_17_gram394 box12112_17_gram413
theorem box12112_17_gram393_checked : box12112_17_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram361_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram393_run box12112_17_gram393_left_eq box12112_17_gram393_right_eq box12112_17_gram394_checked box12112_17_gram413_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
