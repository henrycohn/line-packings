module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_13_gram606_run : box12112_13_gram372_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram372_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram372_right

private def box12112_13_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram372_right 0 0 2 8 (-113489523412053) false).map Grid.toRows)
private def box12112_13_gram606_left : Option (Grid 12) := box12112_13_gram606_leftRows.map Grid.ofRows
private theorem box12112_13_gram606_left_eq : splitChild? row12112Orientation.signs box12112_13_gram372_right 0 0 2 8 (-113489523412053) false = box12112_13_gram606_left := by decide +kernel

private def box12112_13_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram372_right 0 0 2 8 (-113489523412053) true).map Grid.toRows)
private def box12112_13_gram606_right : Option (Grid 12) := box12112_13_gram606_rightRows.map Grid.ofRows
private theorem box12112_13_gram606_right_eq : splitChild? row12112Orientation.signs box12112_13_gram372_right 0 0 2 8 (-113489523412053) true = box12112_13_gram606_right := by decide +kernel

private theorem box12112_13_gram607_run : box12112_13_gram606_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram606_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram606_left

private def box12112_13_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram606_left 0 0 2 3 (77687806306622) false).map Grid.toRows)
private def box12112_13_gram607_left : Option (Grid 12) := box12112_13_gram607_leftRows.map Grid.ofRows
private theorem box12112_13_gram607_left_eq : splitChild? row12112Orientation.signs box12112_13_gram606_left 0 0 2 3 (77687806306622) false = box12112_13_gram607_left := by decide +kernel

private def box12112_13_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram606_left 0 0 2 3 (77687806306622) true).map Grid.toRows)
private def box12112_13_gram607_right : Option (Grid 12) := box12112_13_gram607_rightRows.map Grid.ofRows
private theorem box12112_13_gram607_right_eq : splitChild? row12112Orientation.signs box12112_13_gram606_left 0 0 2 3 (77687806306622) true = box12112_13_gram607_right := by decide +kernel

private def box12112_13_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram607_left.bind (run row12112Orientation.signs 1 0xb362))).map Grid.toRows)
private def box12112_13_gram608_run0 : Option (Grid 12) := box12112_13_gram608_run0Rows.map Grid.ofRows
private theorem box12112_13_gram608_run0_eq : (box12112_13_gram607_left.bind (run row12112Orientation.signs 1 0xb362)) = box12112_13_gram608_run0 := by decide +kernel

private theorem box12112_13_gram608_run : box12112_13_gram607_left.bind (run row12112Orientation.signs 1 0xb362) = box12112_13_gram608_run0 :=
  box12112_13_gram608_run0_eq

private def box12112_13_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram608_run0 0 0 3 6 (158454456292323) false).map Grid.toRows)
private def box12112_13_gram608_left : Option (Grid 12) := box12112_13_gram608_leftRows.map Grid.ofRows
private theorem box12112_13_gram608_left_eq : splitChild? row12112Orientation.signs box12112_13_gram608_run0 0 0 3 6 (158454456292323) false = box12112_13_gram608_left := by decide +kernel

private def box12112_13_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram608_run0 0 0 3 6 (158454456292323) true).map Grid.toRows)
private def box12112_13_gram608_right : Option (Grid 12) := box12112_13_gram608_rightRows.map Grid.ofRows
private theorem box12112_13_gram608_right_eq : splitChild? row12112Orientation.signs box12112_13_gram608_run0 0 0 3 6 (158454456292323) true = box12112_13_gram608_right := by decide +kernel

private def box12112_13_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram608_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263))).map Grid.toRows)
private def box12112_13_gram609_run0 : Option (Grid 12) := box12112_13_gram609_run0Rows.map Grid.ofRows
private theorem box12112_13_gram609_run0_eq : (box12112_13_gram608_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263)) = box12112_13_gram609_run0 := by decide +kernel

private def box12112_13_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram609_run0.bind (run row12112Orientation.signs 26 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_13_gram609_run32 : Option (Grid 12) := box12112_13_gram609_run32Rows.map Grid.ofRows
private theorem box12112_13_gram609_run32_eq : (box12112_13_gram609_run0.bind (run row12112Orientation.signs 26 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_13_gram609_run32 := by decide +kernel

private theorem box12112_13_gram609_run : box12112_13_gram608_left.bind (run row12112Orientation.signs 58 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263) = box12112_13_gram609_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263 box12112_13_gram609_run0_eq (box12112_13_gram609_run32_eq)

private def box12112_13_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram609_run32 0 0 2 8 (-159931728949548) false).map Grid.toRows)
private def box12112_13_gram609_left : Option (Grid 12) := box12112_13_gram609_leftRows.map Grid.ofRows
private theorem box12112_13_gram609_left_eq : splitChild? row12112Orientation.signs box12112_13_gram609_run32 0 0 2 8 (-159931728949548) false = box12112_13_gram609_left := by decide +kernel

private def box12112_13_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram609_run32 0 0 2 8 (-159931728949548) true).map Grid.toRows)
private def box12112_13_gram609_right : Option (Grid 12) := box12112_13_gram609_rightRows.map Grid.ofRows
private theorem box12112_13_gram609_right_eq : splitChild? row12112Orientation.signs box12112_13_gram609_run32 0 0 2 8 (-159931728949548) true = box12112_13_gram609_right := by decide +kernel

private def box12112_13_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram609_left.bind (run row12112Orientation.signs 26 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b63285b873b263b362))).map Grid.toRows)
private def box12112_13_gram610_run0 : Option (Grid 12) := box12112_13_gram610_run0Rows.map Grid.ofRows
private theorem box12112_13_gram610_run0_eq : (box12112_13_gram609_left.bind (run row12112Orientation.signs 26 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b63285b873b263b362)) = box12112_13_gram610_run0 := by decide +kernel

private theorem box12112_13_gram610_run : box12112_13_gram609_left.bind (run row12112Orientation.signs 26 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b63285b873b263b362) = box12112_13_gram610_run0 :=
  box12112_13_gram610_run0_eq

def box12112_13_gram610 : Tree 12 := .close 26 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b63285b873b263b362
private theorem box12112_13_gram610_checked : box12112_13_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram609_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram610_run (by decide +kernel)

private def box12112_13_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram609_right.bind (run row12112Orientation.signs 31 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b2636582b362))).map Grid.toRows)
private def box12112_13_gram611_run0 : Option (Grid 12) := box12112_13_gram611_run0Rows.map Grid.ofRows
private theorem box12112_13_gram611_run0_eq : (box12112_13_gram609_right.bind (run row12112Orientation.signs 31 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b2636582b362)) = box12112_13_gram611_run0 := by decide +kernel

private theorem box12112_13_gram611_run : box12112_13_gram609_right.bind (run row12112Orientation.signs 31 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b2636582b362) = box12112_13_gram611_run0 :=
  box12112_13_gram611_run0_eq

private def box12112_13_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram611_run0 0 0 3 6 (134494717194963) false).map Grid.toRows)
private def box12112_13_gram611_left : Option (Grid 12) := box12112_13_gram611_leftRows.map Grid.ofRows
private theorem box12112_13_gram611_left_eq : splitChild? row12112Orientation.signs box12112_13_gram611_run0 0 0 3 6 (134494717194963) false = box12112_13_gram611_left := by decide +kernel

private def box12112_13_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram611_run0 0 0 3 6 (134494717194963) true).map Grid.toRows)
private def box12112_13_gram611_right : Option (Grid 12) := box12112_13_gram611_rightRows.map Grid.ofRows
private theorem box12112_13_gram611_right_eq : splitChild? row12112Orientation.signs box12112_13_gram611_run0 0 0 3 6 (134494717194963) true = box12112_13_gram611_right := by decide +kernel

private def box12112_13_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram611_left.bind (run row12112Orientation.signs 32 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873b563b263b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653232b6728576b37563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362))).map Grid.toRows)
private def box12112_13_gram612_run0 : Option (Grid 12) := box12112_13_gram612_run0Rows.map Grid.ofRows
private theorem box12112_13_gram612_run0_eq : (box12112_13_gram611_left.bind (run row12112Orientation.signs 32 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873b563b263b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653232b6728576b37563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362)) = box12112_13_gram612_run0 := by decide +kernel

private def box12112_13_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram612_run0.bind (run row12112Orientation.signs 32 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873b563b263b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653232b6728576b37563b263b372b362))).map Grid.toRows)
private def box12112_13_gram612_run32 : Option (Grid 12) := box12112_13_gram612_run32Rows.map Grid.ofRows
private theorem box12112_13_gram612_run32_eq : (box12112_13_gram612_run0.bind (run row12112Orientation.signs 32 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873b563b263b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653232b6728576b37563b263b372b362)) = box12112_13_gram612_run32 := by decide +kernel

private def box12112_13_gram612_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram612_run32.bind (run row12112Orientation.signs 11 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873))).map Grid.toRows)
private def box12112_13_gram612_run64 : Option (Grid 12) := box12112_13_gram612_run64Rows.map Grid.ofRows
private theorem box12112_13_gram612_run64_eq : (box12112_13_gram612_run32.bind (run row12112Orientation.signs 11 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873)) = box12112_13_gram612_run64 := by decide +kernel

private theorem box12112_13_gram612_run : box12112_13_gram611_left.bind (run row12112Orientation.signs 75 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873b563b263b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653232b6728576b37563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362) = box12112_13_gram612_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873b563b263b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653232b6728576b37563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362 box12112_13_gram612_run0_eq (run_from_eq row12112Orientation.signs 32 11 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873b563b263b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653232b6728576b37563b263b372b362 box12112_13_gram612_run32_eq (box12112_13_gram612_run64_eq))

def box12112_13_gram612 : Tree 12 := .close 75 0xb1a2a152a251213051baa2b832b6a8b5a194b583b873b563b263b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653232b6728576b37563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362
private theorem box12112_13_gram612_checked : box12112_13_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram611_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram612_run (by decide +kernel)

private def box12112_13_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram611_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_13_gram613_run0 : Option (Grid 12) := box12112_13_gram613_run0Rows.map Grid.ofRows
private theorem box12112_13_gram613_run0_eq : (box12112_13_gram611_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_13_gram613_run0 := by decide +kernel

private theorem box12112_13_gram613_run : box12112_13_gram611_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_13_gram613_run0 :=
  box12112_13_gram613_run0_eq

def box12112_13_gram613 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_13_gram613_checked : box12112_13_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram611_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram613_run (by decide +kernel)

def box12112_13_gram611 : Tree 12 := .split 31 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b2636582b362 3 6 (134494717194963) box12112_13_gram612 box12112_13_gram613
private theorem box12112_13_gram611_checked : box12112_13_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram609_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram611_run box12112_13_gram611_left_eq box12112_13_gram611_right_eq box12112_13_gram612_checked box12112_13_gram613_checked

def box12112_13_gram609 : Tree 12 := .split 58 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263 2 8 (-159931728949548) box12112_13_gram610 box12112_13_gram611
private theorem box12112_13_gram609_checked : box12112_13_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram608_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram609_run box12112_13_gram609_left_eq box12112_13_gram609_right_eq box12112_13_gram610_checked box12112_13_gram611_checked

private def box12112_13_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram608_right.bind (run row12112Orientation.signs 3 0x806386526583))).map Grid.toRows)
private def box12112_13_gram614_run0 : Option (Grid 12) := box12112_13_gram614_run0Rows.map Grid.ofRows
private theorem box12112_13_gram614_run0_eq : (box12112_13_gram608_right.bind (run row12112Orientation.signs 3 0x806386526583)) = box12112_13_gram614_run0 := by decide +kernel

private theorem box12112_13_gram614_run : box12112_13_gram608_right.bind (run row12112Orientation.signs 3 0x806386526583) = box12112_13_gram614_run0 :=
  box12112_13_gram614_run0_eq

def box12112_13_gram614 : Tree 12 := .close 3 0x806386526583
private theorem box12112_13_gram614_checked : box12112_13_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram608_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram614_run (by decide +kernel)

def box12112_13_gram608 : Tree 12 := .split 1 0xb362 3 6 (158454456292323) box12112_13_gram609 box12112_13_gram614
private theorem box12112_13_gram608_checked : box12112_13_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram607_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram608_run box12112_13_gram608_left_eq box12112_13_gram608_right_eq box12112_13_gram609_checked box12112_13_gram614_checked

private def box12112_13_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram607_right.bind (run row12112Orientation.signs 17 0x21303210658292718231213032107283867381322130321021306120321072302130))).map Grid.toRows)
private def box12112_13_gram615_run0 : Option (Grid 12) := box12112_13_gram615_run0Rows.map Grid.ofRows
private theorem box12112_13_gram615_run0_eq : (box12112_13_gram607_right.bind (run row12112Orientation.signs 17 0x21303210658292718231213032107283867381322130321021306120321072302130)) = box12112_13_gram615_run0 := by decide +kernel

private theorem box12112_13_gram615_run : box12112_13_gram607_right.bind (run row12112Orientation.signs 17 0x21303210658292718231213032107283867381322130321021306120321072302130) = box12112_13_gram615_run0 :=
  box12112_13_gram615_run0_eq

private def box12112_13_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram615_run0 0 0 3 6 (158454456292323) false).map Grid.toRows)
private def box12112_13_gram615_left : Option (Grid 12) := box12112_13_gram615_leftRows.map Grid.ofRows
private theorem box12112_13_gram615_left_eq : splitChild? row12112Orientation.signs box12112_13_gram615_run0 0 0 3 6 (158454456292323) false = box12112_13_gram615_left := by decide +kernel

private def box12112_13_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram615_run0 0 0 3 6 (158454456292323) true).map Grid.toRows)
private def box12112_13_gram615_right : Option (Grid 12) := box12112_13_gram615_rightRows.map Grid.ofRows
private theorem box12112_13_gram615_right_eq : splitChild? row12112Orientation.signs box12112_13_gram615_run0 0 0 3 6 (158454456292323) true = box12112_13_gram615_right := by decide +kernel

private def box12112_13_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram615_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8739582b36292719071b120b263b06370639162906261326032))).map Grid.toRows)
private def box12112_13_gram616_run0 : Option (Grid 12) := box12112_13_gram616_run0Rows.map Grid.ofRows
private theorem box12112_13_gram616_run0_eq : (box12112_13_gram615_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8739582b36292719071b120b263b06370639162906261326032)) = box12112_13_gram616_run0 := by decide +kernel

private def box12112_13_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram616_run0.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b362b387b873b263b362b387))).map Grid.toRows)
private def box12112_13_gram616_run32 : Option (Grid 12) := box12112_13_gram616_run32Rows.map Grid.ofRows
private theorem box12112_13_gram616_run32_eq : (box12112_13_gram616_run0.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b362b387b873b263b362b387)) = box12112_13_gram616_run32 := by decide +kernel

private theorem box12112_13_gram616_run : box12112_13_gram615_left.bind (run row12112Orientation.signs 45 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8739582b36292719071b120b263b06370639162906261326032) = box12112_13_gram616_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8739582b36292719071b120b263b06370639162906261326032 box12112_13_gram616_run0_eq (box12112_13_gram616_run32_eq)

private def box12112_13_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram616_run32 0 0 3 6 (134494717194963) false).map Grid.toRows)
private def box12112_13_gram616_left : Option (Grid 12) := box12112_13_gram616_leftRows.map Grid.ofRows
private theorem box12112_13_gram616_left_eq : splitChild? row12112Orientation.signs box12112_13_gram616_run32 0 0 3 6 (134494717194963) false = box12112_13_gram616_left := by decide +kernel

private def box12112_13_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram616_run32 0 0 3 6 (134494717194963) true).map Grid.toRows)
private def box12112_13_gram616_right : Option (Grid 12) := box12112_13_gram616_rightRows.map Grid.ofRows
private theorem box12112_13_gram616_right_eq : splitChild? row12112Orientation.signs box12112_13_gram616_run32 0 0 3 6 (134494717194963) true = box12112_13_gram616_right := by decide +kernel

private def box12112_13_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram616_left.bind (run row12112Orientation.signs 12 0x403143917521726393625132518676838673516265326132))).map Grid.toRows)
private def box12112_13_gram617_run0 : Option (Grid 12) := box12112_13_gram617_run0Rows.map Grid.ofRows
private theorem box12112_13_gram617_run0_eq : (box12112_13_gram616_left.bind (run row12112Orientation.signs 12 0x403143917521726393625132518676838673516265326132)) = box12112_13_gram617_run0 := by decide +kernel

private theorem box12112_13_gram617_run : box12112_13_gram616_left.bind (run row12112Orientation.signs 12 0x403143917521726393625132518676838673516265326132) = box12112_13_gram617_run0 :=
  box12112_13_gram617_run0_eq

private def box12112_13_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram617_run0 0 0 2 8 (-133094883429633) false).map Grid.toRows)
private def box12112_13_gram617_left : Option (Grid 12) := box12112_13_gram617_leftRows.map Grid.ofRows
private theorem box12112_13_gram617_left_eq : splitChild? row12112Orientation.signs box12112_13_gram617_run0 0 0 2 8 (-133094883429633) false = box12112_13_gram617_left := by decide +kernel

private def box12112_13_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram617_run0 0 0 2 8 (-133094883429633) true).map Grid.toRows)
private def box12112_13_gram617_right : Option (Grid 12) := box12112_13_gram617_rightRows.map Grid.ofRows
private theorem box12112_13_gram617_right_eq : splitChild? row12112Orientation.signs box12112_13_gram617_run0 0 0 2 8 (-133094883429633) true = box12112_13_gram617_right := by decide +kernel

private def box12112_13_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram617_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_13_gram618_run0 : Option (Grid 12) := box12112_13_gram618_run0Rows.map Grid.ofRows
private theorem box12112_13_gram618_run0_eq : (box12112_13_gram617_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_13_gram618_run0 := by decide +kernel

private theorem box12112_13_gram618_run : box12112_13_gram617_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_13_gram618_run0 :=
  box12112_13_gram618_run0_eq

def box12112_13_gram618 : Tree 12 := .close 1 0x8032
private theorem box12112_13_gram618_checked : box12112_13_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram617_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram618_run (by decide +kernel)

private def box12112_13_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram617_right.bind (run row12112Orientation.signs 11 0xb263b372b362b263b372b362b263b372b362b2637285))).map Grid.toRows)
private def box12112_13_gram619_run0 : Option (Grid 12) := box12112_13_gram619_run0Rows.map Grid.ofRows
private theorem box12112_13_gram619_run0_eq : (box12112_13_gram617_right.bind (run row12112Orientation.signs 11 0xb263b372b362b263b372b362b263b372b362b2637285)) = box12112_13_gram619_run0 := by decide +kernel

private theorem box12112_13_gram619_run : box12112_13_gram617_right.bind (run row12112Orientation.signs 11 0xb263b372b362b263b372b362b263b372b362b2637285) = box12112_13_gram619_run0 :=
  box12112_13_gram619_run0_eq

private def box12112_13_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram619_run0 0 0 2 3 (89813561425410) false).map Grid.toRows)
private def box12112_13_gram619_left : Option (Grid 12) := box12112_13_gram619_leftRows.map Grid.ofRows
private theorem box12112_13_gram619_left_eq : splitChild? row12112Orientation.signs box12112_13_gram619_run0 0 0 2 3 (89813561425410) false = box12112_13_gram619_left := by decide +kernel

private def box12112_13_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram619_run0 0 0 2 3 (89813561425410) true).map Grid.toRows)
private def box12112_13_gram619_right : Option (Grid 12) := box12112_13_gram619_rightRows.map Grid.ofRows
private theorem box12112_13_gram619_right_eq : splitChild? row12112Orientation.signs box12112_13_gram619_run0 0 0 2 3 (89813561425410) true = box12112_13_gram619_right := by decide +kernel

private def box12112_13_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram619_left.bind (run row12112Orientation.signs 32 0xb1a2b172a152b1327132a25151baa2b8a8b572b3b583b873b563b263b372b172b362a152a2b8a8b5a19472b3b873b563b263b372b36291626532b13251322130))).map Grid.toRows)
private def box12112_13_gram620_run0 : Option (Grid 12) := box12112_13_gram620_run0Rows.map Grid.ofRows
private theorem box12112_13_gram620_run0_eq : (box12112_13_gram619_left.bind (run row12112Orientation.signs 32 0xb1a2b172a152b1327132a25151baa2b8a8b572b3b583b873b563b263b372b172b362a152a2b8a8b5a19472b3b873b563b263b372b36291626532b13251322130)) = box12112_13_gram620_run0 := by decide +kernel

private theorem box12112_13_gram620_run : box12112_13_gram619_left.bind (run row12112Orientation.signs 32 0xb1a2b172a152b1327132a25151baa2b8a8b572b3b583b873b563b263b372b172b362a152a2b8a8b5a19472b3b873b563b263b372b36291626532b13251322130) = box12112_13_gram620_run0 :=
  box12112_13_gram620_run0_eq

def box12112_13_gram620 : Tree 12 := .close 32 0xb1a2b172a152b1327132a25151baa2b8a8b572b3b583b873b563b263b372b172b362a152a2b8a8b5a19472b3b873b563b263b372b36291626532b13251322130
private theorem box12112_13_gram620_checked : box12112_13_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram619_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram620_run (by decide +kernel)

private def box12112_13_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram619_right.bind (run row12112Orientation.signs 31 0xb1a4b172a152b4325132a2b142514321213042103210b2635182b372b172b362b13281324391425121303210a1947283b2635182b372b362916281322130))).map Grid.toRows)
private def box12112_13_gram621_run0 : Option (Grid 12) := box12112_13_gram621_run0Rows.map Grid.ofRows
private theorem box12112_13_gram621_run0_eq : (box12112_13_gram619_right.bind (run row12112Orientation.signs 31 0xb1a4b172a152b4325132a2b142514321213042103210b2635182b372b172b362b13281324391425121303210a1947283b2635182b372b362916281322130)) = box12112_13_gram621_run0 := by decide +kernel

private theorem box12112_13_gram621_run : box12112_13_gram619_right.bind (run row12112Orientation.signs 31 0xb1a4b172a152b4325132a2b142514321213042103210b2635182b372b172b362b13281324391425121303210a1947283b2635182b372b362916281322130) = box12112_13_gram621_run0 :=
  box12112_13_gram621_run0_eq

def box12112_13_gram621 : Tree 12 := .close 31 0xb1a4b172a152b4325132a2b142514321213042103210b2635182b372b172b362b13281324391425121303210a1947283b2635182b372b362916281322130
private theorem box12112_13_gram621_checked : box12112_13_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram619_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram621_run (by decide +kernel)

def box12112_13_gram619 : Tree 12 := .split 11 0xb263b372b362b263b372b362b263b372b362b2637285 2 3 (89813561425410) box12112_13_gram620 box12112_13_gram621
private theorem box12112_13_gram619_checked : box12112_13_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram617_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram619_run box12112_13_gram619_left_eq box12112_13_gram619_right_eq box12112_13_gram620_checked box12112_13_gram621_checked

def box12112_13_gram617 : Tree 12 := .split 12 0x403143917521726393625132518676838673516265326132 2 8 (-133094883429633) box12112_13_gram618 box12112_13_gram619
private theorem box12112_13_gram617_checked : box12112_13_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram616_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram617_run box12112_13_gram617_left_eq box12112_13_gram617_right_eq box12112_13_gram618_checked box12112_13_gram619_checked

private def box12112_13_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram616_right.bind (run row12112Orientation.signs 32 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172b362b13282314031432121304210b38732b6b5865386b28672b35493b5839583b87386734253b3624391403176216521b38793b65386b2867285b87386737563b362653251324391726182317621b980b38793b6538651867285759376839583b8738673b2638163b063b362936291625162b062906265326132603276216130))).map Grid.toRows)
private def box12112_13_gram622_run0 : Option (Grid 12) := box12112_13_gram622_run0Rows.map Grid.ofRows
private theorem box12112_13_gram622_run0_eq : (box12112_13_gram616_right.bind (run row12112Orientation.signs 32 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172b362b13282314031432121304210b38732b6b5865386b28672b35493b5839583b87386734253b3624391403176216521b38793b65386b2867285b87386737563b362653251324391726182317621b980b38793b6538651867285759376839583b8738673b2638163b063b362936291625162b062906265326132603276216130)) = box12112_13_gram622_run0 := by decide +kernel

private def box12112_13_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram622_run0.bind (run row12112Orientation.signs 32 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172b362b13282314031432121304210b38732b6b5865386b28672b35493b5839583b87386734253b3624391403176216521b38793b65386b2867285b87386737563))).map Grid.toRows)
private def box12112_13_gram622_run32 : Option (Grid 12) := box12112_13_gram622_run32Rows.map Grid.ofRows
private theorem box12112_13_gram622_run32_eq : (box12112_13_gram622_run0.bind (run row12112Orientation.signs 32 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172b362b13282314031432121304210b38732b6b5865386b28672b35493b5839583b87386734253b3624391403176216521b38793b65386b2867285b87386737563)) = box12112_13_gram622_run32 := by decide +kernel

private def box12112_13_gram622_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram622_run32.bind (run row12112Orientation.signs 27 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172))).map Grid.toRows)
private def box12112_13_gram622_run64 : Option (Grid 12) := box12112_13_gram622_run64Rows.map Grid.ofRows
private theorem box12112_13_gram622_run64_eq : (box12112_13_gram622_run32.bind (run row12112Orientation.signs 27 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172)) = box12112_13_gram622_run64 := by decide +kernel

private theorem box12112_13_gram622_run : box12112_13_gram616_right.bind (run row12112Orientation.signs 91 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172b362b13282314031432121304210b38732b6b5865386b28672b35493b5839583b87386734253b3624391403176216521b38793b65386b2867285b87386737563b362653251324391726182317621b980b38793b6538651867285759376839583b8738673b2638163b063b362936291625162b062906265326132603276216130) = box12112_13_gram622_run64 :=
  run_from_eq row12112Orientation.signs 32 59 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172b362b13282314031432121304210b38732b6b5865386b28672b35493b5839583b87386734253b3624391403176216521b38793b65386b2867285b87386737563b362653251324391726182317621b980b38793b6538651867285759376839583b8738673b2638163b063b362936291625162b062906265326132603276216130 box12112_13_gram622_run0_eq (run_from_eq row12112Orientation.signs 32 27 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172b362b13282314031432121304210b38732b6b5865386b28672b35493b5839583b87386734253b3624391403176216521b38793b65386b2867285b87386737563 box12112_13_gram622_run32_eq (box12112_13_gram622_run64_eq))

def box12112_13_gram622 : Tree 12 := .close 91 0xb194917474b242b1b4217421b980b480423021304210321074baa7b832b6a8b5728572b3b5837483b873b263b063b45384534253b172b362b13282314031432121304210b38732b6b5865386b28672b35493b5839583b87386734253b3624391403176216521b38793b65386b2867285b87386737563b362653251324391726182317621b980b38793b6538651867285759376839583b8738673b2638163b063b362936291625162b062906265326132603276216130
private theorem box12112_13_gram622_checked : box12112_13_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram616_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram622_run (by decide +kernel)

def box12112_13_gram616 : Tree 12 := .split 45 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8739582b36292719071b120b263b06370639162906261326032 3 6 (134494717194963) box12112_13_gram617 box12112_13_gram622
private theorem box12112_13_gram616_checked : box12112_13_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram615_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram616_run box12112_13_gram616_left_eq box12112_13_gram616_right_eq box12112_13_gram617_checked box12112_13_gram622_checked

private def box12112_13_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram615_right.bind (run row12112Orientation.signs 6 0x865286328265658365828632))).map Grid.toRows)
private def box12112_13_gram623_run0 : Option (Grid 12) := box12112_13_gram623_run0Rows.map Grid.ofRows
private theorem box12112_13_gram623_run0_eq : (box12112_13_gram615_right.bind (run row12112Orientation.signs 6 0x865286328265658365828632)) = box12112_13_gram623_run0 := by decide +kernel

private theorem box12112_13_gram623_run : box12112_13_gram615_right.bind (run row12112Orientation.signs 6 0x865286328265658365828632) = box12112_13_gram623_run0 :=
  box12112_13_gram623_run0_eq

def box12112_13_gram623 : Tree 12 := .close 6 0x865286328265658365828632
private theorem box12112_13_gram623_checked : box12112_13_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram615_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram623_run (by decide +kernel)

def box12112_13_gram615 : Tree 12 := .split 17 0x21303210658292718231213032107283867381322130321021306120321072302130 3 6 (158454456292323) box12112_13_gram616 box12112_13_gram623
private theorem box12112_13_gram615_checked : box12112_13_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram607_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram615_run box12112_13_gram615_left_eq box12112_13_gram615_right_eq box12112_13_gram616_checked box12112_13_gram623_checked

def box12112_13_gram607 : Tree 12 := .split 0 0x0 2 3 (77687806306622) box12112_13_gram608 box12112_13_gram615
private theorem box12112_13_gram607_checked : box12112_13_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram606_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram607_run box12112_13_gram607_left_eq box12112_13_gram607_right_eq box12112_13_gram608_checked box12112_13_gram615_checked

private theorem box12112_13_gram624_run : box12112_13_gram606_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram606_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram606_right

private def box12112_13_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram606_right 0 0 2 3 (86058053316122) false).map Grid.toRows)
private def box12112_13_gram624_left : Option (Grid 12) := box12112_13_gram624_leftRows.map Grid.ofRows
private theorem box12112_13_gram624_left_eq : splitChild? row12112Orientation.signs box12112_13_gram606_right 0 0 2 3 (86058053316122) false = box12112_13_gram624_left := by decide +kernel

private def box12112_13_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram606_right 0 0 2 3 (86058053316122) true).map Grid.toRows)
private def box12112_13_gram624_right : Option (Grid 12) := box12112_13_gram624_rightRows.map Grid.ofRows
private theorem box12112_13_gram624_right_eq : splitChild? row12112Orientation.signs box12112_13_gram606_right 0 0 2 3 (86058053316122) true = box12112_13_gram624_right := by decide +kernel

private def box12112_13_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram624_left.bind (run row12112Orientation.signs 3 0xb387b873b362))).map Grid.toRows)
private def box12112_13_gram625_run0 : Option (Grid 12) := box12112_13_gram625_run0Rows.map Grid.ofRows
private theorem box12112_13_gram625_run0_eq : (box12112_13_gram624_left.bind (run row12112Orientation.signs 3 0xb387b873b362)) = box12112_13_gram625_run0 := by decide +kernel

private theorem box12112_13_gram625_run : box12112_13_gram624_left.bind (run row12112Orientation.signs 3 0xb387b873b362) = box12112_13_gram625_run0 :=
  box12112_13_gram625_run0_eq

private def box12112_13_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram625_run0 0 0 3 6 (158454456292323) false).map Grid.toRows)
private def box12112_13_gram625_left : Option (Grid 12) := box12112_13_gram625_leftRows.map Grid.ofRows
private theorem box12112_13_gram625_left_eq : splitChild? row12112Orientation.signs box12112_13_gram625_run0 0 0 3 6 (158454456292323) false = box12112_13_gram625_left := by decide +kernel

private def box12112_13_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram625_run0 0 0 3 6 (158454456292323) true).map Grid.toRows)
private def box12112_13_gram625_right : Option (Grid 12) := box12112_13_gram625_rightRows.map Grid.ofRows
private theorem box12112_13_gram625_right_eq : splitChild? row12112Orientation.signs box12112_13_gram625_run0 0 0 3 6 (158454456292323) true = box12112_13_gram625_right := by decide +kernel

private def box12112_13_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram625_left.bind (run row12112Orientation.signs 15 0xb3876032b873b263b362b387b873b263b362b263b387b873b362b2638673))).map Grid.toRows)
private def box12112_13_gram626_run0 : Option (Grid 12) := box12112_13_gram626_run0Rows.map Grid.ofRows
private theorem box12112_13_gram626_run0_eq : (box12112_13_gram625_left.bind (run row12112Orientation.signs 15 0xb3876032b873b263b362b387b873b263b362b263b387b873b362b2638673)) = box12112_13_gram626_run0 := by decide +kernel

private theorem box12112_13_gram626_run : box12112_13_gram625_left.bind (run row12112Orientation.signs 15 0xb3876032b873b263b362b387b873b263b362b263b387b873b362b2638673) = box12112_13_gram626_run0 :=
  box12112_13_gram626_run0_eq

private def box12112_13_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram626_run0 0 0 2 8 (-67047317874558) false).map Grid.toRows)
private def box12112_13_gram626_left : Option (Grid 12) := box12112_13_gram626_leftRows.map Grid.ofRows
private theorem box12112_13_gram626_left_eq : splitChild? row12112Orientation.signs box12112_13_gram626_run0 0 0 2 8 (-67047317874558) false = box12112_13_gram626_left := by decide +kernel

private def box12112_13_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram626_run0 0 0 2 8 (-67047317874558) true).map Grid.toRows)
private def box12112_13_gram626_right : Option (Grid 12) := box12112_13_gram626_rightRows.map Grid.ofRows
private theorem box12112_13_gram626_right_eq : splitChild? row12112Orientation.signs box12112_13_gram626_run0 0 0 2 8 (-67047317874558) true = box12112_13_gram626_right := by decide +kernel

private def box12112_13_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram626_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_13_gram627_run0 : Option (Grid 12) := box12112_13_gram627_run0Rows.map Grid.ofRows
private theorem box12112_13_gram627_run0_eq : (box12112_13_gram626_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_13_gram627_run0 := by decide +kernel

private theorem box12112_13_gram627_run : box12112_13_gram626_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_13_gram627_run0 :=
  box12112_13_gram627_run0_eq

private def box12112_13_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram627_run0 0 0 2 3 (54339345694180) false).map Grid.toRows)
private def box12112_13_gram627_left : Option (Grid 12) := box12112_13_gram627_leftRows.map Grid.ofRows
private theorem box12112_13_gram627_left_eq : splitChild? row12112Orientation.signs box12112_13_gram627_run0 0 0 2 3 (54339345694180) false = box12112_13_gram627_left := by decide +kernel

private def box12112_13_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram627_run0 0 0 2 3 (54339345694180) true).map Grid.toRows)
private def box12112_13_gram627_right : Option (Grid 12) := box12112_13_gram627_rightRows.map Grid.ofRows
private theorem box12112_13_gram627_right_eq : splitChild? row12112Orientation.signs box12112_13_gram627_run0 0 0 2 3 (54339345694180) true = box12112_13_gram627_right := by decide +kernel

private def box12112_13_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram627_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362))).map Grid.toRows)
private def box12112_13_gram628_run0 : Option (Grid 12) := box12112_13_gram628_run0Rows.map Grid.ofRows
private theorem box12112_13_gram628_run0_eq : (box12112_13_gram627_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362)) = box12112_13_gram628_run0 := by decide +kernel

private theorem box12112_13_gram628_run : box12112_13_gram627_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362) = box12112_13_gram628_run0 :=
  box12112_13_gram628_run0_eq

def box12112_13_gram628 : Tree 12 := .close 4 0x32b6b283b873b362
private theorem box12112_13_gram628_checked : box12112_13_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram627_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram628_run (by decide +kernel)

private def box12112_13_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram627_right.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b2635182516280628130865381628062865265326132603261302130))).map Grid.toRows)
private def box12112_13_gram629_run0 : Option (Grid 12) := box12112_13_gram629_run0Rows.map Grid.ofRows
private theorem box12112_13_gram629_run0_eq : (box12112_13_gram627_right.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b2635182516280628130865381628062865265326132603261302130)) = box12112_13_gram629_run0 := by decide +kernel

private theorem box12112_13_gram629_run : box12112_13_gram627_right.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b2635182516280628130865381628062865265326132603261302130) = box12112_13_gram629_run0 :=
  box12112_13_gram629_run0_eq

private def box12112_13_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram629_run0 0 0 3 6 (134494717194963) false).map Grid.toRows)
private def box12112_13_gram629_left : Option (Grid 12) := box12112_13_gram629_leftRows.map Grid.ofRows
private theorem box12112_13_gram629_left_eq : splitChild? row12112Orientation.signs box12112_13_gram629_run0 0 0 3 6 (134494717194963) false = box12112_13_gram629_left := by decide +kernel

private def box12112_13_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram629_run0 0 0 3 6 (134494717194963) true).map Grid.toRows)
private def box12112_13_gram629_right : Option (Grid 12) := box12112_13_gram629_rightRows.map Grid.ofRows
private theorem box12112_13_gram629_right_eq : splitChild? row12112Orientation.signs box12112_13_gram629_run0 0 0 3 6 (134494717194963) true = box12112_13_gram629_right := by decide +kernel

private def box12112_13_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram629_left.bind (run row12112Orientation.signs 32 0xb283b273b382b37232b6728582b372b3b873b263b372b362728582b372b3b873b263b372b3627521728582b372b3b873b263b372b3627521b2637263b372b36251327280723051207285768370837563b263706350636082b3626032))).map Grid.toRows)
private def box12112_13_gram630_run0 : Option (Grid 12) := box12112_13_gram630_run0Rows.map Grid.ofRows
private theorem box12112_13_gram630_run0_eq : (box12112_13_gram629_left.bind (run row12112Orientation.signs 32 0xb283b273b382b37232b6728582b372b3b873b263b372b362728582b372b3b873b263b372b3627521728582b372b3b873b263b372b3627521b2637263b372b36251327280723051207285768370837563b263706350636082b3626032)) = box12112_13_gram630_run0 := by decide +kernel

private def box12112_13_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram630_run0.bind (run row12112Orientation.signs 14 0xb283b273b382b37232b6728582b372b3b873b263b372b362728582b3))).map Grid.toRows)
private def box12112_13_gram630_run32 : Option (Grid 12) := box12112_13_gram630_run32Rows.map Grid.ofRows
private theorem box12112_13_gram630_run32_eq : (box12112_13_gram630_run0.bind (run row12112Orientation.signs 14 0xb283b273b382b37232b6728582b372b3b873b263b372b362728582b3)) = box12112_13_gram630_run32 := by decide +kernel

private theorem box12112_13_gram630_run : box12112_13_gram629_left.bind (run row12112Orientation.signs 46 0xb283b273b382b37232b6728582b372b3b873b263b372b362728582b372b3b873b263b372b3627521728582b372b3b873b263b372b3627521b2637263b372b36251327280723051207285768370837563b263706350636082b3626032) = box12112_13_gram630_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb283b273b382b37232b6728582b372b3b873b263b372b362728582b372b3b873b263b372b3627521728582b372b3b873b263b372b3627521b2637263b372b36251327280723051207285768370837563b263706350636082b3626032 box12112_13_gram630_run0_eq (box12112_13_gram630_run32_eq)

def box12112_13_gram630 : Tree 12 := .close 46 0xb283b273b382b37232b6728582b372b3b873b263b372b362728582b372b3b873b263b372b3627521728582b372b3b873b263b372b3627521b2637263b372b36251327280723051207285768370837563b263706350636082b3626032
private theorem box12112_13_gram630_checked : box12112_13_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram629_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram630_run (by decide +kernel)

private def box12112_13_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram629_right.bind (run row12112Orientation.signs 12 0x318281528132513282318130213032b65186865380626032))).map Grid.toRows)
private def box12112_13_gram631_run0 : Option (Grid 12) := box12112_13_gram631_run0Rows.map Grid.ofRows
private theorem box12112_13_gram631_run0_eq : (box12112_13_gram629_right.bind (run row12112Orientation.signs 12 0x318281528132513282318130213032b65186865380626032)) = box12112_13_gram631_run0 := by decide +kernel

private theorem box12112_13_gram631_run : box12112_13_gram629_right.bind (run row12112Orientation.signs 12 0x318281528132513282318130213032b65186865380626032) = box12112_13_gram631_run0 :=
  box12112_13_gram631_run0_eq

def box12112_13_gram631 : Tree 12 := .close 12 0x318281528132513282318130213032b65186865380626032
private theorem box12112_13_gram631_checked : box12112_13_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram629_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram631_run (by decide +kernel)

def box12112_13_gram629 : Tree 12 := .split 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b2635182516280628130865381628062865265326132603261302130 3 6 (134494717194963) box12112_13_gram630 box12112_13_gram631
private theorem box12112_13_gram629_checked : box12112_13_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram627_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram629_run box12112_13_gram629_left_eq box12112_13_gram629_right_eq box12112_13_gram630_checked box12112_13_gram631_checked

def box12112_13_gram627 : Tree 12 := .split 1 0x6582 2 3 (54339345694180) box12112_13_gram628 box12112_13_gram629
private theorem box12112_13_gram627_checked : box12112_13_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram626_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram627_run box12112_13_gram627_left_eq box12112_13_gram627_right_eq box12112_13_gram628_checked box12112_13_gram629_checked

private def box12112_13_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram626_right.bind (run row12112Orientation.signs 6 0xb28682b3b283b863b3628620))).map Grid.toRows)
private def box12112_13_gram632_run0 : Option (Grid 12) := box12112_13_gram632_run0Rows.map Grid.ofRows
private theorem box12112_13_gram632_run0_eq : (box12112_13_gram626_right.bind (run row12112Orientation.signs 6 0xb28682b3b283b863b3628620)) = box12112_13_gram632_run0 := by decide +kernel

private theorem box12112_13_gram632_run : box12112_13_gram626_right.bind (run row12112Orientation.signs 6 0xb28682b3b283b863b3628620) = box12112_13_gram632_run0 :=
  box12112_13_gram632_run0_eq

def box12112_13_gram632 : Tree 12 := .close 6 0xb28682b3b283b863b3628620
private theorem box12112_13_gram632_checked : box12112_13_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram626_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram632_run (by decide +kernel)

def box12112_13_gram626 : Tree 12 := .split 15 0xb3876032b873b263b362b387b873b263b362b263b387b873b362b2638673 2 8 (-67047317874558) box12112_13_gram627 box12112_13_gram632
private theorem box12112_13_gram626_checked : box12112_13_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram625_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram626_run box12112_13_gram626_left_eq box12112_13_gram626_right_eq box12112_13_gram627_checked box12112_13_gram632_checked

private def box12112_13_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram625_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362))).map Grid.toRows)
private def box12112_13_gram633_run0 : Option (Grid 12) := box12112_13_gram633_run0Rows.map Grid.ofRows
private theorem box12112_13_gram633_run0_eq : (box12112_13_gram625_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362)) = box12112_13_gram633_run0 := by decide +kernel

private theorem box12112_13_gram633_run : box12112_13_gram625_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362) = box12112_13_gram633_run0 :=
  box12112_13_gram633_run0_eq

def box12112_13_gram633 : Tree 12 := .close 6 0x32b6b386b387b8738673b362
private theorem box12112_13_gram633_checked : box12112_13_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram625_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram633_run (by decide +kernel)

def box12112_13_gram625 : Tree 12 := .split 3 0xb387b873b362 3 6 (158454456292323) box12112_13_gram626 box12112_13_gram633
private theorem box12112_13_gram625_checked : box12112_13_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram624_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram625_run box12112_13_gram625_left_eq box12112_13_gram625_right_eq box12112_13_gram626_checked box12112_13_gram633_checked

private def box12112_13_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram624_right.bind (run row12112Orientation.signs 32 0xb3876582916281626132927182312130321072837183b8738673816261328231762121303210b3877283b8738673b362916281626132927182317621213032107283816282312130321081626132213061203210867321303210425372302130))).map Grid.toRows)
private def box12112_13_gram634_run0 : Option (Grid 12) := box12112_13_gram634_run0Rows.map Grid.ofRows
private theorem box12112_13_gram634_run0_eq : (box12112_13_gram624_right.bind (run row12112Orientation.signs 32 0xb3876582916281626132927182312130321072837183b8738673816261328231762121303210b3877283b8738673b362916281626132927182317621213032107283816282312130321081626132213061203210867321303210425372302130)) = box12112_13_gram634_run0 := by decide +kernel

private def box12112_13_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram634_run0.bind (run row12112Orientation.signs 16 0xb3876582916281626132927182312130321072837183b8738673816261328231))).map Grid.toRows)
private def box12112_13_gram634_run32 : Option (Grid 12) := box12112_13_gram634_run32Rows.map Grid.ofRows
private theorem box12112_13_gram634_run32_eq : (box12112_13_gram634_run0.bind (run row12112Orientation.signs 16 0xb3876582916281626132927182312130321072837183b8738673816261328231)) = box12112_13_gram634_run32 := by decide +kernel

private theorem box12112_13_gram634_run : box12112_13_gram624_right.bind (run row12112Orientation.signs 48 0xb3876582916281626132927182312130321072837183b8738673816261328231762121303210b3877283b8738673b362916281626132927182317621213032107283816282312130321081626132213061203210867321303210425372302130) = box12112_13_gram634_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb3876582916281626132927182312130321072837183b8738673816261328231762121303210b3877283b8738673b362916281626132927182317621213032107283816282312130321081626132213061203210867321303210425372302130 box12112_13_gram634_run0_eq (box12112_13_gram634_run32_eq)

private def box12112_13_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram634_run32 0 0 3 6 (158454456292323) false).map Grid.toRows)
private def box12112_13_gram634_left : Option (Grid 12) := box12112_13_gram634_leftRows.map Grid.ofRows
private theorem box12112_13_gram634_left_eq : splitChild? row12112Orientation.signs box12112_13_gram634_run32 0 0 3 6 (158454456292323) false = box12112_13_gram634_left := by decide +kernel

private def box12112_13_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram634_run32 0 0 3 6 (158454456292323) true).map Grid.toRows)
private def box12112_13_gram634_right : Option (Grid 12) := box12112_13_gram634_rightRows.map Grid.ofRows
private theorem box12112_13_gram634_right_eq : splitChild? row12112Orientation.signs box12112_13_gram634_run32 0 0 3 6 (158454456292323) true = box12112_13_gram634_right := by decide +kernel

private def box12112_13_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram634_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b362403143214230b387b873b263b3629071403143214210b3877285b873b263b36291629062439140317521b120b387b873b263b06361826082b362936291625132439192718231723170318621b3875186a1947183b873b2637263706360829362916281625162865265326132603292718231))).map Grid.toRows)
private def box12112_13_gram635_run0 : Option (Grid 12) := box12112_13_gram635_run0Rows.map Grid.ofRows
private theorem box12112_13_gram635_run0_eq : (box12112_13_gram634_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b362403143214230b387b873b263b3629071403143214210b3877285b873b263b36291629062439140317521b120b387b873b263b06361826082b362936291625132439192718231723170318621b3875186a1947183b873b2637263706360829362916281625162865265326132603292718231)) = box12112_13_gram635_run0 := by decide +kernel

private def box12112_13_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram635_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b362403143214230b387b873b263b3629071403143214210b3877285b873b263b36291629062439140317521b120b387b873b263))).map Grid.toRows)
private def box12112_13_gram635_run32 : Option (Grid 12) := box12112_13_gram635_run32Rows.map Grid.ofRows
private theorem box12112_13_gram635_run32_eq : (box12112_13_gram635_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b362403143214230b387b873b263b3629071403143214210b3877285b873b263b36291629062439140317521b120b387b873b263)) = box12112_13_gram635_run32 := by decide +kernel

private def box12112_13_gram635_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram635_run32.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b362403143218490))).map Grid.toRows)
private def box12112_13_gram635_run64 : Option (Grid 12) := box12112_13_gram635_run64Rows.map Grid.ofRows
private theorem box12112_13_gram635_run64_eq : (box12112_13_gram635_run32.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b362403143218490)) = box12112_13_gram635_run64 := by decide +kernel

private def box12112_13_gram635_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram635_run64.bind (run row12112Orientation.signs 3 0xb172b142b241))).map Grid.toRows)
private def box12112_13_gram635_run96 : Option (Grid 12) := box12112_13_gram635_run96Rows.map Grid.ofRows
private theorem box12112_13_gram635_run96_eq : (box12112_13_gram635_run64.bind (run row12112Orientation.signs 3 0xb172b142b241)) = box12112_13_gram635_run96 := by decide +kernel

private theorem box12112_13_gram635_run : box12112_13_gram634_left.bind (run row12112Orientation.signs 99 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b362403143214230b387b873b263b3629071403143214210b3877285b873b263b36291629062439140317521b120b387b873b263b06361826082b362936291625132439192718231723170318621b3875186a1947183b873b2637263706360829362916281625162865265326132603292718231) = box12112_13_gram635_run96 :=
  run_from_eq row12112Orientation.signs 32 67 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b362403143214230b387b873b263b3629071403143214210b3877285b873b263b36291629062439140317521b120b387b873b263b06361826082b362936291625132439192718231723170318621b3875186a1947183b873b2637263706360829362916281625162865265326132603292718231 box12112_13_gram635_run0_eq (run_from_eq row12112Orientation.signs 32 35 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b362403143214230b387b873b263b3629071403143214210b3877285b873b263b36291629062439140317521b120b387b873b263 box12112_13_gram635_run32_eq (run_from_eq row12112Orientation.signs 32 3 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b362403143218490 box12112_13_gram635_run64_eq (box12112_13_gram635_run96_eq)))

def box12112_13_gram635 : Tree 12 := .close 99 0xb172b142b241b42142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b362403143214230b387b873b263b3629071403143214210b3877285b873b263b36291629062439140317521b120b387b873b263b06361826082b362936291625132439192718231723170318621b3875186a1947183b873b2637263706360829362916281625162865265326132603292718231
private theorem box12112_13_gram635_checked : box12112_13_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram634_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram635_run (by decide +kernel)

private def box12112_13_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram634_right.bind (run row12112Orientation.signs 5 0x86206083867380626032))).map Grid.toRows)
private def box12112_13_gram636_run0 : Option (Grid 12) := box12112_13_gram636_run0Rows.map Grid.ofRows
private theorem box12112_13_gram636_run0_eq : (box12112_13_gram634_right.bind (run row12112Orientation.signs 5 0x86206083867380626032)) = box12112_13_gram636_run0 := by decide +kernel

private theorem box12112_13_gram636_run : box12112_13_gram634_right.bind (run row12112Orientation.signs 5 0x86206083867380626032) = box12112_13_gram636_run0 :=
  box12112_13_gram636_run0_eq

def box12112_13_gram636 : Tree 12 := .close 5 0x86206083867380626032
private theorem box12112_13_gram636_checked : box12112_13_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram634_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram636_run (by decide +kernel)

def box12112_13_gram634 : Tree 12 := .split 48 0xb3876582916281626132927182312130321072837183b8738673816261328231762121303210b3877283b8738673b362916281626132927182317621213032107283816282312130321081626132213061203210867321303210425372302130 3 6 (158454456292323) box12112_13_gram635 box12112_13_gram636
private theorem box12112_13_gram634_checked : box12112_13_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram624_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram634_run box12112_13_gram634_left_eq box12112_13_gram634_right_eq box12112_13_gram635_checked box12112_13_gram636_checked

def box12112_13_gram624 : Tree 12 := .split 0 0x0 2 3 (86058053316122) box12112_13_gram625 box12112_13_gram634
private theorem box12112_13_gram624_checked : box12112_13_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram606_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram624_run box12112_13_gram624_left_eq box12112_13_gram624_right_eq box12112_13_gram625_checked box12112_13_gram634_checked

def box12112_13_gram606 : Tree 12 := .split 0 0x0 2 8 (-113489523412053) box12112_13_gram607 box12112_13_gram624
theorem box12112_13_gram606_checked : box12112_13_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram372_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram606_run box12112_13_gram606_left_eq box12112_13_gram606_right_eq box12112_13_gram607_checked box12112_13_gram624_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
