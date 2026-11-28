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
private def box12112_18_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram593_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_18_gram605_run0 : Option (Grid 12) := box12112_18_gram605_run0Rows.map Grid.ofRows
private theorem box12112_18_gram605_run0_eq : (box12112_18_gram593_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_18_gram605_run0 := by decide +kernel

private theorem box12112_18_gram605_run : box12112_18_gram593_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_18_gram605_run0 :=
  box12112_18_gram605_run0_eq

private def box12112_18_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram605_run0 0 0 2 3 (50543171645467) false).map Grid.toRows)
private def box12112_18_gram605_left : Option (Grid 12) := box12112_18_gram605_leftRows.map Grid.ofRows
private theorem box12112_18_gram605_left_eq : splitChild? row12112Orientation.signs box12112_18_gram605_run0 0 0 2 3 (50543171645467) false = box12112_18_gram605_left := by decide +kernel

private def box12112_18_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram605_run0 0 0 2 3 (50543171645467) true).map Grid.toRows)
private def box12112_18_gram605_right : Option (Grid 12) := box12112_18_gram605_rightRows.map Grid.ofRows
private theorem box12112_18_gram605_right_eq : splitChild? row12112Orientation.signs box12112_18_gram605_run0 0 0 2 3 (50543171645467) true = box12112_18_gram605_right := by decide +kernel

private def box12112_18_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram605_left.bind (run row12112Orientation.signs 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2632130))).map Grid.toRows)
private def box12112_18_gram606_run0 : Option (Grid 12) := box12112_18_gram606_run0Rows.map Grid.ofRows
private theorem box12112_18_gram606_run0_eq : (box12112_18_gram605_left.bind (run row12112Orientation.signs 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2632130)) = box12112_18_gram606_run0 := by decide +kernel

private theorem box12112_18_gram606_run : box12112_18_gram605_left.bind (run row12112Orientation.signs 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2632130) = box12112_18_gram606_run0 :=
  box12112_18_gram606_run0_eq

private def box12112_18_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram606_run0 0 0 3 6 (88208937866328) false).map Grid.toRows)
private def box12112_18_gram606_left : Option (Grid 12) := box12112_18_gram606_leftRows.map Grid.ofRows
private theorem box12112_18_gram606_left_eq : splitChild? row12112Orientation.signs box12112_18_gram606_run0 0 0 3 6 (88208937866328) false = box12112_18_gram606_left := by decide +kernel

private def box12112_18_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram606_run0 0 0 3 6 (88208937866328) true).map Grid.toRows)
private def box12112_18_gram606_right : Option (Grid 12) := box12112_18_gram606_rightRows.map Grid.ofRows
private theorem box12112_18_gram606_right_eq : splitChild? row12112Orientation.signs box12112_18_gram606_run0 0 0 3 6 (88208937866328) true = box12112_18_gram606_right := by decide +kernel

private def box12112_18_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram606_left.bind (run row12112Orientation.signs 18 0xb873b263b372b362b263b372b362b263b372b3627285b1737563b2637263768365326132))).map Grid.toRows)
private def box12112_18_gram607_run0 : Option (Grid 12) := box12112_18_gram607_run0Rows.map Grid.ofRows
private theorem box12112_18_gram607_run0_eq : (box12112_18_gram606_left.bind (run row12112Orientation.signs 18 0xb873b263b372b362b263b372b362b263b372b3627285b1737563b2637263768365326132)) = box12112_18_gram607_run0 := by decide +kernel

private theorem box12112_18_gram607_run : box12112_18_gram606_left.bind (run row12112Orientation.signs 18 0xb873b263b372b362b263b372b362b263b372b3627285b1737563b2637263768365326132) = box12112_18_gram607_run0 :=
  box12112_18_gram607_run0_eq

private def box12112_18_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram607_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram607_left : Option (Grid 12) := box12112_18_gram607_leftRows.map Grid.ofRows
private theorem box12112_18_gram607_left_eq : splitChild? row12112Orientation.signs box12112_18_gram607_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram607_left := by decide +kernel

private def box12112_18_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram607_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram607_right : Option (Grid 12) := box12112_18_gram607_rightRows.map Grid.ofRows
private theorem box12112_18_gram607_right_eq : splitChild? row12112Orientation.signs box12112_18_gram607_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram607_right := by decide +kernel

private def box12112_18_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram607_left.bind (run row12112Orientation.signs 11 0x516351b2b132b563b263b372b362b263b37272857283))).map Grid.toRows)
private def box12112_18_gram608_run0 : Option (Grid 12) := box12112_18_gram608_run0Rows.map Grid.ofRows
private theorem box12112_18_gram608_run0_eq : (box12112_18_gram607_left.bind (run row12112Orientation.signs 11 0x516351b2b132b563b263b372b362b263b37272857283)) = box12112_18_gram608_run0 := by decide +kernel

private theorem box12112_18_gram608_run : box12112_18_gram607_left.bind (run row12112Orientation.signs 11 0x516351b2b132b563b263b372b362b263b37272857283) = box12112_18_gram608_run0 :=
  box12112_18_gram608_run0_eq

private def box12112_18_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram608_run0 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram608_left : Option (Grid 12) := box12112_18_gram608_leftRows.map Grid.ofRows
private theorem box12112_18_gram608_left_eq : splitChild? row12112Orientation.signs box12112_18_gram608_run0 0 0 2 3 (36930289253690) false = box12112_18_gram608_left := by decide +kernel

private def box12112_18_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram608_run0 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram608_right : Option (Grid 12) := box12112_18_gram608_rightRows.map Grid.ofRows
private theorem box12112_18_gram608_right_eq : splitChild? row12112Orientation.signs box12112_18_gram608_run0 0 0 2 3 (36930289253690) true = box12112_18_gram608_right := by decide +kernel

private def box12112_18_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram608_left.bind (run row12112Orientation.signs 31 0x51bab583b873b372b532b132a1325132a3b853b8a2b8a3b7a8b5a285728582b3b583b873b563756376b2b372b362728572b37563b263b372b36265322130))).map Grid.toRows)
private def box12112_18_gram609_run0 : Option (Grid 12) := box12112_18_gram609_run0Rows.map Grid.ofRows
private theorem box12112_18_gram609_run0_eq : (box12112_18_gram608_left.bind (run row12112Orientation.signs 31 0x51bab583b873b372b532b132a1325132a3b853b8a2b8a3b7a8b5a285728582b3b583b873b563756376b2b372b362728572b37563b263b372b36265322130)) = box12112_18_gram609_run0 := by decide +kernel

private theorem box12112_18_gram609_run : box12112_18_gram608_left.bind (run row12112Orientation.signs 31 0x51bab583b873b372b532b132a1325132a3b853b8a2b8a3b7a8b5a285728582b3b583b873b563756376b2b372b362728572b37563b263b372b36265322130) = box12112_18_gram609_run0 :=
  box12112_18_gram609_run0_eq

def box12112_18_gram609 : Tree 12 := .close 31 0x51bab583b873b372b532b132a1325132a3b853b8a2b8a3b7a8b5a285728582b3b583b873b563756376b2b372b362728572b37563b263b372b36265322130
private theorem box12112_18_gram609_checked : box12112_18_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram608_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram609_run (by decide +kernel)

private def box12112_18_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram608_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b372b362653251322130))).map Grid.toRows)
private def box12112_18_gram610_run0 : Option (Grid 12) := box12112_18_gram610_run0Rows.map Grid.ofRows
private theorem box12112_18_gram610_run0_eq : (box12112_18_gram608_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b372b362653251322130)) = box12112_18_gram610_run0 := by decide +kernel

private def box12112_18_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram610_run0.bind (run row12112Orientation.signs 9 0xb1a2a152a2b1a25151bab1a5a194b563b263))).map Grid.toRows)
private def box12112_18_gram610_run32 : Option (Grid 12) := box12112_18_gram610_run32Rows.map Grid.ofRows
private theorem box12112_18_gram610_run32_eq : (box12112_18_gram610_run0.bind (run row12112Orientation.signs 9 0xb1a2a152a2b1a25151bab1a5a194b563b263)) = box12112_18_gram610_run32 := by decide +kernel

private theorem box12112_18_gram610_run : box12112_18_gram608_right.bind (run row12112Orientation.signs 41 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b372b362653251322130) = box12112_18_gram610_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b372b362653251322130 box12112_18_gram610_run0_eq (box12112_18_gram610_run32_eq)

def box12112_18_gram610 : Tree 12 := .close 41 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b372b362653251322130
private theorem box12112_18_gram610_checked : box12112_18_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram608_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram610_run (by decide +kernel)

def box12112_18_gram608 : Tree 12 := .split 11 0x516351b2b132b563b263b372b362b263b37272857283 2 3 (36930289253690) box12112_18_gram609 box12112_18_gram610
private theorem box12112_18_gram608_checked : box12112_18_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram607_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram608_run box12112_18_gram608_left_eq box12112_18_gram608_right_eq box12112_18_gram609_checked box12112_18_gram610_checked

private def box12112_18_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram607_right.bind (run row12112Orientation.signs 11 0xb283b873b263b372b36232b77283b263b382b362b832))).map Grid.toRows)
private def box12112_18_gram611_run0 : Option (Grid 12) := box12112_18_gram611_run0Rows.map Grid.ofRows
private theorem box12112_18_gram611_run0_eq : (box12112_18_gram607_right.bind (run row12112Orientation.signs 11 0xb283b873b263b372b36232b77283b263b382b362b832)) = box12112_18_gram611_run0 := by decide +kernel

private theorem box12112_18_gram611_run : box12112_18_gram607_right.bind (run row12112Orientation.signs 11 0xb283b873b263b372b36232b77283b263b382b362b832) = box12112_18_gram611_run0 :=
  box12112_18_gram611_run0_eq

def box12112_18_gram611 : Tree 12 := .close 11 0xb283b873b263b372b36232b77283b263b382b362b832
private theorem box12112_18_gram611_checked : box12112_18_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram607_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram611_run (by decide +kernel)

def box12112_18_gram607 : Tree 12 := .split 18 0xb873b263b372b362b263b372b362b263b372b3627285b1737563b2637263768365326132 2 8 (-138304980232202) box12112_18_gram608 box12112_18_gram611
private theorem box12112_18_gram607_checked : box12112_18_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram606_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram607_run box12112_18_gram607_left_eq box12112_18_gram607_right_eq box12112_18_gram608_checked box12112_18_gram611_checked

private def box12112_18_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram606_right.bind (run row12112Orientation.signs 32 0x52b3b583b873b273b263b372b362b53253b832b6728575b382b3b583b873b563b263b372b362653253b832b6728582b372b3b873b563b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_18_gram612_run0 : Option (Grid 12) := box12112_18_gram612_run0Rows.map Grid.ofRows
private theorem box12112_18_gram612_run0_eq : (box12112_18_gram606_right.bind (run row12112Orientation.signs 32 0x52b3b583b873b273b263b372b362b53253b832b6728575b382b3b583b873b563b263b372b362653253b832b6728582b372b3b873b563b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_18_gram612_run0 := by decide +kernel

private def box12112_18_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram612_run0.bind (run row12112Orientation.signs 9 0x52b3b583b873b273b263b372b362b53253b8))).map Grid.toRows)
private def box12112_18_gram612_run32 : Option (Grid 12) := box12112_18_gram612_run32Rows.map Grid.ofRows
private theorem box12112_18_gram612_run32_eq : (box12112_18_gram612_run0.bind (run row12112Orientation.signs 9 0x52b3b583b873b273b263b372b362b53253b8)) = box12112_18_gram612_run32 := by decide +kernel

private theorem box12112_18_gram612_run : box12112_18_gram606_right.bind (run row12112Orientation.signs 41 0x52b3b583b873b273b263b372b362b53253b832b6728575b382b3b583b873b563b263b372b362653253b832b6728582b372b3b873b563b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_18_gram612_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x52b3b583b873b273b263b372b362b53253b832b6728575b382b3b583b873b563b263b372b362653253b832b6728582b372b3b873b563b263b372b36272857563b2637263b362b3877683b873b263b3626532 box12112_18_gram612_run0_eq (box12112_18_gram612_run32_eq)

def box12112_18_gram612 : Tree 12 := .close 41 0x52b3b583b873b273b263b372b362b53253b832b6728575b382b3b583b873b563b263b372b362653253b832b6728582b372b3b873b563b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_18_gram612_checked : box12112_18_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram606_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram612_run (by decide +kernel)

def box12112_18_gram606 : Tree 12 := .split 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2632130 3 6 (88208937866328) box12112_18_gram607 box12112_18_gram612
private theorem box12112_18_gram606_checked : box12112_18_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram605_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram606_run box12112_18_gram606_left_eq box12112_18_gram606_right_eq box12112_18_gram607_checked box12112_18_gram612_checked

private def box12112_18_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram605_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_18_gram613_run0 : Option (Grid 12) := box12112_18_gram613_run0Rows.map Grid.ofRows
private theorem box12112_18_gram613_run0_eq : (box12112_18_gram605_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_18_gram613_run0 := by decide +kernel

private theorem box12112_18_gram613_run : box12112_18_gram605_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_18_gram613_run0 :=
  box12112_18_gram613_run0_eq

private def box12112_18_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram613_run0 0 0 3 6 (88208937866328) false).map Grid.toRows)
private def box12112_18_gram613_left : Option (Grid 12) := box12112_18_gram613_leftRows.map Grid.ofRows
private theorem box12112_18_gram613_left_eq : splitChild? row12112Orientation.signs box12112_18_gram613_run0 0 0 3 6 (88208937866328) false = box12112_18_gram613_left := by decide +kernel

private def box12112_18_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram613_run0 0 0 3 6 (88208937866328) true).map Grid.toRows)
private def box12112_18_gram613_right : Option (Grid 12) := box12112_18_gram613_rightRows.map Grid.ofRows
private theorem box12112_18_gram613_right_eq : splitChild? row12112Orientation.signs box12112_18_gram613_run0 0 0 3 6 (88208937866328) true = box12112_18_gram613_right := by decide +kernel

private def box12112_18_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram613_left.bind (run row12112Orientation.signs 6 0x513251207683506365326032))).map Grid.toRows)
private def box12112_18_gram614_run0 : Option (Grid 12) := box12112_18_gram614_run0Rows.map Grid.ofRows
private theorem box12112_18_gram614_run0_eq : (box12112_18_gram613_left.bind (run row12112Orientation.signs 6 0x513251207683506365326032)) = box12112_18_gram614_run0 := by decide +kernel

private theorem box12112_18_gram614_run : box12112_18_gram613_left.bind (run row12112Orientation.signs 6 0x513251207683506365326032) = box12112_18_gram614_run0 :=
  box12112_18_gram614_run0_eq

private def box12112_18_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram614_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram614_left : Option (Grid 12) := box12112_18_gram614_leftRows.map Grid.ofRows
private theorem box12112_18_gram614_left_eq : splitChild? row12112Orientation.signs box12112_18_gram614_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram614_left := by decide +kernel

private def box12112_18_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram614_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram614_right : Option (Grid 12) := box12112_18_gram614_rightRows.map Grid.ofRows
private theorem box12112_18_gram614_right_eq : splitChild? row12112Orientation.signs box12112_18_gram614_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram614_right := by decide +kernel

private def box12112_18_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram614_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b37275217285b263b3727521b1207285b263b063b37275217285b263752172857521a2857283))).map Grid.toRows)
private def box12112_18_gram615_run0 : Option (Grid 12) := box12112_18_gram615_run0Rows.map Grid.ofRows
private theorem box12112_18_gram615_run0_eq : (box12112_18_gram614_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b37275217285b263b3727521b1207285b263b063b37275217285b263752172857521a2857283)) = box12112_18_gram615_run0 := by decide +kernel

private def box12112_18_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram615_run0.bind (run row12112Orientation.signs 3 0xb263b372b263))).map Grid.toRows)
private def box12112_18_gram615_run32 : Option (Grid 12) := box12112_18_gram615_run32Rows.map Grid.ofRows
private theorem box12112_18_gram615_run32_eq : (box12112_18_gram615_run0.bind (run row12112Orientation.signs 3 0xb263b372b263)) = box12112_18_gram615_run32 := by decide +kernel

private theorem box12112_18_gram615_run : box12112_18_gram614_left.bind (run row12112Orientation.signs 35 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b37275217285b263b3727521b1207285b263b063b37275217285b263752172857521a2857283) = box12112_18_gram615_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b37275217285b263b3727521b1207285b263b063b37275217285b263752172857521a2857283 box12112_18_gram615_run0_eq (box12112_18_gram615_run32_eq)

private def box12112_18_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram615_run32 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram615_left : Option (Grid 12) := box12112_18_gram615_leftRows.map Grid.ofRows
private theorem box12112_18_gram615_left_eq : splitChild? row12112Orientation.signs box12112_18_gram615_run32 0 0 2 3 (64156054037244) false = box12112_18_gram615_left := by decide +kernel

private def box12112_18_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram615_run32 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram615_right : Option (Grid 12) := box12112_18_gram615_rightRows.map Grid.ofRows
private theorem box12112_18_gram615_right_eq : splitChild? row12112Orientation.signs box12112_18_gram615_run32 0 0 2 3 (64156054037244) true = box12112_18_gram615_right := by decide +kernel

private def box12112_18_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram615_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372a152a2b1a152b132a2b1b1a5a194b563b263b3729172b362b13271327285b263b372b362b263b372b3627521728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_18_gram616_run0 : Option (Grid 12) := box12112_18_gram616_run0Rows.map Grid.ofRows
private theorem box12112_18_gram616_run0_eq : (box12112_18_gram615_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372a152a2b1a152b132a2b1b1a5a194b563b263b3729172b362b13271327285b263b372b362b263b372b3627521728572837183b263b372815275326532813251322130)) = box12112_18_gram616_run0 := by decide +kernel

private def box12112_18_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram616_run0.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372a152))).map Grid.toRows)
private def box12112_18_gram616_run32 : Option (Grid 12) := box12112_18_gram616_run32Rows.map Grid.ofRows
private theorem box12112_18_gram616_run32_eq : (box12112_18_gram616_run0.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372a152)) = box12112_18_gram616_run32 := by decide +kernel

private theorem box12112_18_gram616_run : box12112_18_gram615_left.bind (run row12112Orientation.signs 45 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372a152a2b1a152b132a2b1b1a5a194b563b263b3729172b362b13271327285b263b372b362b263b372b3627521728572837183b263b372815275326532813251322130) = box12112_18_gram616_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372a152a2b1a152b132a2b1b1a5a194b563b263b3729172b362b13271327285b263b372b362b263b372b3627521728572837183b263b372815275326532813251322130 box12112_18_gram616_run0_eq (box12112_18_gram616_run32_eq)

def box12112_18_gram616 : Tree 12 := .close 45 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372a152a2b1a152b132a2b1b1a5a194b563b263b3729172b362b13271327285b263b372b362b263b372b3627521728572837183b263b372815275326532813251322130
private theorem box12112_18_gram616_checked : box12112_18_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram615_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram616_run (by decide +kernel)

private def box12112_18_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram615_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a19475837283918371835183b263b3825382b37293628132513292712130))).map Grid.toRows)
private def box12112_18_gram617_run0 : Option (Grid 12) := box12112_18_gram617_run0Rows.map Grid.ofRows
private theorem box12112_18_gram617_run0_eq : (box12112_18_gram615_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a19475837283918371835183b263b3825382b37293628132513292712130)) = box12112_18_gram617_run0 := by decide +kernel

private def box12112_18_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram617_run0.bind (run row12112Orientation.signs 5 0xb1a2b172a152a25151ba))).map Grid.toRows)
private def box12112_18_gram617_run32 : Option (Grid 12) := box12112_18_gram617_run32Rows.map Grid.ofRows
private theorem box12112_18_gram617_run32_eq : (box12112_18_gram617_run0.bind (run row12112Orientation.signs 5 0xb1a2b172a152a25151ba)) = box12112_18_gram617_run32 := by decide +kernel

private theorem box12112_18_gram617_run : box12112_18_gram615_right.bind (run row12112Orientation.signs 37 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a19475837283918371835183b263b3825382b37293628132513292712130) = box12112_18_gram617_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a19475837283918371835183b263b3825382b37293628132513292712130 box12112_18_gram617_run0_eq (box12112_18_gram617_run32_eq)

def box12112_18_gram617 : Tree 12 := .close 37 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a19475837283918371835183b263b3825382b37293628132513292712130
private theorem box12112_18_gram617_checked : box12112_18_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram615_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram617_run (by decide +kernel)

def box12112_18_gram615 : Tree 12 := .split 35 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b37275217285b263b3727521b1207285b263b063b37275217285b263752172857521a2857283 2 3 (64156054037244) box12112_18_gram616 box12112_18_gram617
private theorem box12112_18_gram615_checked : box12112_18_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram614_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram615_run box12112_18_gram615_left_eq box12112_18_gram615_right_eq box12112_18_gram616_checked box12112_18_gram617_checked

private theorem box12112_18_gram618_run : box12112_18_gram614_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram614_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram614_right

private def box12112_18_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram614_right 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram618_left : Option (Grid 12) := box12112_18_gram618_leftRows.map Grid.ofRows
private theorem box12112_18_gram618_left_eq : splitChild? row12112Orientation.signs box12112_18_gram614_right 0 0 2 3 (64156054037244) false = box12112_18_gram618_left := by decide +kernel

private def box12112_18_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram614_right 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram618_right : Option (Grid 12) := box12112_18_gram618_rightRows.map Grid.ofRows
private theorem box12112_18_gram618_right_eq : splitChild? row12112Orientation.signs box12112_18_gram614_right 0 0 2 3 (64156054037244) true = box12112_18_gram618_right := by decide +kernel

private def box12112_18_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram618_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b3629271b263b372b16072857563b2637263b0636532613251322130))).map Grid.toRows)
private def box12112_18_gram619_run0 : Option (Grid 12) := box12112_18_gram619_run0Rows.map Grid.ofRows
private theorem box12112_18_gram619_run0_eq : (box12112_18_gram618_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b3629271b263b372b16072857563b2637263b0636532613251322130)) = box12112_18_gram619_run0 := by decide +kernel

private theorem box12112_18_gram619_run : box12112_18_gram618_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b3629271b263b372b16072857563b2637263b0636532613251322130) = box12112_18_gram619_run0 :=
  box12112_18_gram619_run0_eq

private def box12112_18_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram619_run0 0 0 3 6 (76300079227523) false).map Grid.toRows)
private def box12112_18_gram619_left : Option (Grid 12) := box12112_18_gram619_leftRows.map Grid.ofRows
private theorem box12112_18_gram619_left_eq : splitChild? row12112Orientation.signs box12112_18_gram619_run0 0 0 3 6 (76300079227523) false = box12112_18_gram619_left := by decide +kernel

private def box12112_18_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram619_run0 0 0 3 6 (76300079227523) true).map Grid.toRows)
private def box12112_18_gram619_right : Option (Grid 12) := box12112_18_gram619_rightRows.map Grid.ofRows
private theorem box12112_18_gram619_right_eq : splitChild? row12112Orientation.signs box12112_18_gram619_run0 0 0 3 6 (76300079227523) true = box12112_18_gram619_right := by decide +kernel

private def box12112_18_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram619_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b5637563b2637263b372b1327285a19476837563b2637263b372b362916265326132))).map Grid.toRows)
private def box12112_18_gram620_run0 : Option (Grid 12) := box12112_18_gram620_run0Rows.map Grid.ofRows
private theorem box12112_18_gram620_run0_eq : (box12112_18_gram619_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b5637563b2637263b372b1327285a19476837563b2637263b372b362916265326132)) = box12112_18_gram620_run0 := by decide +kernel

private def box12112_18_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram620_run0.bind (run row12112Orientation.signs 1 0xb1a2))).map Grid.toRows)
private def box12112_18_gram620_run32 : Option (Grid 12) := box12112_18_gram620_run32Rows.map Grid.ofRows
private theorem box12112_18_gram620_run32_eq : (box12112_18_gram620_run0.bind (run row12112Orientation.signs 1 0xb1a2)) = box12112_18_gram620_run32 := by decide +kernel

private theorem box12112_18_gram620_run : box12112_18_gram619_left.bind (run row12112Orientation.signs 33 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b5637563b2637263b372b1327285a19476837563b2637263b372b362916265326132) = box12112_18_gram620_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b5637563b2637263b372b1327285a19476837563b2637263b372b362916265326132 box12112_18_gram620_run0_eq (box12112_18_gram620_run32_eq)

def box12112_18_gram620 : Tree 12 := .close 33 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b5637563b2637263b372b1327285a19476837563b2637263b372b362916265326132
private theorem box12112_18_gram620_checked : box12112_18_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram619_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram620_run (by decide +kernel)

private def box12112_18_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram619_right.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab263b372b172a1527132a2b1b1a57285a194b5637563b2637263b372b36291626532b1326132))).map Grid.toRows)
private def box12112_18_gram621_run0 : Option (Grid 12) := box12112_18_gram621_run0Rows.map Grid.ofRows
private theorem box12112_18_gram621_run0_eq : (box12112_18_gram619_right.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab263b372b172a1527132a2b1b1a57285a194b5637563b2637263b372b36291626532b1326132)) = box12112_18_gram621_run0 := by decide +kernel

private theorem box12112_18_gram621_run : box12112_18_gram619_right.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab263b372b172a1527132a2b1b1a57285a194b5637563b2637263b372b36291626532b1326132) = box12112_18_gram621_run0 :=
  box12112_18_gram621_run0_eq

def box12112_18_gram621 : Tree 12 := .close 24 0xb1a2a152a2b1a25151bab263b372b172a1527132a2b1b1a57285a194b5637563b2637263b372b36291626532b1326132
private theorem box12112_18_gram621_checked : box12112_18_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram619_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram621_run (by decide +kernel)

def box12112_18_gram619 : Tree 12 := .split 18 0xb263b372b263b372b3629271b263b372b16072857563b2637263b0636532613251322130 3 6 (76300079227523) box12112_18_gram620 box12112_18_gram621
private theorem box12112_18_gram619_checked : box12112_18_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram618_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram619_run box12112_18_gram619_left_eq box12112_18_gram619_right_eq box12112_18_gram620_checked box12112_18_gram621_checked

private def box12112_18_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram618_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b3727285b263b37292717521b1607285728371837563b263b06381528132613251322130))).map Grid.toRows)
private def box12112_18_gram622_run0 : Option (Grid 12) := box12112_18_gram622_run0Rows.map Grid.ofRows
private theorem box12112_18_gram622_run0_eq : (box12112_18_gram618_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b3727285b263b37292717521b1607285728371837563b263b06381528132613251322130)) = box12112_18_gram622_run0 := by decide +kernel

private theorem box12112_18_gram622_run : box12112_18_gram618_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b3727285b263b37292717521b1607285728371837563b263b06381528132613251322130) = box12112_18_gram622_run0 :=
  box12112_18_gram622_run0_eq

private def box12112_18_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram622_run0 0 0 3 6 (76300079227523) false).map Grid.toRows)
private def box12112_18_gram622_left : Option (Grid 12) := box12112_18_gram622_leftRows.map Grid.ofRows
private theorem box12112_18_gram622_left_eq : splitChild? row12112Orientation.signs box12112_18_gram622_run0 0 0 3 6 (76300079227523) false = box12112_18_gram622_left := by decide +kernel

private def box12112_18_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram622_run0 0 0 3 6 (76300079227523) true).map Grid.toRows)
private def box12112_18_gram622_right : Option (Grid 12) := box12112_18_gram622_rightRows.map Grid.ofRows
private theorem box12112_18_gram622_right_eq : splitChild? row12112Orientation.signs box12112_18_gram622_run0 0 0 3 6 (76300079227523) true = box12112_18_gram622_right := by decide +kernel

private def box12112_18_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram622_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a2514251432151baa3b642a5b1a5b563a653b372a152a2b1a321b263b372a152b132a2b1a251a3414210a3b6b1a5b563b263b372b172439172857563b263b37293629271a1947683b263b372916265326132))).map Grid.toRows)
private def box12112_18_gram623_run0 : Option (Grid 12) := box12112_18_gram623_run0Rows.map Grid.ofRows
private theorem box12112_18_gram623_run0_eq : (box12112_18_gram622_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a2514251432151baa3b642a5b1a5b563a653b372a152a2b1a321b263b372a152b132a2b1a251a3414210a3b6b1a5b563b263b372b172439172857563b263b37293629271a1947683b263b372916265326132)) = box12112_18_gram623_run0 := by decide +kernel

private def box12112_18_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram623_run0.bind (run row12112Orientation.signs 13 0xb1a4b432b132a132a2514251432151baa3b642a5b1a5b563a653))).map Grid.toRows)
private def box12112_18_gram623_run32 : Option (Grid 12) := box12112_18_gram623_run32Rows.map Grid.ofRows
private theorem box12112_18_gram623_run32_eq : (box12112_18_gram623_run0.bind (run row12112Orientation.signs 13 0xb1a4b432b132a132a2514251432151baa3b642a5b1a5b563a653)) = box12112_18_gram623_run32 := by decide +kernel

private theorem box12112_18_gram623_run : box12112_18_gram622_left.bind (run row12112Orientation.signs 45 0xb1a4b432b132a132a2514251432151baa3b642a5b1a5b563a653b372a152a2b1a321b263b372a152b132a2b1a251a3414210a3b6b1a5b563b263b372b172439172857563b263b37293629271a1947683b263b372916265326132) = box12112_18_gram623_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a4b432b132a132a2514251432151baa3b642a5b1a5b563a653b372a152a2b1a321b263b372a152b132a2b1a251a3414210a3b6b1a5b563b263b372b172439172857563b263b37293629271a1947683b263b372916265326132 box12112_18_gram623_run0_eq (box12112_18_gram623_run32_eq)

def box12112_18_gram623 : Tree 12 := .close 45 0xb1a4b432b132a132a2514251432151baa3b642a5b1a5b563a653b372a152a2b1a321b263b372a152b132a2b1a251a3414210a3b6b1a5b563b263b372b172439172857563b263b37293629271a1947683b263b372916265326132
private theorem box12112_18_gram623_checked : box12112_18_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram622_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram623_run (by decide +kernel)

private def box12112_18_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram622_right.bind (run row12112Orientation.signs 30 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b5637563b2637263b372b172a19476837183b2638163b362916265326132))).map Grid.toRows)
private def box12112_18_gram624_run0 : Option (Grid 12) := box12112_18_gram624_run0Rows.map Grid.ofRows
private theorem box12112_18_gram624_run0_eq : (box12112_18_gram622_right.bind (run row12112Orientation.signs 30 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b5637563b2637263b372b172a19476837183b2638163b362916265326132)) = box12112_18_gram624_run0 := by decide +kernel

private theorem box12112_18_gram624_run : box12112_18_gram622_right.bind (run row12112Orientation.signs 30 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b5637563b2637263b372b172a19476837183b2638163b362916265326132) = box12112_18_gram624_run0 :=
  box12112_18_gram624_run0_eq

def box12112_18_gram624 : Tree 12 := .close 30 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b5637563b2637263b372b172a19476837183b2638163b362916265326132
private theorem box12112_18_gram624_checked : box12112_18_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram622_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram624_run (by decide +kernel)

def box12112_18_gram622 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b3727285b263b37292717521b1607285728371837563b263b06381528132613251322130 3 6 (76300079227523) box12112_18_gram623 box12112_18_gram624
private theorem box12112_18_gram622_checked : box12112_18_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram618_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram622_run box12112_18_gram622_left_eq box12112_18_gram622_right_eq box12112_18_gram623_checked box12112_18_gram624_checked

def box12112_18_gram618 : Tree 12 := .split 0 0x0 2 3 (64156054037244) box12112_18_gram619 box12112_18_gram622
private theorem box12112_18_gram618_checked : box12112_18_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram614_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram618_run box12112_18_gram618_left_eq box12112_18_gram618_right_eq box12112_18_gram619_checked box12112_18_gram622_checked

def box12112_18_gram614 : Tree 12 := .split 6 0x513251207683506365326032 2 8 (-138304980232202) box12112_18_gram615 box12112_18_gram618
private theorem box12112_18_gram614_checked : box12112_18_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram613_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram614_run box12112_18_gram614_left_eq box12112_18_gram614_right_eq box12112_18_gram615_checked box12112_18_gram618_checked

private def box12112_18_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram613_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_18_gram625_run0 : Option (Grid 12) := box12112_18_gram625_run0Rows.map Grid.ofRows
private theorem box12112_18_gram625_run0_eq : (box12112_18_gram613_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_18_gram625_run0 := by decide +kernel

private theorem box12112_18_gram625_run : box12112_18_gram613_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_18_gram625_run0 :=
  box12112_18_gram625_run0_eq

private def box12112_18_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram625_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram625_left : Option (Grid 12) := box12112_18_gram625_leftRows.map Grid.ofRows
private theorem box12112_18_gram625_left_eq : splitChild? row12112Orientation.signs box12112_18_gram625_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram625_left := by decide +kernel

private def box12112_18_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram625_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram625_right : Option (Grid 12) := box12112_18_gram625_rightRows.map Grid.ofRows
private theorem box12112_18_gram625_right_eq : splitChild? row12112Orientation.signs box12112_18_gram625_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram625_right := by decide +kernel

private def box12112_18_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram625_left.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b263b372b263b372b362a28572857283b263))).map Grid.toRows)
private def box12112_18_gram626_run0 : Option (Grid 12) := box12112_18_gram626_run0Rows.map Grid.ofRows
private theorem box12112_18_gram626_run0_eq : (box12112_18_gram625_left.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b263b372b263b372b362a28572857283b263)) = box12112_18_gram626_run0 := by decide +kernel

private theorem box12112_18_gram626_run : box12112_18_gram625_left.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b263b372b263b372b362a28572857283b263) = box12112_18_gram626_run0 :=
  box12112_18_gram626_run0_eq

private def box12112_18_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram626_run0 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram626_left : Option (Grid 12) := box12112_18_gram626_leftRows.map Grid.ofRows
private theorem box12112_18_gram626_left_eq : splitChild? row12112Orientation.signs box12112_18_gram626_run0 0 0 2 3 (64156054037244) false = box12112_18_gram626_left := by decide +kernel

private def box12112_18_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram626_run0 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram626_right : Option (Grid 12) := box12112_18_gram626_rightRows.map Grid.ofRows
private theorem box12112_18_gram626_right_eq : splitChild? row12112Orientation.signs box12112_18_gram626_run0 0 0 2 3 (64156054037244) true = box12112_18_gram626_right := by decide +kernel

private def box12112_18_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram626_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b583b873b372b1729172b362a152b532a2b8a8b5728572b3b583b873b5637563b26376b2b372b3627285b263b372b3627532653251322130))).map Grid.toRows)
private def box12112_18_gram627_run0 : Option (Grid 12) := box12112_18_gram627_run0Rows.map Grid.ofRows
private theorem box12112_18_gram627_run0_eq : (box12112_18_gram626_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b583b873b372b1729172b362a152b532a2b8a8b5728572b3b583b873b5637563b26376b2b372b3627285b263b372b3627532653251322130)) = box12112_18_gram627_run0 := by decide +kernel

private theorem box12112_18_gram627_run : box12112_18_gram626_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b583b873b372b1729172b362a152b532a2b8a8b5728572b3b583b873b5637563b26376b2b372b3627285b263b372b3627532653251322130) = box12112_18_gram627_run0 :=
  box12112_18_gram627_run0_eq

def box12112_18_gram627 : Tree 12 := .close 31 0x51bab1a5a194b583b873b372b1729172b362a152b532a2b8a8b5728572b3b583b873b5637563b26376b2b372b3627285b263b372b3627532653251322130
private theorem box12112_18_gram627_checked : box12112_18_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram626_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram627_run (by decide +kernel)

private def box12112_18_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram626_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a1947583728371835183b2635382b372b362916281326132513292712130))).map Grid.toRows)
private def box12112_18_gram628_run0 : Option (Grid 12) := box12112_18_gram628_run0Rows.map Grid.ofRows
private theorem box12112_18_gram628_run0_eq : (box12112_18_gram626_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a1947583728371835183b2635382b372b362916281326132513292712130)) = box12112_18_gram628_run0 := by decide +kernel

private def box12112_18_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram628_run0.bind (run row12112Orientation.signs 5 0xb1a2b172a152a25151ba))).map Grid.toRows)
private def box12112_18_gram628_run32 : Option (Grid 12) := box12112_18_gram628_run32Rows.map Grid.ofRows
private theorem box12112_18_gram628_run32_eq : (box12112_18_gram628_run0.bind (run row12112Orientation.signs 5 0xb1a2b172a152a25151ba)) = box12112_18_gram628_run32 := by decide +kernel

private theorem box12112_18_gram628_run : box12112_18_gram626_right.bind (run row12112Orientation.signs 37 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a1947583728371835183b2635382b372b362916281326132513292712130) = box12112_18_gram628_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a1947583728371835183b2635382b372b362916281326132513292712130 box12112_18_gram628_run0_eq (box12112_18_gram628_run32_eq)

def box12112_18_gram628 : Tree 12 := .close 37 0xb1a2b172a152a25151baa2b7b1a572855183b563b2635382b372b172a17265328132a2518231a72175217285a1947583728371835183b2635382b372b362916281326132513292712130
private theorem box12112_18_gram628_checked : box12112_18_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram626_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram628_run (by decide +kernel)

def box12112_18_gram626 : Tree 12 := .split 14 0xb263b372b362b263b372b263b372b263b372b362a28572857283b263 2 3 (64156054037244) box12112_18_gram627 box12112_18_gram628
private theorem box12112_18_gram626_checked : box12112_18_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram625_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram626_run box12112_18_gram626_left_eq box12112_18_gram626_right_eq box12112_18_gram627_checked box12112_18_gram628_checked

private def box12112_18_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram625_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_18_gram629_run0 : Option (Grid 12) := box12112_18_gram629_run0Rows.map Grid.ofRows
private theorem box12112_18_gram629_run0_eq : (box12112_18_gram625_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b263b372b362b263b3727285b263)) = box12112_18_gram629_run0 := by decide +kernel

private theorem box12112_18_gram629_run : box12112_18_gram625_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b263b372b362b263b3727285b263) = box12112_18_gram629_run0 :=
  box12112_18_gram629_run0_eq

private def box12112_18_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram629_run0 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram629_left : Option (Grid 12) := box12112_18_gram629_leftRows.map Grid.ofRows
private theorem box12112_18_gram629_left_eq : splitChild? row12112Orientation.signs box12112_18_gram629_run0 0 0 2 3 (64156054037244) false = box12112_18_gram629_left := by decide +kernel

private def box12112_18_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram629_run0 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram629_right : Option (Grid 12) := box12112_18_gram629_rightRows.map Grid.ofRows
private theorem box12112_18_gram629_right_eq : splitChild? row12112Orientation.signs box12112_18_gram629_run0 0 0 2 3 (64156054037244) true = box12112_18_gram629_right := by decide +kernel

private def box12112_18_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram629_left.bind (run row12112Orientation.signs 22 0x51bab1a5a194b583b873b372b1729172b362a152b5327132a2b8a8b572b3b873b563b263b372b36251322130))).map Grid.toRows)
private def box12112_18_gram630_run0 : Option (Grid 12) := box12112_18_gram630_run0Rows.map Grid.ofRows
private theorem box12112_18_gram630_run0_eq : (box12112_18_gram629_left.bind (run row12112Orientation.signs 22 0x51bab1a5a194b583b873b372b1729172b362a152b5327132a2b8a8b572b3b873b563b263b372b36251322130)) = box12112_18_gram630_run0 := by decide +kernel

private theorem box12112_18_gram630_run : box12112_18_gram629_left.bind (run row12112Orientation.signs 22 0x51bab1a5a194b583b873b372b1729172b362a152b5327132a2b8a8b572b3b873b563b263b372b36251322130) = box12112_18_gram630_run0 :=
  box12112_18_gram630_run0_eq

def box12112_18_gram630 : Tree 12 := .close 22 0x51bab1a5a194b583b873b372b1729172b362a152b5327132a2b8a8b572b3b873b563b263b372b36251322130
private theorem box12112_18_gram630_checked : box12112_18_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram629_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram630_run (by decide +kernel)

private def box12112_18_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram629_right.bind (run row12112Orientation.signs 32 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532b4327132a2b14391a321421093b672b3b263b372b172b3629362b132a1327132a2b192714031b980a3b8a3b7728572b3b873b263b372b172b362b13271324391a7217521728572b3b263b063b372b36293629271a25175217285a19471837563b263726381634253b372b3629162b06290628152653261325132603292712130))).map Grid.toRows)
private def box12112_18_gram631_run0 : Option (Grid 12) := box12112_18_gram631_run0Rows.map Grid.ofRows
private theorem box12112_18_gram631_run0_eq : (box12112_18_gram629_right.bind (run row12112Orientation.signs 32 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532b4327132a2b14391a321421093b672b3b263b372b172b3629362b132a1327132a2b192714031b980a3b8a3b7728572b3b873b263b372b172b362b13271324391a7217521728572b3b263b063b372b36293629271a25175217285a19471837563b263726381634253b372b3629162b06290628152653261325132603292712130)) = box12112_18_gram631_run0 := by decide +kernel

private def box12112_18_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram631_run0.bind (run row12112Orientation.signs 32 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532b4327132a2b14391a321421093b672b3b263b372b172b3629362b132a1327132a2b192714031b980a3b8a3b7728572b3b873b263b372b172b362b13271324391))).map Grid.toRows)
private def box12112_18_gram631_run32 : Option (Grid 12) := box12112_18_gram631_run32Rows.map Grid.ofRows
private theorem box12112_18_gram631_run32_eq : (box12112_18_gram631_run0.bind (run row12112Orientation.signs 32 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532b4327132a2b14391a321421093b672b3b263b372b172b3629362b132a1327132a2b192714031b980a3b8a3b7728572b3b873b263b372b172b362b13271324391)) = box12112_18_gram631_run32 := by decide +kernel

private def box12112_18_gram631_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram631_run32.bind (run row12112Orientation.signs 16 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532))).map Grid.toRows)
private def box12112_18_gram631_run64 : Option (Grid 12) := box12112_18_gram631_run64Rows.map Grid.ofRows
private theorem box12112_18_gram631_run64_eq : (box12112_18_gram631_run32.bind (run row12112Orientation.signs 16 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532)) = box12112_18_gram631_run64 := by decide +kernel

private theorem box12112_18_gram631_run : box12112_18_gram629_right.bind (run row12112Orientation.signs 80 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532b4327132a2b14391a321421093b672b3b263b372b172b3629362b132a1327132a2b192714031b980a3b8a3b7728572b3b873b263b372b172b362b13271324391a7217521728572b3b263b063b372b36293629271a25175217285a19471837563b263726381634253b372b3629162b06290628152653261325132603292712130) = box12112_18_gram631_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532b4327132a2b14391a321421093b672b3b263b372b172b3629362b132a1327132a2b192714031b980a3b8a3b7728572b3b873b263b372b172b362b13271324391a7217521728572b3b263b063b372b36293629271a25175217285a19471837563b263726381634253b372b3629162b06290628152653261325132603292712130 box12112_18_gram631_run0_eq (run_from_eq row12112Orientation.signs 32 16 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532b4327132a2b14391a321421093b672b3b263b372b172b3629362b132a1327132a2b192714031b980a3b8a3b7728572b3b873b263b372b172b362b13271324391 box12112_18_gram631_run32_eq (box12112_18_gram631_run64_eq))

def box12112_18_gram631 : Tree 12 := .close 80 0xb142b43242b1425154ba51ba42a5b1a4a2b3b563b263b372b172b362a152b532b4327132a2b14391a321421093b672b3b263b372b172b3629362b132a1327132a2b192714031b980a3b8a3b7728572b3b873b263b372b172b362b13271324391a7217521728572b3b263b063b372b36293629271a25175217285a19471837563b263726381634253b372b3629162b06290628152653261325132603292712130
private theorem box12112_18_gram631_checked : box12112_18_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram629_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram631_run (by decide +kernel)

def box12112_18_gram629 : Tree 12 := .split 22 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b263b372b362b263b3727285b263 2 3 (64156054037244) box12112_18_gram630 box12112_18_gram631
private theorem box12112_18_gram629_checked : box12112_18_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram625_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram629_run box12112_18_gram629_left_eq box12112_18_gram629_right_eq box12112_18_gram630_checked box12112_18_gram631_checked

def box12112_18_gram625 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-138304980232202) box12112_18_gram626 box12112_18_gram629
private theorem box12112_18_gram625_checked : box12112_18_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram613_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram625_run box12112_18_gram625_left_eq box12112_18_gram625_right_eq box12112_18_gram626_checked box12112_18_gram629_checked

def box12112_18_gram613 : Tree 12 := .split 1 0x2130 3 6 (88208937866328) box12112_18_gram614 box12112_18_gram625
private theorem box12112_18_gram613_checked : box12112_18_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram605_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram613_run box12112_18_gram613_left_eq box12112_18_gram613_right_eq box12112_18_gram614_checked box12112_18_gram625_checked

def box12112_18_gram605 : Tree 12 := .split 1 0x6582 2 3 (50543171645467) box12112_18_gram606 box12112_18_gram613
theorem box12112_18_gram605_checked : box12112_18_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram593_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram605_run box12112_18_gram605_left_eq box12112_18_gram605_right_eq box12112_18_gram606_checked box12112_18_gram613_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
