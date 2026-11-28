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
private def box12112_17_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram528_right.bind (run row12112Orientation.signs 4 0x7683b26350636032))).map Grid.toRows)
private def box12112_17_gram552_run0 : Option (Grid 12) := box12112_17_gram552_run0Rows.map Grid.ofRows
private theorem box12112_17_gram552_run0_eq : (box12112_17_gram528_right.bind (run row12112Orientation.signs 4 0x7683b26350636032)) = box12112_17_gram552_run0 := by decide +kernel

private theorem box12112_17_gram552_run : box12112_17_gram528_right.bind (run row12112Orientation.signs 4 0x7683b26350636032) = box12112_17_gram552_run0 :=
  box12112_17_gram552_run0_eq

private def box12112_17_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram552_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram552_left : Option (Grid 12) := box12112_17_gram552_leftRows.map Grid.ofRows
private theorem box12112_17_gram552_left_eq : splitChild? row12112Orientation.signs box12112_17_gram552_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram552_left := by decide +kernel

private def box12112_17_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram552_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram552_right : Option (Grid 12) := box12112_17_gram552_rightRows.map Grid.ofRows
private theorem box12112_17_gram552_right_eq : splitChild? row12112Orientation.signs box12112_17_gram552_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram552_right := by decide +kernel

private def box12112_17_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram552_left.bind (run row12112Orientation.signs 8 0x72859172752172857521728575217283))).map Grid.toRows)
private def box12112_17_gram553_run0 : Option (Grid 12) := box12112_17_gram553_run0Rows.map Grid.ofRows
private theorem box12112_17_gram553_run0_eq : (box12112_17_gram552_left.bind (run row12112Orientation.signs 8 0x72859172752172857521728575217283)) = box12112_17_gram553_run0 := by decide +kernel

private theorem box12112_17_gram553_run : box12112_17_gram552_left.bind (run row12112Orientation.signs 8 0x72859172752172857521728575217283) = box12112_17_gram553_run0 :=
  box12112_17_gram553_run0_eq

private def box12112_17_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram553_run0 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram553_left : Option (Grid 12) := box12112_17_gram553_leftRows.map Grid.ofRows
private theorem box12112_17_gram553_left_eq : splitChild? row12112Orientation.signs box12112_17_gram553_run0 0 0 2 3 (64011442426672) false = box12112_17_gram553_left := by decide +kernel

private def box12112_17_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram553_run0 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram553_right : Option (Grid 12) := box12112_17_gram553_rightRows.map Grid.ofRows
private theorem box12112_17_gram553_right_eq : splitChild? row12112Orientation.signs box12112_17_gram553_run0 0 0 2 3 (64011442426672) true = box12112_17_gram553_right := by decide +kernel

private def box12112_17_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram553_left.bind (run row12112Orientation.signs 32 0x51a4a1949183a1b29362a1528152b132a2b192715461a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b132b263b3727285b263b372b263b3727521b160728572837183b263b063b3728152753265328132613251322130))).map Grid.toRows)
private def box12112_17_gram554_run0 : Option (Grid 12) := box12112_17_gram554_run0Rows.map Grid.ofRows
private theorem box12112_17_gram554_run0_eq : (box12112_17_gram553_left.bind (run row12112Orientation.signs 32 0x51a4a1949183a1b29362a1528152b132a2b192715461a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b132b263b3727285b263b372b263b3727521b160728572837183b263b063b3728152753265328132613251322130)) = box12112_17_gram554_run0 := by decide +kernel

private def box12112_17_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram554_run0.bind (run row12112Orientation.signs 17 0x51a4a1949183a1b29362a1528152b132a2b192715461a25151bab1a5b563b263b372))).map Grid.toRows)
private def box12112_17_gram554_run32 : Option (Grid 12) := box12112_17_gram554_run32Rows.map Grid.ofRows
private theorem box12112_17_gram554_run32_eq : (box12112_17_gram554_run0.bind (run row12112Orientation.signs 17 0x51a4a1949183a1b29362a1528152b132a2b192715461a25151bab1a5b563b263b372)) = box12112_17_gram554_run32 := by decide +kernel

private theorem box12112_17_gram554_run : box12112_17_gram553_left.bind (run row12112Orientation.signs 49 0x51a4a1949183a1b29362a1528152b132a2b192715461a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b132b263b3727285b263b372b263b3727521b160728572837183b263b063b3728152753265328132613251322130) = box12112_17_gram554_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x51a4a1949183a1b29362a1528152b132a2b192715461a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b132b263b3727285b263b372b263b3727521b160728572837183b263b063b3728152753265328132613251322130 box12112_17_gram554_run0_eq (box12112_17_gram554_run32_eq)

def box12112_17_gram554 : Tree 12 := .close 49 0x51a4a1949183a1b29362a1528152b132a2b192715461a25151bab1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b132b263b3727285b263b372b263b3727521b160728572837183b263b063b3728152753265328132613251322130
private theorem box12112_17_gram554_checked : box12112_17_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram553_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram554_run (by decide +kernel)

private def box12112_17_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram553_right.bind (run row12112Orientation.signs 32 0xb172b142b43271324381728142818461b2618231869032808130613063206098b387829680969286908671838692b1729062b83286328132849192719071823170314210b387928672857283918371838673b2639362b16281528052b8328632763275328132513270326032503292712130))).map Grid.toRows)
private def box12112_17_gram555_run0 : Option (Grid 12) := box12112_17_gram555_run0Rows.map Grid.ofRows
private theorem box12112_17_gram555_run0_eq : (box12112_17_gram553_right.bind (run row12112Orientation.signs 32 0xb172b142b43271324381728142818461b2618231869032808130613063206098b387829680969286908671838692b1729062b83286328132849192719071823170314210b387928672857283918371838673b2639362b16281528052b8328632763275328132513270326032503292712130)) = box12112_17_gram555_run0 := by decide +kernel

private def box12112_17_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram555_run0.bind (run row12112Orientation.signs 25 0xb172b142b43271324381728142818461b2618231869032808130613063206098b387829680969286908671838692b1729062))).map Grid.toRows)
private def box12112_17_gram555_run32 : Option (Grid 12) := box12112_17_gram555_run32Rows.map Grid.ofRows
private theorem box12112_17_gram555_run32_eq : (box12112_17_gram555_run0.bind (run row12112Orientation.signs 25 0xb172b142b43271324381728142818461b2618231869032808130613063206098b387829680969286908671838692b1729062)) = box12112_17_gram555_run32 := by decide +kernel

private theorem box12112_17_gram555_run : box12112_17_gram553_right.bind (run row12112Orientation.signs 57 0xb172b142b43271324381728142818461b2618231869032808130613063206098b387829680969286908671838692b1729062b83286328132849192719071823170314210b387928672857283918371838673b2639362b16281528052b8328632763275328132513270326032503292712130) = box12112_17_gram555_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb172b142b43271324381728142818461b2618231869032808130613063206098b387829680969286908671838692b1729062b83286328132849192719071823170314210b387928672857283918371838673b2639362b16281528052b8328632763275328132513270326032503292712130 box12112_17_gram555_run0_eq (box12112_17_gram555_run32_eq)

def box12112_17_gram555 : Tree 12 := .close 57 0xb172b142b43271324381728142818461b2618231869032808130613063206098b387829680969286908671838692b1729062b83286328132849192719071823170314210b387928672857283918371838673b2639362b16281528052b8328632763275328132513270326032503292712130
private theorem box12112_17_gram555_checked : box12112_17_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram553_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram555_run (by decide +kernel)

def box12112_17_gram553 : Tree 12 := .split 8 0x72859172752172857521728575217283 2 3 (64011442426672) box12112_17_gram554 box12112_17_gram555
private theorem box12112_17_gram553_checked : box12112_17_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram552_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram553_run box12112_17_gram553_left_eq box12112_17_gram553_right_eq box12112_17_gram554_checked box12112_17_gram555_checked

private def box12112_17_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram552_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_17_gram556_run0 : Option (Grid 12) := box12112_17_gram556_run0Rows.map Grid.ofRows
private theorem box12112_17_gram556_run0_eq : (box12112_17_gram552_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_17_gram556_run0 := by decide +kernel

private theorem box12112_17_gram556_run : box12112_17_gram552_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_17_gram556_run0 :=
  box12112_17_gram556_run0_eq

private def box12112_17_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram556_run0 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram556_left : Option (Grid 12) := box12112_17_gram556_leftRows.map Grid.ofRows
private theorem box12112_17_gram556_left_eq : splitChild? row12112Orientation.signs box12112_17_gram556_run0 0 0 2 3 (64011442426672) false = box12112_17_gram556_left := by decide +kernel

private def box12112_17_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram556_run0 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram556_right : Option (Grid 12) := box12112_17_gram556_rightRows.map Grid.ofRows
private theorem box12112_17_gram556_right_eq : splitChild? row12112Orientation.signs box12112_17_gram556_run0 0 0 2 3 (64011442426672) true = box12112_17_gram556_right := by decide +kernel

private def box12112_17_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram556_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b3729271728572837563b263b1628152653251322130))).map Grid.toRows)
private def box12112_17_gram557_run0 : Option (Grid 12) := box12112_17_gram557_run0Rows.map Grid.ofRows
private theorem box12112_17_gram557_run0_eq : (box12112_17_gram556_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b3729271728572837563b263b1628152653251322130)) = box12112_17_gram557_run0 := by decide +kernel

private theorem box12112_17_gram557_run : box12112_17_gram556_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b3729271728572837563b263b1628152653251322130) = box12112_17_gram557_run0 :=
  box12112_17_gram557_run0_eq

private def box12112_17_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram557_run0 0 0 3 6 (52111280490072) false).map Grid.toRows)
private def box12112_17_gram557_left : Option (Grid 12) := box12112_17_gram557_leftRows.map Grid.ofRows
private theorem box12112_17_gram557_left_eq : splitChild? row12112Orientation.signs box12112_17_gram557_run0 0 0 3 6 (52111280490072) false = box12112_17_gram557_left := by decide +kernel

private def box12112_17_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram557_run0 0 0 3 6 (52111280490072) true).map Grid.toRows)
private def box12112_17_gram557_right : Option (Grid 12) := box12112_17_gram557_rightRows.map Grid.ofRows
private theorem box12112_17_gram557_right_eq : splitChild? row12112Orientation.signs box12112_17_gram557_run0 0 0 3 6 (52111280490072) true = box12112_17_gram557_right := by decide +kernel

private def box12112_17_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram557_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b37272857563b2637683816365326132))).map Grid.toRows)
private def box12112_17_gram558_run0 : Option (Grid 12) := box12112_17_gram558_run0Rows.map Grid.ofRows
private theorem box12112_17_gram558_run0_eq : (box12112_17_gram557_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b37272857563b2637683816365326132)) = box12112_17_gram558_run0 := by decide +kernel

private theorem box12112_17_gram558_run : box12112_17_gram557_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b37272857563b2637683816365326132) = box12112_17_gram558_run0 :=
  box12112_17_gram558_run0_eq

private def box12112_17_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram558_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram558_left : Option (Grid 12) := box12112_17_gram558_leftRows.map Grid.ofRows
private theorem box12112_17_gram558_left_eq : splitChild? row12112Orientation.signs box12112_17_gram558_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram558_left := by decide +kernel

private def box12112_17_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram558_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram558_right : Option (Grid 12) := box12112_17_gram558_rightRows.map Grid.ofRows
private theorem box12112_17_gram558_right_eq : splitChild? row12112Orientation.signs box12112_17_gram558_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram558_right := by decide +kernel

private def box12112_17_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram558_left.bind (run row12112Orientation.signs 4 0xb263b37272857283))).map Grid.toRows)
private def box12112_17_gram559_run0 : Option (Grid 12) := box12112_17_gram559_run0Rows.map Grid.ofRows
private theorem box12112_17_gram559_run0_eq : (box12112_17_gram558_left.bind (run row12112Orientation.signs 4 0xb263b37272857283)) = box12112_17_gram559_run0 := by decide +kernel

private theorem box12112_17_gram559_run : box12112_17_gram558_left.bind (run row12112Orientation.signs 4 0xb263b37272857283) = box12112_17_gram559_run0 :=
  box12112_17_gram559_run0_eq

private def box12112_17_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram559_run0 0 0 2 3 (57138531720175) false).map Grid.toRows)
private def box12112_17_gram559_left : Option (Grid 12) := box12112_17_gram559_leftRows.map Grid.ofRows
private theorem box12112_17_gram559_left_eq : splitChild? row12112Orientation.signs box12112_17_gram559_run0 0 0 2 3 (57138531720175) false = box12112_17_gram559_left := by decide +kernel

private def box12112_17_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram559_run0 0 0 2 3 (57138531720175) true).map Grid.toRows)
private def box12112_17_gram559_right : Option (Grid 12) := box12112_17_gram559_rightRows.map Grid.ofRows
private theorem box12112_17_gram559_right_eq : splitChild? row12112Orientation.signs box12112_17_gram559_run0 0 0 2 3 (57138531720175) true = box12112_17_gram559_right := by decide +kernel

private def box12112_17_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram559_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130))).map Grid.toRows)
private def box12112_17_gram560_run0 : Option (Grid 12) := box12112_17_gram560_run0Rows.map Grid.ofRows
private theorem box12112_17_gram560_run0_eq : (box12112_17_gram559_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130)) = box12112_17_gram560_run0 := by decide +kernel

private theorem box12112_17_gram560_run : box12112_17_gram559_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130) = box12112_17_gram560_run0 :=
  box12112_17_gram560_run0_eq

def box12112_17_gram560 : Tree 12 := .close 8 0xb1a5a194b5639162b132613251322130
private theorem box12112_17_gram560_checked : box12112_17_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram559_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram560_run (by decide +kernel)

private def box12112_17_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram559_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_17_gram561_run0 : Option (Grid 12) := box12112_17_gram561_run0Rows.map Grid.ofRows
private theorem box12112_17_gram561_run0_eq : (box12112_17_gram559_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563b37293626532b132813251322130)) = box12112_17_gram561_run0 := by decide +kernel

private theorem box12112_17_gram561_run : box12112_17_gram559_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563b37293626532b132813251322130) = box12112_17_gram561_run0 :=
  box12112_17_gram561_run0_eq

def box12112_17_gram561 : Tree 12 := .close 11 0xb1a5a1949183b563b37293626532b132813251322130
private theorem box12112_17_gram561_checked : box12112_17_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram559_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram561_run (by decide +kernel)

def box12112_17_gram559 : Tree 12 := .split 4 0xb263b37272857283 2 3 (57138531720175) box12112_17_gram560 box12112_17_gram561
private theorem box12112_17_gram559_checked : box12112_17_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram558_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram559_run box12112_17_gram559_left_eq box12112_17_gram559_right_eq box12112_17_gram560_checked box12112_17_gram561_checked

private def box12112_17_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram558_right.bind (run row12112Orientation.signs 12 0x217371b2b1a5a1947283b563b263538291825182b3728132))).map Grid.toRows)
private def box12112_17_gram562_run0 : Option (Grid 12) := box12112_17_gram562_run0Rows.map Grid.ofRows
private theorem box12112_17_gram562_run0_eq : (box12112_17_gram558_right.bind (run row12112Orientation.signs 12 0x217371b2b1a5a1947283b563b263538291825182b3728132)) = box12112_17_gram562_run0 := by decide +kernel

private theorem box12112_17_gram562_run : box12112_17_gram558_right.bind (run row12112Orientation.signs 12 0x217371b2b1a5a1947283b563b263538291825182b3728132) = box12112_17_gram562_run0 :=
  box12112_17_gram562_run0_eq

def box12112_17_gram562 : Tree 12 := .close 12 0x217371b2b1a5a1947283b563b263538291825182b3728132
private theorem box12112_17_gram562_checked : box12112_17_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram558_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram562_run (by decide +kernel)

def box12112_17_gram558 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b37272857563b2637683816365326132 2 8 (-126464569001376) box12112_17_gram559 box12112_17_gram562
private theorem box12112_17_gram558_checked : box12112_17_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram557_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram558_run box12112_17_gram558_left_eq box12112_17_gram558_right_eq box12112_17_gram559_checked box12112_17_gram562_checked

private def box12112_17_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram557_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37272857563b2637263b3727285a19476837563b263b372916265326132))).map Grid.toRows)
private def box12112_17_gram563_run0 : Option (Grid 12) := box12112_17_gram563_run0Rows.map Grid.ofRows
private theorem box12112_17_gram563_run0_eq : (box12112_17_gram557_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37272857563b2637263b3727285a19476837563b263b372916265326132)) = box12112_17_gram563_run0 := by decide +kernel

private def box12112_17_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram563_run0.bind (run row12112Orientation.signs 3 0x51a4a1b2a152))).map Grid.toRows)
private def box12112_17_gram563_run32 : Option (Grid 12) := box12112_17_gram563_run32Rows.map Grid.ofRows
private theorem box12112_17_gram563_run32_eq : (box12112_17_gram563_run0.bind (run row12112Orientation.signs 3 0x51a4a1b2a152)) = box12112_17_gram563_run32 := by decide +kernel

private theorem box12112_17_gram563_run : box12112_17_gram557_right.bind (run row12112Orientation.signs 35 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37272857563b2637263b3727285a19476837563b263b372916265326132) = box12112_17_gram563_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37272857563b2637263b3727285a19476837563b263b372916265326132 box12112_17_gram563_run0_eq (box12112_17_gram563_run32_eq)

def box12112_17_gram563 : Tree 12 := .close 35 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b37272857563b2637263b3727285a19476837563b263b372916265326132
private theorem box12112_17_gram563_checked : box12112_17_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram557_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram563_run (by decide +kernel)

def box12112_17_gram557 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b3729271728572837563b263b1628152653251322130 3 6 (52111280490072) box12112_17_gram558 box12112_17_gram563
private theorem box12112_17_gram557_checked : box12112_17_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram556_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram557_run box12112_17_gram557_left_eq box12112_17_gram557_right_eq box12112_17_gram558_checked box12112_17_gram563_checked

private def box12112_17_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram556_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_17_gram564_run0 : Option (Grid 12) := box12112_17_gram564_run0Rows.map Grid.ofRows
private theorem box12112_17_gram564_run0_eq : (box12112_17_gram556_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130)) = box12112_17_gram564_run0 := by decide +kernel

private theorem box12112_17_gram564_run : box12112_17_gram556_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130) = box12112_17_gram564_run0 :=
  box12112_17_gram564_run0_eq

private def box12112_17_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram564_run0 0 0 3 6 (52111280490072) false).map Grid.toRows)
private def box12112_17_gram564_left : Option (Grid 12) := box12112_17_gram564_leftRows.map Grid.ofRows
private theorem box12112_17_gram564_left_eq : splitChild? row12112Orientation.signs box12112_17_gram564_run0 0 0 3 6 (52111280490072) false = box12112_17_gram564_left := by decide +kernel

private def box12112_17_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram564_run0 0 0 3 6 (52111280490072) true).map Grid.toRows)
private def box12112_17_gram564_right : Option (Grid 12) := box12112_17_gram564_rightRows.map Grid.ofRows
private theorem box12112_17_gram564_right_eq : splitChild? row12112Orientation.signs box12112_17_gram564_run0 0 0 3 6 (52111280490072) true = box12112_17_gram564_right := by decide +kernel

private def box12112_17_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram564_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292716532))).map Grid.toRows)
private def box12112_17_gram565_run0 : Option (Grid 12) := box12112_17_gram565_run0Rows.map Grid.ofRows
private theorem box12112_17_gram565_run0_eq : (box12112_17_gram564_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292716532)) = box12112_17_gram565_run0 := by decide +kernel

private theorem box12112_17_gram565_run : box12112_17_gram564_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292716532) = box12112_17_gram565_run0 :=
  box12112_17_gram565_run0_eq

private def box12112_17_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram565_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram565_left : Option (Grid 12) := box12112_17_gram565_leftRows.map Grid.ofRows
private theorem box12112_17_gram565_left_eq : splitChild? row12112Orientation.signs box12112_17_gram565_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram565_left := by decide +kernel

private def box12112_17_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram565_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram565_right : Option (Grid 12) := box12112_17_gram565_rightRows.map Grid.ofRows
private theorem box12112_17_gram565_right_eq : splitChild? row12112Orientation.signs box12112_17_gram565_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram565_right := by decide +kernel

private def box12112_17_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram565_left.bind (run row12112Orientation.signs 32 0xb172b142b43242b14351425154ba51bab1a4b563b263b372b172a152b432a2b14391b321b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_17_gram566_run0 : Option (Grid 12) := box12112_17_gram566_run0Rows.map Grid.ofRows
private theorem box12112_17_gram566_run0_eq : (box12112_17_gram565_left.bind (run row12112Orientation.signs 32 0xb172b142b43242b14351425154ba51bab1a4b563b263b372b172a152b432a2b14391b321b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132)) = box12112_17_gram566_run0 := by decide +kernel

private def box12112_17_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram566_run0.bind (run row12112Orientation.signs 5 0xb172b142b43242b14351))).map Grid.toRows)
private def box12112_17_gram566_run32 : Option (Grid 12) := box12112_17_gram566_run32Rows.map Grid.ofRows
private theorem box12112_17_gram566_run32_eq : (box12112_17_gram566_run0.bind (run row12112Orientation.signs 5 0xb172b142b43242b14351)) = box12112_17_gram566_run32 := by decide +kernel

private theorem box12112_17_gram566_run : box12112_17_gram565_left.bind (run row12112Orientation.signs 37 0xb172b142b43242b14351425154ba51bab1a4b563b263b372b172a152b432a2b14391b321b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132) = box12112_17_gram566_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb172b142b43242b14351425154ba51bab1a4b563b263b372b172a152b432a2b14391b321b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132 box12112_17_gram566_run0_eq (box12112_17_gram566_run32_eq)

def box12112_17_gram566 : Tree 12 := .close 37 0xb172b142b43242b14351425154ba51bab1a4b563b263b372b172a152b432a2b14391b321b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132
private theorem box12112_17_gram566_checked : box12112_17_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram565_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram566_run (by decide +kernel)

private def box12112_17_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram565_right.bind (run row12112Orientation.signs 11 0xb263b3724031b263b372439172859183718381528132))).map Grid.toRows)
private def box12112_17_gram567_run0 : Option (Grid 12) := box12112_17_gram567_run0Rows.map Grid.ofRows
private theorem box12112_17_gram567_run0_eq : (box12112_17_gram565_right.bind (run row12112Orientation.signs 11 0xb263b3724031b263b372439172859183718381528132)) = box12112_17_gram567_run0 := by decide +kernel

private theorem box12112_17_gram567_run : box12112_17_gram565_right.bind (run row12112Orientation.signs 11 0xb263b3724031b263b372439172859183718381528132) = box12112_17_gram567_run0 :=
  box12112_17_gram567_run0_eq

private def box12112_17_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram567_run0 0 0 2 3 (70884353133169) false).map Grid.toRows)
private def box12112_17_gram567_left : Option (Grid 12) := box12112_17_gram567_leftRows.map Grid.ofRows
private theorem box12112_17_gram567_left_eq : splitChild? row12112Orientation.signs box12112_17_gram567_run0 0 0 2 3 (70884353133169) false = box12112_17_gram567_left := by decide +kernel

private def box12112_17_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram567_run0 0 0 2 3 (70884353133169) true).map Grid.toRows)
private def box12112_17_gram567_right : Option (Grid 12) := box12112_17_gram567_rightRows.map Grid.ofRows
private theorem box12112_17_gram567_right_eq : splitChild? row12112Orientation.signs box12112_17_gram567_run0 0 0 2 3 (70884353133169) true = box12112_17_gram567_right := by decide +kernel

private def box12112_17_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram567_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b563b2635382b3729362815265325132))).map Grid.toRows)
private def box12112_17_gram568_run0 : Option (Grid 12) := box12112_17_gram568_run0Rows.map Grid.ofRows
private theorem box12112_17_gram568_run0_eq : (box12112_17_gram567_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b563b2635382b3729362815265325132)) = box12112_17_gram568_run0 := by decide +kernel

private theorem box12112_17_gram568_run : box12112_17_gram567_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b563b2635382b3729362815265325132) = box12112_17_gram568_run0 :=
  box12112_17_gram568_run0_eq

def box12112_17_gram568 : Tree 12 := .close 14 0x21b7b1a5a194728391837183b563b2635382b3729362815265325132
private theorem box12112_17_gram568_checked : box12112_17_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram567_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram568_run (by decide +kernel)

private def box12112_17_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram567_right.bind (run row12112Orientation.signs 31 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a57285a194728391837183b563b2634253b372b17293628152653281325132927175212130))).map Grid.toRows)
private def box12112_17_gram569_run0 : Option (Grid 12) := box12112_17_gram569_run0Rows.map Grid.ofRows
private theorem box12112_17_gram569_run0_eq : (box12112_17_gram567_right.bind (run row12112Orientation.signs 31 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a57285a194728391837183b563b2634253b372b17293628152653281325132927175212130)) = box12112_17_gram569_run0 := by decide +kernel

private theorem box12112_17_gram569_run : box12112_17_gram567_right.bind (run row12112Orientation.signs 31 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a57285a194728391837183b563b2634253b372b17293628152653281325132927175212130) = box12112_17_gram569_run0 :=
  box12112_17_gram569_run0_eq

def box12112_17_gram569 : Tree 12 := .close 31 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a57285a194728391837183b563b2634253b372b17293628152653281325132927175212130
private theorem box12112_17_gram569_checked : box12112_17_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram567_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram569_run (by decide +kernel)

def box12112_17_gram567 : Tree 12 := .split 11 0xb263b3724031b263b372439172859183718381528132 2 3 (70884353133169) box12112_17_gram568 box12112_17_gram569
private theorem box12112_17_gram567_checked : box12112_17_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram565_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram567_run box12112_17_gram567_left_eq box12112_17_gram567_right_eq box12112_17_gram568_checked box12112_17_gram569_checked

def box12112_17_gram565 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292716532 2 8 (-126464569001376) box12112_17_gram566 box12112_17_gram567
private theorem box12112_17_gram565_checked : box12112_17_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram564_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram565_run box12112_17_gram565_left_eq box12112_17_gram565_right_eq box12112_17_gram566_checked box12112_17_gram567_checked

private def box12112_17_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram564_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532))).map Grid.toRows)
private def box12112_17_gram570_run0 : Option (Grid 12) := box12112_17_gram570_run0Rows.map Grid.ofRows
private theorem box12112_17_gram570_run0_eq : (box12112_17_gram564_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532)) = box12112_17_gram570_run0 := by decide +kernel

private theorem box12112_17_gram570_run : box12112_17_gram564_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532) = box12112_17_gram570_run0 :=
  box12112_17_gram570_run0_eq

private def box12112_17_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram570_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram570_left : Option (Grid 12) := box12112_17_gram570_leftRows.map Grid.ofRows
private theorem box12112_17_gram570_left_eq : splitChild? row12112Orientation.signs box12112_17_gram570_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram570_left := by decide +kernel

private def box12112_17_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram570_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram570_right : Option (Grid 12) := box12112_17_gram570_rightRows.map Grid.ofRows
private theorem box12112_17_gram570_right_eq : splitChild? row12112Orientation.signs box12112_17_gram570_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram570_right := by decide +kernel

private def box12112_17_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram570_left.bind (run row12112Orientation.signs 26 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b263b372b17281528132))).map Grid.toRows)
private def box12112_17_gram571_run0 : Option (Grid 12) := box12112_17_gram571_run0Rows.map Grid.ofRows
private theorem box12112_17_gram571_run0_eq : (box12112_17_gram570_left.bind (run row12112Orientation.signs 26 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b263b372b17281528132)) = box12112_17_gram571_run0 := by decide +kernel

private theorem box12112_17_gram571_run : box12112_17_gram570_left.bind (run row12112Orientation.signs 26 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b263b372b17281528132) = box12112_17_gram571_run0 :=
  box12112_17_gram571_run0_eq

def box12112_17_gram571 : Tree 12 := .close 26 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b263b372b17281528132
private theorem box12112_17_gram571_checked : box12112_17_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram570_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram571_run (by decide +kernel)

private def box12112_17_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram570_right.bind (run row12112Orientation.signs 8 0xb3727285b263b3727521728571838152))).map Grid.toRows)
private def box12112_17_gram572_run0 : Option (Grid 12) := box12112_17_gram572_run0Rows.map Grid.ofRows
private theorem box12112_17_gram572_run0_eq : (box12112_17_gram570_right.bind (run row12112Orientation.signs 8 0xb3727285b263b3727521728571838152)) = box12112_17_gram572_run0 := by decide +kernel

private theorem box12112_17_gram572_run : box12112_17_gram570_right.bind (run row12112Orientation.signs 8 0xb3727285b263b3727521728571838152) = box12112_17_gram572_run0 :=
  box12112_17_gram572_run0_eq

private def box12112_17_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram572_run0 0 0 2 3 (70884353133169) false).map Grid.toRows)
private def box12112_17_gram572_left : Option (Grid 12) := box12112_17_gram572_leftRows.map Grid.ofRows
private theorem box12112_17_gram572_left_eq : splitChild? row12112Orientation.signs box12112_17_gram572_run0 0 0 2 3 (70884353133169) false = box12112_17_gram572_left := by decide +kernel

private def box12112_17_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram572_run0 0 0 2 3 (70884353133169) true).map Grid.toRows)
private def box12112_17_gram572_right : Option (Grid 12) := box12112_17_gram572_rightRows.map Grid.ofRows
private theorem box12112_17_gram572_right_eq : splitChild? row12112Orientation.signs box12112_17_gram572_run0 0 0 2 3 (70884353133169) true = box12112_17_gram572_right := by decide +kernel

private def box12112_17_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram572_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b2635382b3729162653261325132))).map Grid.toRows)
private def box12112_17_gram573_run0 : Option (Grid 12) := box12112_17_gram573_run0Rows.map Grid.ofRows
private theorem box12112_17_gram573_run0_eq : (box12112_17_gram572_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b2635382b3729162653261325132)) = box12112_17_gram573_run0 := by decide +kernel

private theorem box12112_17_gram573_run : box12112_17_gram572_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b2635382b3729162653261325132) = box12112_17_gram573_run0 :=
  box12112_17_gram573_run0_eq

def box12112_17_gram573 : Tree 12 := .close 12 0x21b7b1a5a1947283b563b2635382b3729162653261325132
private theorem box12112_17_gram573_checked : box12112_17_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram573_run (by decide +kernel)

private def box12112_17_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram572_right.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b26391626532b132613251322130))).map Grid.toRows)
private def box12112_17_gram574_run0 : Option (Grid 12) := box12112_17_gram574_run0Rows.map Grid.ofRows
private theorem box12112_17_gram574_run0_eq : (box12112_17_gram572_right.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b26391626532b132613251322130)) = box12112_17_gram574_run0 := by decide +kernel

private theorem box12112_17_gram574_run : box12112_17_gram572_right.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b26391626532b132613251322130) = box12112_17_gram574_run0 :=
  box12112_17_gram574_run0_eq

def box12112_17_gram574 : Tree 12 := .close 15 0xb1a2a152a2b1a25151bab1a5a194b563b26391626532b132613251322130
private theorem box12112_17_gram574_checked : box12112_17_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram574_run (by decide +kernel)

def box12112_17_gram572 : Tree 12 := .split 8 0xb3727285b263b3727521728571838152 2 3 (70884353133169) box12112_17_gram573 box12112_17_gram574
private theorem box12112_17_gram572_checked : box12112_17_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram570_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram572_run box12112_17_gram572_left_eq box12112_17_gram572_right_eq box12112_17_gram573_checked box12112_17_gram574_checked

def box12112_17_gram570 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532 2 8 (-126464569001376) box12112_17_gram571 box12112_17_gram572
private theorem box12112_17_gram570_checked : box12112_17_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram564_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram570_run box12112_17_gram570_left_eq box12112_17_gram570_right_eq box12112_17_gram571_checked box12112_17_gram572_checked

def box12112_17_gram564 : Tree 12 := .split 12 0x7285752172857521728371834253b1628152813251322130 3 6 (52111280490072) box12112_17_gram565 box12112_17_gram570
private theorem box12112_17_gram564_checked : box12112_17_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram556_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram564_run box12112_17_gram564_left_eq box12112_17_gram564_right_eq box12112_17_gram565_checked box12112_17_gram570_checked

def box12112_17_gram556 : Tree 12 := .split 2 0x91727285 2 3 (64011442426672) box12112_17_gram557 box12112_17_gram564
private theorem box12112_17_gram556_checked : box12112_17_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram552_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram556_run box12112_17_gram556_left_eq box12112_17_gram556_right_eq box12112_17_gram557_checked box12112_17_gram564_checked

def box12112_17_gram552 : Tree 12 := .split 4 0x7683b26350636032 2 8 (-137985745758452) box12112_17_gram553 box12112_17_gram556
theorem box12112_17_gram552_checked : box12112_17_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram528_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram552_run box12112_17_gram552_left_eq box12112_17_gram552_right_eq box12112_17_gram553_checked box12112_17_gram556_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
