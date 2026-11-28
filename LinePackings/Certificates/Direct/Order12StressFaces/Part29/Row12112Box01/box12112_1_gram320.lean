module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_1_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram246_right.bind (run row12112Orientation.signs 21 0x813232107283823121303210917281322130321072832130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_1_gram320_run0 : Option (Grid 12) := box12112_1_gram320_run0Rows.map Grid.ofRows
private theorem box12112_1_gram320_run0_eq : (box12112_1_gram246_right.bind (run row12112Orientation.signs 21 0x813232107283823121303210917281322130321072832130321021303210613021303210603272302130)) = box12112_1_gram320_run0 := by decide +kernel

private theorem box12112_1_gram320_run : box12112_1_gram246_right.bind (run row12112Orientation.signs 21 0x813232107283823121303210917281322130321072832130321021303210613021303210603272302130) = box12112_1_gram320_run0 :=
  box12112_1_gram320_run0_eq

private def box12112_1_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram320_run0 0 0 3 6 (58435065940824) false).map Grid.toRows)
private def box12112_1_gram320_left : Option (Grid 12) := box12112_1_gram320_leftRows.map Grid.ofRows
private theorem box12112_1_gram320_left_eq : splitChild? row12112Orientation.signs box12112_1_gram320_run0 0 0 3 6 (58435065940824) false = box12112_1_gram320_left := by decide +kernel

private def box12112_1_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram320_run0 0 0 3 6 (58435065940824) true).map Grid.toRows)
private def box12112_1_gram320_right : Option (Grid 12) := box12112_1_gram320_rightRows.map Grid.ofRows
private theorem box12112_1_gram320_right_eq : splitChild? row12112Orientation.signs box12112_1_gram320_run0 0 0 3 6 (58435065940824) true = box12112_1_gram320_right := by decide +kernel

private def box12112_1_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram320_left.bind (run row12112Orientation.signs 7 0x7521869251329271516265326132))).map Grid.toRows)
private def box12112_1_gram321_run0 : Option (Grid 12) := box12112_1_gram321_run0Rows.map Grid.ofRows
private theorem box12112_1_gram321_run0_eq : (box12112_1_gram320_left.bind (run row12112Orientation.signs 7 0x7521869251329271516265326132)) = box12112_1_gram321_run0 := by decide +kernel

private theorem box12112_1_gram321_run : box12112_1_gram320_left.bind (run row12112Orientation.signs 7 0x7521869251329271516265326132) = box12112_1_gram321_run0 :=
  box12112_1_gram321_run0_eq

private def box12112_1_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram321_run0 0 0 3 6 (34148023756720) false).map Grid.toRows)
private def box12112_1_gram321_left : Option (Grid 12) := box12112_1_gram321_leftRows.map Grid.ofRows
private theorem box12112_1_gram321_left_eq : splitChild? row12112Orientation.signs box12112_1_gram321_run0 0 0 3 6 (34148023756720) false = box12112_1_gram321_left := by decide +kernel

private def box12112_1_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram321_run0 0 0 3 6 (34148023756720) true).map Grid.toRows)
private def box12112_1_gram321_right : Option (Grid 12) := box12112_1_gram321_rightRows.map Grid.ofRows
private theorem box12112_1_gram321_right_eq : splitChild? row12112Orientation.signs box12112_1_gram321_run0 0 0 3 6 (34148023756720) true = box12112_1_gram321_right := by decide +kernel

private def box12112_1_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram321_left.bind (run row12112Orientation.signs 3 0x936286326032))).map Grid.toRows)
private def box12112_1_gram322_run0 : Option (Grid 12) := box12112_1_gram322_run0Rows.map Grid.ofRows
private theorem box12112_1_gram322_run0_eq : (box12112_1_gram321_left.bind (run row12112Orientation.signs 3 0x936286326032)) = box12112_1_gram322_run0 := by decide +kernel

private theorem box12112_1_gram322_run : box12112_1_gram321_left.bind (run row12112Orientation.signs 3 0x936286326032) = box12112_1_gram322_run0 :=
  box12112_1_gram322_run0_eq

private def box12112_1_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram322_run0 0 0 2 8 (-131614384158793) false).map Grid.toRows)
private def box12112_1_gram322_left : Option (Grid 12) := box12112_1_gram322_leftRows.map Grid.ofRows
private theorem box12112_1_gram322_left_eq : splitChild? row12112Orientation.signs box12112_1_gram322_run0 0 0 2 8 (-131614384158793) false = box12112_1_gram322_left := by decide +kernel

private def box12112_1_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram322_run0 0 0 2 8 (-131614384158793) true).map Grid.toRows)
private def box12112_1_gram322_right : Option (Grid 12) := box12112_1_gram322_rightRows.map Grid.ofRows
private theorem box12112_1_gram322_right_eq : splitChild? row12112Orientation.signs box12112_1_gram322_run0 0 0 2 8 (-131614384158793) true = box12112_1_gram322_right := by decide +kernel

private def box12112_1_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram322_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_1_gram323_run0 : Option (Grid 12) := box12112_1_gram323_run0Rows.map Grid.ofRows
private theorem box12112_1_gram323_run0_eq : (box12112_1_gram322_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_1_gram323_run0 := by decide +kernel

private theorem box12112_1_gram323_run : box12112_1_gram322_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_1_gram323_run0 :=
  box12112_1_gram323_run0_eq

def box12112_1_gram323 : Tree 12 := .close 1 0x8032
private theorem box12112_1_gram323_checked : box12112_1_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram322_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram323_run (by decide +kernel)

private def box12112_1_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram322_right.bind (run row12112Orientation.signs 14 0x61946480421040318690439190719362703292719031728591838132))).map Grid.toRows)
private def box12112_1_gram324_run0 : Option (Grid 12) := box12112_1_gram324_run0Rows.map Grid.ofRows
private theorem box12112_1_gram324_run0_eq : (box12112_1_gram322_right.bind (run row12112Orientation.signs 14 0x61946480421040318690439190719362703292719031728591838132)) = box12112_1_gram324_run0 := by decide +kernel

private theorem box12112_1_gram324_run : box12112_1_gram322_right.bind (run row12112Orientation.signs 14 0x61946480421040318690439190719362703292719031728591838132) = box12112_1_gram324_run0 :=
  box12112_1_gram324_run0_eq

private def box12112_1_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram324_run0 0 0 3 6 (22004502664668) false).map Grid.toRows)
private def box12112_1_gram324_left : Option (Grid 12) := box12112_1_gram324_leftRows.map Grid.ofRows
private theorem box12112_1_gram324_left_eq : splitChild? row12112Orientation.signs box12112_1_gram324_run0 0 0 3 6 (22004502664668) false = box12112_1_gram324_left := by decide +kernel

private def box12112_1_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram324_run0 0 0 3 6 (22004502664668) true).map Grid.toRows)
private def box12112_1_gram324_right : Option (Grid 12) := box12112_1_gram324_rightRows.map Grid.ofRows
private theorem box12112_1_gram324_right_eq : splitChild? row12112Orientation.signs box12112_1_gram324_run0 0 0 3 6 (22004502664668) true = box12112_1_gram324_right := by decide +kernel

private def box12112_1_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram324_left.bind (run row12112Orientation.signs 7 0x6194643243214296928686326132))).map Grid.toRows)
private def box12112_1_gram325_run0 : Option (Grid 12) := box12112_1_gram325_run0Rows.map Grid.ofRows
private theorem box12112_1_gram325_run0_eq : (box12112_1_gram324_left.bind (run row12112Orientation.signs 7 0x6194643243214296928686326132)) = box12112_1_gram325_run0 := by decide +kernel

private theorem box12112_1_gram325_run : box12112_1_gram324_left.bind (run row12112Orientation.signs 7 0x6194643243214296928686326132) = box12112_1_gram325_run0 :=
  box12112_1_gram325_run0_eq

def box12112_1_gram325 : Tree 12 := .close 7 0x6194643243214296928686326132
private theorem box12112_1_gram325_checked : box12112_1_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram325_run (by decide +kernel)

private def box12112_1_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram324_right.bind (run row12112Orientation.signs 16 0x9641643061944063403143216430429643916480918381638063936261326032))).map Grid.toRows)
private def box12112_1_gram326_run0 : Option (Grid 12) := box12112_1_gram326_run0Rows.map Grid.ofRows
private theorem box12112_1_gram326_run0_eq : (box12112_1_gram324_right.bind (run row12112Orientation.signs 16 0x9641643061944063403143216430429643916480918381638063936261326032)) = box12112_1_gram326_run0 := by decide +kernel

private theorem box12112_1_gram326_run : box12112_1_gram324_right.bind (run row12112Orientation.signs 16 0x9641643061944063403143216430429643916480918381638063936261326032) = box12112_1_gram326_run0 :=
  box12112_1_gram326_run0_eq

def box12112_1_gram326 : Tree 12 := .close 16 0x9641643061944063403143216430429643916480918381638063936261326032
private theorem box12112_1_gram326_checked : box12112_1_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram324_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram326_run (by decide +kernel)

def box12112_1_gram324 : Tree 12 := .split 14 0x61946480421040318690439190719362703292719031728591838132 3 6 (22004502664668) box12112_1_gram325 box12112_1_gram326
private theorem box12112_1_gram324_checked : box12112_1_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram322_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram324_run box12112_1_gram324_left_eq box12112_1_gram324_right_eq box12112_1_gram325_checked box12112_1_gram326_checked

def box12112_1_gram322 : Tree 12 := .split 3 0x936286326032 2 8 (-131614384158793) box12112_1_gram323 box12112_1_gram324
private theorem box12112_1_gram322_checked : box12112_1_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram322_run box12112_1_gram322_left_eq box12112_1_gram322_right_eq box12112_1_gram323_checked box12112_1_gram324_checked

private def box12112_1_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram321_right.bind (run row12112Orientation.signs 8 0xa721a251a19491839362b16290626032))).map Grid.toRows)
private def box12112_1_gram327_run0 : Option (Grid 12) := box12112_1_gram327_run0Rows.map Grid.ofRows
private theorem box12112_1_gram327_run0_eq : (box12112_1_gram321_right.bind (run row12112Orientation.signs 8 0xa721a251a19491839362b16290626032)) = box12112_1_gram327_run0 := by decide +kernel

private theorem box12112_1_gram327_run : box12112_1_gram321_right.bind (run row12112Orientation.signs 8 0xa721a251a19491839362b16290626032) = box12112_1_gram327_run0 :=
  box12112_1_gram327_run0_eq

private def box12112_1_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram327_run0 0 0 2 8 (-131614384158793) false).map Grid.toRows)
private def box12112_1_gram327_left : Option (Grid 12) := box12112_1_gram327_leftRows.map Grid.ofRows
private theorem box12112_1_gram327_left_eq : splitChild? row12112Orientation.signs box12112_1_gram327_run0 0 0 2 8 (-131614384158793) false = box12112_1_gram327_left := by decide +kernel

private def box12112_1_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram327_run0 0 0 2 8 (-131614384158793) true).map Grid.toRows)
private def box12112_1_gram327_right : Option (Grid 12) := box12112_1_gram327_rightRows.map Grid.ofRows
private theorem box12112_1_gram327_right_eq : splitChild? row12112Orientation.signs box12112_1_gram327_run0 0 0 2 8 (-131614384158793) true = box12112_1_gram327_right := by decide +kernel

private def box12112_1_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram327_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_1_gram328_run0 : Option (Grid 12) := box12112_1_gram328_run0Rows.map Grid.ofRows
private theorem box12112_1_gram328_run0_eq : (box12112_1_gram327_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_1_gram328_run0 := by decide +kernel

private theorem box12112_1_gram328_run : box12112_1_gram327_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_1_gram328_run0 :=
  box12112_1_gram328_run0_eq

def box12112_1_gram328 : Tree 12 := .close 1 0x8032
private theorem box12112_1_gram328_checked : box12112_1_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram328_run (by decide +kernel)

private def box12112_1_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram327_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b37240318690439190719183b263936270329271728591838132))).map Grid.toRows)
private def box12112_1_gram329_run0 : Option (Grid 12) := box12112_1_gram329_run0Rows.map Grid.ofRows
private theorem box12112_1_gram329_run0_eq : (box12112_1_gram327_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b37240318690439190719183b263936270329271728591838132)) = box12112_1_gram329_run0 := by decide +kernel

private theorem box12112_1_gram329_run : box12112_1_gram327_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b37240318690439190719183b263936270329271728591838132) = box12112_1_gram329_run0 :=
  box12112_1_gram329_run0_eq

private def box12112_1_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram329_run0 0 0 3 6 (46291544848772) false).map Grid.toRows)
private def box12112_1_gram329_left : Option (Grid 12) := box12112_1_gram329_leftRows.map Grid.ofRows
private theorem box12112_1_gram329_left_eq : splitChild? row12112Orientation.signs box12112_1_gram329_run0 0 0 3 6 (46291544848772) false = box12112_1_gram329_left := by decide +kernel

private def box12112_1_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram329_run0 0 0 3 6 (46291544848772) true).map Grid.toRows)
private def box12112_1_gram329_right : Option (Grid 12) := box12112_1_gram329_rightRows.map Grid.ofRows
private theorem box12112_1_gram329_right_eq : splitChild? row12112Orientation.signs box12112_1_gram329_run0 0 0 3 6 (46291544848772) true = box12112_1_gram329_right := by decide +kernel

private def box12112_1_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram329_left.bind (run row12112Orientation.signs 32 0xb142b43242717241742143214230421074bab1a474837183b2637263816340638453b372b172b432403143218690429661947683b2638063b37243919071869064809183b26380637063b37293629062863276326032))).map Grid.toRows)
private def box12112_1_gram330_run0 : Option (Grid 12) := box12112_1_gram330_run0Rows.map Grid.ofRows
private theorem box12112_1_gram330_run0_eq : (box12112_1_gram329_left.bind (run row12112Orientation.signs 32 0xb142b43242717241742143214230421074bab1a474837183b2637263816340638453b372b172b432403143218690429661947683b2638063b37243919071869064809183b26380637063b37293629062863276326032)) = box12112_1_gram330_run0 := by decide +kernel

private def box12112_1_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram330_run0.bind (run row12112Orientation.signs 11 0xb142b43242717241742143214230421074bab1a47483))).map Grid.toRows)
private def box12112_1_gram330_run32 : Option (Grid 12) := box12112_1_gram330_run32Rows.map Grid.ofRows
private theorem box12112_1_gram330_run32_eq : (box12112_1_gram330_run0.bind (run row12112Orientation.signs 11 0xb142b43242717241742143214230421074bab1a47483)) = box12112_1_gram330_run32 := by decide +kernel

private theorem box12112_1_gram330_run : box12112_1_gram329_left.bind (run row12112Orientation.signs 43 0xb142b43242717241742143214230421074bab1a474837183b2637263816340638453b372b172b432403143218690429661947683b2638063b37243919071869064809183b26380637063b37293629062863276326032) = box12112_1_gram330_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb142b43242717241742143214230421074bab1a474837183b2637263816340638453b372b172b432403143218690429661947683b2638063b37243919071869064809183b26380637063b37293629062863276326032 box12112_1_gram330_run0_eq (box12112_1_gram330_run32_eq)

def box12112_1_gram330 : Tree 12 := .close 43 0xb142b43242717241742143214230421074bab1a474837183b2637263816340638453b372b172b432403143218690429661947683b2638063b37243919071869064809183b26380637063b37293629062863276326032
private theorem box12112_1_gram330_checked : box12112_1_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram330_run (by decide +kernel)

private def box12112_1_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram329_right.bind (run row12112Orientation.signs 25 0x321021b77285b1a4b263b372a152b432a2b1432175ba4296b1a5b563b263b372b172439164809183b263b372936265326032))).map Grid.toRows)
private def box12112_1_gram331_run0 : Option (Grid 12) := box12112_1_gram331_run0Rows.map Grid.ofRows
private theorem box12112_1_gram331_run0_eq : (box12112_1_gram329_right.bind (run row12112Orientation.signs 25 0x321021b77285b1a4b263b372a152b432a2b1432175ba4296b1a5b563b263b372b172439164809183b263b372936265326032)) = box12112_1_gram331_run0 := by decide +kernel

private theorem box12112_1_gram331_run : box12112_1_gram329_right.bind (run row12112Orientation.signs 25 0x321021b77285b1a4b263b372a152b432a2b1432175ba4296b1a5b563b263b372b172439164809183b263b372936265326032) = box12112_1_gram331_run0 :=
  box12112_1_gram331_run0_eq

def box12112_1_gram331 : Tree 12 := .close 25 0x321021b77285b1a4b263b372a152b432a2b1432175ba4296b1a5b563b263b372b172439164809183b263b372936265326032
private theorem box12112_1_gram331_checked : box12112_1_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram329_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram331_run (by decide +kernel)

def box12112_1_gram329 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b37240318690439190719183b263936270329271728591838132 3 6 (46291544848772) box12112_1_gram330 box12112_1_gram331
private theorem box12112_1_gram329_checked : box12112_1_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram327_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram329_run box12112_1_gram329_left_eq box12112_1_gram329_right_eq box12112_1_gram330_checked box12112_1_gram331_checked

def box12112_1_gram327 : Tree 12 := .split 8 0xa721a251a19491839362b16290626032 2 8 (-131614384158793) box12112_1_gram328 box12112_1_gram329
private theorem box12112_1_gram327_checked : box12112_1_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram327_run box12112_1_gram327_left_eq box12112_1_gram327_right_eq box12112_1_gram328_checked box12112_1_gram329_checked

def box12112_1_gram321 : Tree 12 := .split 7 0x7521869251329271516265326132 3 6 (34148023756720) box12112_1_gram322 box12112_1_gram327
private theorem box12112_1_gram321_checked : box12112_1_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram320_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram321_run box12112_1_gram321_left_eq box12112_1_gram321_right_eq box12112_1_gram322_checked box12112_1_gram327_checked

private def box12112_1_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram320_right.bind (run row12112Orientation.signs 7 0x7285752151329271516265326132))).map Grid.toRows)
private def box12112_1_gram332_run0 : Option (Grid 12) := box12112_1_gram332_run0Rows.map Grid.ofRows
private theorem box12112_1_gram332_run0_eq : (box12112_1_gram320_right.bind (run row12112Orientation.signs 7 0x7285752151329271516265326132)) = box12112_1_gram332_run0 := by decide +kernel

private theorem box12112_1_gram332_run : box12112_1_gram320_right.bind (run row12112Orientation.signs 7 0x7285752151329271516265326132) = box12112_1_gram332_run0 :=
  box12112_1_gram332_run0_eq

private def box12112_1_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram332_run0 0 0 3 6 (82722108124927) false).map Grid.toRows)
private def box12112_1_gram332_left : Option (Grid 12) := box12112_1_gram332_leftRows.map Grid.ofRows
private theorem box12112_1_gram332_left_eq : splitChild? row12112Orientation.signs box12112_1_gram332_run0 0 0 3 6 (82722108124927) false = box12112_1_gram332_left := by decide +kernel

private def box12112_1_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram332_run0 0 0 3 6 (82722108124927) true).map Grid.toRows)
private def box12112_1_gram332_right : Option (Grid 12) := box12112_1_gram332_rightRows.map Grid.ofRows
private theorem box12112_1_gram332_right_eq : splitChild? row12112Orientation.signs box12112_1_gram332_run0 0 0 3 6 (82722108124927) true = box12112_1_gram332_right := by decide +kernel

private def box12112_1_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram332_left.bind (run row12112Orientation.signs 19 0x3061619464304031432142104296648040318690439190718673706393629162906261326032))).map Grid.toRows)
private def box12112_1_gram333_run0 : Option (Grid 12) := box12112_1_gram333_run0Rows.map Grid.ofRows
private theorem box12112_1_gram333_run0_eq : (box12112_1_gram332_left.bind (run row12112Orientation.signs 19 0x3061619464304031432142104296648040318690439190718673706393629162906261326032)) = box12112_1_gram333_run0 := by decide +kernel

private theorem box12112_1_gram333_run : box12112_1_gram332_left.bind (run row12112Orientation.signs 19 0x3061619464304031432142104296648040318690439190718673706393629162906261326032) = box12112_1_gram333_run0 :=
  box12112_1_gram333_run0_eq

def box12112_1_gram333 : Tree 12 := .close 19 0x3061619464304031432142104296648040318690439190718673706393629162906261326032
private theorem box12112_1_gram333_checked : box12112_1_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram333_run (by decide +kernel)

private def box12112_1_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram332_right.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194a964a6536453b172b432a3214321423054ba4296b563b263a253b372b4324031a321432164304230a3b74296b263b372b362a34140314321648042104296b263b37286906480b263b372b36290714031a7218690b2637063b37243919071a251b120a19476838673b263b0637063936291629062653261326032))).map Grid.toRows)
private def box12112_1_gram334_run0 : Option (Grid 12) := box12112_1_gram334_run0Rows.map Grid.ofRows
private theorem box12112_1_gram334_run0_eq : (box12112_1_gram332_right.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194a964a6536453b172b432a3214321423054ba4296b563b263a253b372b4324031a321432164304230a3b74296b263b372b362a34140314321648042104296b263b37286906480b263b372b36290714031a7218690b2637063b37243919071a251b120a19476838673b263b0637063936291629062653261326032)) = box12112_1_gram334_run0 := by decide +kernel

private def box12112_1_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram334_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194a964a6536453b172b432a3214321423054ba4296b563b263a253b372b4324031a321432164304230a3b74296b263b372b362a341403143216480))).map Grid.toRows)
private def box12112_1_gram334_run32 : Option (Grid 12) := box12112_1_gram334_run32Rows.map Grid.ofRows
private theorem box12112_1_gram334_run32_eq : (box12112_1_gram334_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194a964a6536453b172b432a3214321423054ba4296b563b263a253b372b4324031a321432164304230a3b74296b263b372b362a341403143216480)) = box12112_1_gram334_run32 := by decide +kernel

private def box12112_1_gram334_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram334_run32.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_1_gram334_run64 : Option (Grid 12) := box12112_1_gram334_run64Rows.map Grid.ofRows
private theorem box12112_1_gram334_run64_eq : (box12112_1_gram334_run32.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_1_gram334_run64 := by decide +kernel

private theorem box12112_1_gram334_run : box12112_1_gram332_right.bind (run row12112Orientation.signs 65 0xb1a5a1b4b1a4a194a964a6536453b172b432a3214321423054ba4296b563b263a253b372b4324031a321432164304230a3b74296b263b372b362a34140314321648042104296b263b37286906480b263b372b36290714031a7218690b2637063b37243919071a251b120a19476838673b263b0637063936291629062653261326032) = box12112_1_gram334_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb1a5a1b4b1a4a194a964a6536453b172b432a3214321423054ba4296b563b263a253b372b4324031a321432164304230a3b74296b263b372b362a34140314321648042104296b263b37286906480b263b372b36290714031a7218690b2637063b37243919071a251b120a19476838673b263b0637063936291629062653261326032 box12112_1_gram334_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb1a5a1b4b1a4a194a964a6536453b172b432a3214321423054ba4296b563b263a253b372b4324031a321432164304230a3b74296b263b372b362a341403143216480 box12112_1_gram334_run32_eq (box12112_1_gram334_run64_eq))

def box12112_1_gram334 : Tree 12 := .close 65 0xb1a5a1b4b1a4a194a964a6536453b172b432a3214321423054ba4296b563b263a253b372b4324031a321432164304230a3b74296b263b372b362a34140314321648042104296b263b37286906480b263b372b36290714031a7218690b2637063b37243919071a251b120a19476838673b263b0637063936291629062653261326032
private theorem box12112_1_gram334_checked : box12112_1_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram334_run (by decide +kernel)

def box12112_1_gram332 : Tree 12 := .split 7 0x7285752151329271516265326132 3 6 (82722108124927) box12112_1_gram333 box12112_1_gram334
private theorem box12112_1_gram332_checked : box12112_1_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram320_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram332_run box12112_1_gram332_left_eq box12112_1_gram332_right_eq box12112_1_gram333_checked box12112_1_gram334_checked

def box12112_1_gram320 : Tree 12 := .split 21 0x813232107283823121303210917281322130321072832130321021303210613021303210603272302130 3 6 (58435065940824) box12112_1_gram321 box12112_1_gram332
theorem box12112_1_gram320_checked : box12112_1_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram246_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram320_run box12112_1_gram320_left_eq box12112_1_gram320_right_eq box12112_1_gram321_checked box12112_1_gram332_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
