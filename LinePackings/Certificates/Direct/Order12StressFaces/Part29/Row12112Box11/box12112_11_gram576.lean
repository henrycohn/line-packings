module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_11_gram576_run : box12112_11_gram352_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram352_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram352_right

private def box12112_11_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram352_right 0 0 2 8 (-112764043649813) false).map Grid.toRows)
private def box12112_11_gram576_left : Option (Grid 12) := box12112_11_gram576_leftRows.map Grid.ofRows
private theorem box12112_11_gram576_left_eq : splitChild? row12112Orientation.signs box12112_11_gram352_right 0 0 2 8 (-112764043649813) false = box12112_11_gram576_left := by decide +kernel

private def box12112_11_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram352_right 0 0 2 8 (-112764043649813) true).map Grid.toRows)
private def box12112_11_gram576_right : Option (Grid 12) := box12112_11_gram576_rightRows.map Grid.ofRows
private theorem box12112_11_gram576_right_eq : splitChild? row12112Orientation.signs box12112_11_gram352_right 0 0 2 8 (-112764043649813) true = box12112_11_gram576_right := by decide +kernel

private theorem box12112_11_gram577_run : box12112_11_gram576_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram576_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram576_left

private def box12112_11_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram576_left 0 0 2 3 (77640292251352) false).map Grid.toRows)
private def box12112_11_gram577_left : Option (Grid 12) := box12112_11_gram577_leftRows.map Grid.ofRows
private theorem box12112_11_gram577_left_eq : splitChild? row12112Orientation.signs box12112_11_gram576_left 0 0 2 3 (77640292251352) false = box12112_11_gram577_left := by decide +kernel

private def box12112_11_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram576_left 0 0 2 3 (77640292251352) true).map Grid.toRows)
private def box12112_11_gram577_right : Option (Grid 12) := box12112_11_gram577_rightRows.map Grid.ofRows
private theorem box12112_11_gram577_right_eq : splitChild? row12112Orientation.signs box12112_11_gram576_left 0 0 2 3 (77640292251352) true = box12112_11_gram577_right := by decide +kernel

private theorem box12112_11_gram578_run : box12112_11_gram577_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram577_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram577_left

private def box12112_11_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram577_left 0 0 3 6 (157973268202217) false).map Grid.toRows)
private def box12112_11_gram578_left : Option (Grid 12) := box12112_11_gram578_leftRows.map Grid.ofRows
private theorem box12112_11_gram578_left_eq : splitChild? row12112Orientation.signs box12112_11_gram577_left 0 0 3 6 (157973268202217) false = box12112_11_gram578_left := by decide +kernel

private def box12112_11_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram577_left 0 0 3 6 (157973268202217) true).map Grid.toRows)
private def box12112_11_gram578_right : Option (Grid 12) := box12112_11_gram578_rightRows.map Grid.ofRows
private theorem box12112_11_gram578_right_eq : splitChild? row12112Orientation.signs box12112_11_gram577_left 0 0 3 6 (157973268202217) true = box12112_11_gram578_right := by decide +kernel

private def box12112_11_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram578_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b387b87332b6b387b873b173b263b362b387b873b263b362b387b873b263b362b2636130))).map Grid.toRows)
private def box12112_11_gram579_run0 : Option (Grid 12) := box12112_11_gram579_run0Rows.map Grid.ofRows
private theorem box12112_11_gram579_run0_eq : (box12112_11_gram578_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b387b87332b6b387b873b173b263b362b387b873b263b362b387b873b263b362b2636130)) = box12112_11_gram579_run0 := by decide +kernel

private def box12112_11_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram579_run0.bind (run row12112Orientation.signs 4 0xb38732b6b8738673))).map Grid.toRows)
private def box12112_11_gram579_run32 : Option (Grid 12) := box12112_11_gram579_run32Rows.map Grid.ofRows
private theorem box12112_11_gram579_run32_eq : (box12112_11_gram579_run0.bind (run row12112Orientation.signs 4 0xb38732b6b8738673)) = box12112_11_gram579_run32 := by decide +kernel

private theorem box12112_11_gram579_run : box12112_11_gram578_left.bind (run row12112Orientation.signs 36 0xb38732b6b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b387b87332b6b387b873b173b263b362b387b873b263b362b387b873b263b362b2636130) = box12112_11_gram579_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb38732b6b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b387b87332b6b387b873b173b263b362b387b873b263b362b387b873b263b362b2636130 box12112_11_gram579_run0_eq (box12112_11_gram579_run32_eq)

private def box12112_11_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram579_run32 0 0 2 8 (-158436376263896) false).map Grid.toRows)
private def box12112_11_gram579_left : Option (Grid 12) := box12112_11_gram579_leftRows.map Grid.ofRows
private theorem box12112_11_gram579_left_eq : splitChild? row12112Orientation.signs box12112_11_gram579_run32 0 0 2 8 (-158436376263896) false = box12112_11_gram579_left := by decide +kernel

private def box12112_11_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram579_run32 0 0 2 8 (-158436376263896) true).map Grid.toRows)
private def box12112_11_gram579_right : Option (Grid 12) := box12112_11_gram579_rightRows.map Grid.ofRows
private theorem box12112_11_gram579_right_eq : splitChild? row12112Orientation.signs box12112_11_gram579_run32 0 0 2 8 (-158436376263896) true = box12112_11_gram579_right := by decide +kernel

private def box12112_11_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram579_left.bind (run row12112Orientation.signs 18 0xb38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_11_gram580_run0 : Option (Grid 12) := box12112_11_gram580_run0Rows.map Grid.ofRows
private theorem box12112_11_gram580_run0_eq : (box12112_11_gram579_left.bind (run row12112Orientation.signs 18 0xb38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_11_gram580_run0 := by decide +kernel

private theorem box12112_11_gram580_run : box12112_11_gram579_left.bind (run row12112Orientation.signs 18 0xb38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362) = box12112_11_gram580_run0 :=
  box12112_11_gram580_run0_eq

private def box12112_11_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram580_run0 0 0 3 6 (133957653013271) false).map Grid.toRows)
private def box12112_11_gram580_left : Option (Grid 12) := box12112_11_gram580_leftRows.map Grid.ofRows
private theorem box12112_11_gram580_left_eq : splitChild? row12112Orientation.signs box12112_11_gram580_run0 0 0 3 6 (133957653013271) false = box12112_11_gram580_left := by decide +kernel

private def box12112_11_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram580_run0 0 0 3 6 (133957653013271) true).map Grid.toRows)
private def box12112_11_gram580_right : Option (Grid 12) := box12112_11_gram580_rightRows.map Grid.ofRows
private theorem box12112_11_gram580_right_eq : splitChild? row12112Orientation.signs box12112_11_gram580_run0 0 0 3 6 (133957653013271) true = box12112_11_gram580_right := by decide +kernel

private def box12112_11_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram580_left.bind (run row12112Orientation.signs 10 0x803232b6b387b873b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_11_gram581_run0 : Option (Grid 12) := box12112_11_gram581_run0Rows.map Grid.ofRows
private theorem box12112_11_gram581_run0_eq : (box12112_11_gram580_left.bind (run row12112Orientation.signs 10 0x803232b6b387b873b362b38732b6b873b263b362)) = box12112_11_gram581_run0 := by decide +kernel

private theorem box12112_11_gram581_run : box12112_11_gram580_left.bind (run row12112Orientation.signs 10 0x803232b6b387b873b362b38732b6b873b263b362) = box12112_11_gram581_run0 :=
  box12112_11_gram581_run0_eq

def box12112_11_gram581 : Tree 12 := .close 10 0x803232b6b387b873b362b38732b6b873b263b362
private theorem box12112_11_gram581_checked : box12112_11_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram580_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram581_run (by decide +kernel)

private def box12112_11_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram580_right.bind (run row12112Orientation.signs 5 0x8231213032b681322130))).map Grid.toRows)
private def box12112_11_gram582_run0 : Option (Grid 12) := box12112_11_gram582_run0Rows.map Grid.ofRows
private theorem box12112_11_gram582_run0_eq : (box12112_11_gram580_right.bind (run row12112Orientation.signs 5 0x8231213032b681322130)) = box12112_11_gram582_run0 := by decide +kernel

private theorem box12112_11_gram582_run : box12112_11_gram580_right.bind (run row12112Orientation.signs 5 0x8231213032b681322130) = box12112_11_gram582_run0 :=
  box12112_11_gram582_run0_eq

def box12112_11_gram582 : Tree 12 := .close 5 0x8231213032b681322130
private theorem box12112_11_gram582_checked : box12112_11_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram580_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram582_run (by decide +kernel)

def box12112_11_gram580 : Tree 12 := .split 18 0xb38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362 3 6 (133957653013271) box12112_11_gram581 box12112_11_gram582
private theorem box12112_11_gram580_checked : box12112_11_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram579_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram580_run box12112_11_gram580_left_eq box12112_11_gram580_right_eq box12112_11_gram581_checked box12112_11_gram582_checked

private def box12112_11_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram579_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_11_gram583_run0 : Option (Grid 12) := box12112_11_gram583_run0Rows.map Grid.ofRows
private theorem box12112_11_gram583_run0_eq : (box12112_11_gram579_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_11_gram583_run0 := by decide +kernel

private def box12112_11_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram583_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_11_gram583_run32 : Option (Grid 12) := box12112_11_gram583_run32Rows.map Grid.ofRows
private theorem box12112_11_gram583_run32_eq : (box12112_11_gram583_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_11_gram583_run32 := by decide +kernel

private theorem box12112_11_gram583_run : box12112_11_gram579_right.bind (run row12112Orientation.signs 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_11_gram583_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 box12112_11_gram583_run0_eq (box12112_11_gram583_run32_eq)

private def box12112_11_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram583_run32 0 0 3 6 (133957653013271) false).map Grid.toRows)
private def box12112_11_gram583_left : Option (Grid 12) := box12112_11_gram583_leftRows.map Grid.ofRows
private theorem box12112_11_gram583_left_eq : splitChild? row12112Orientation.signs box12112_11_gram583_run32 0 0 3 6 (133957653013271) false = box12112_11_gram583_left := by decide +kernel

private def box12112_11_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram583_run32 0 0 3 6 (133957653013271) true).map Grid.toRows)
private def box12112_11_gram583_right : Option (Grid 12) := box12112_11_gram583_rightRows.map Grid.ofRows
private theorem box12112_11_gram583_right_eq : splitChild? row12112Orientation.signs box12112_11_gram583_run32 0 0 3 6 (133957653013271) true = box12112_11_gram583_right := by decide +kernel

private def box12112_11_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram583_left.bind (run row12112Orientation.signs 32 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673b563b263a653b372b1729172b362a152763265327132613251322130a3b853b8a2b8a3b732b6a8b5728572b3b583b873b5637563b263b372b362653232b65186728576b37563b2638163b372b3626532a7b832b6728576b372b3b8737563b26372638653b3626532613221305120b38732b67683b873b2635063b36265326032))).map Grid.toRows)
private def box12112_11_gram584_run0 : Option (Grid 12) := box12112_11_gram584_run0Rows.map Grid.ofRows
private theorem box12112_11_gram584_run0_eq : (box12112_11_gram583_left.bind (run row12112Orientation.signs 32 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673b563b263a653b372b1729172b362a152763265327132613251322130a3b853b8a2b8a3b732b6a8b5728572b3b583b873b5637563b263b372b362653232b65186728576b37563b2638163b372b3626532a7b832b6728576b372b3b8737563b26372638653b3626532613221305120b38732b67683b873b2635063b36265326032)) = box12112_11_gram584_run0 := by decide +kernel

private def box12112_11_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram584_run0.bind (run row12112Orientation.signs 32 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673b563b263a653b372b1729172b362a152763265327132613251322130a3b853b8a2b8a3b732b6a8b5728572b3b583b873b5637563b263b372b362653232b65186))).map Grid.toRows)
private def box12112_11_gram584_run32 : Option (Grid 12) := box12112_11_gram584_run32Rows.map Grid.ofRows
private theorem box12112_11_gram584_run32_eq : (box12112_11_gram584_run0.bind (run row12112Orientation.signs 32 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673b563b263a653b372b1729172b362a152763265327132613251322130a3b853b8a2b8a3b732b6a8b5728572b3b583b873b5637563b263b372b362653232b65186)) = box12112_11_gram584_run32 := by decide +kernel

private def box12112_11_gram584_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram584_run32.bind (run row12112Orientation.signs 17 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673))).map Grid.toRows)
private def box12112_11_gram584_run64 : Option (Grid 12) := box12112_11_gram584_run64Rows.map Grid.ofRows
private theorem box12112_11_gram584_run64_eq : (box12112_11_gram584_run32.bind (run row12112Orientation.signs 17 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673)) = box12112_11_gram584_run64 := by decide +kernel

private theorem box12112_11_gram584_run : box12112_11_gram583_left.bind (run row12112Orientation.signs 81 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673b563b263a653b372b1729172b362a152763265327132613251322130a3b853b8a2b8a3b732b6a8b5728572b3b583b873b5637563b263b372b362653232b65186728576b37563b2638163b372b3626532a7b832b6728576b372b3b8737563b26372638653b3626532613221305120b38732b67683b873b2635063b36265326032) = box12112_11_gram584_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673b563b263a653b372b1729172b362a152763265327132613251322130a3b853b8a2b8a3b732b6a8b5728572b3b583b873b5637563b263b372b362653232b65186728576b37563b2638163b372b3626532a7b832b6728576b372b3b8737563b26372638653b3626532613221305120b38732b67683b873b2635063b36265326032 box12112_11_gram584_run0_eq (run_from_eq row12112Orientation.signs 32 17 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673b563b263a653b372b1729172b362a152763265327132613251322130a3b853b8a2b8a3b732b6a8b5728572b3b583b873b5637563b263b372b362653232b65186 box12112_11_gram584_run32_eq (box12112_11_gram584_run64_eq))

def box12112_11_gram584 : Tree 12 := .close 81 0xa1626132a651a25132516521213051baa6b8a2b832b6a8b5b1a5a194b583b8738673b563b263a653b372b1729172b362a152763265327132613251322130a3b853b8a2b8a3b732b6a8b5728572b3b583b873b5637563b263b372b362653232b65186728576b37563b2638163b372b3626532a7b832b6728576b372b3b8737563b26372638653b3626532613221305120b38732b67683b873b2635063b36265326032
private theorem box12112_11_gram584_checked : box12112_11_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram584_run (by decide +kernel)

private def box12112_11_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram583_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_11_gram585_run0 : Option (Grid 12) := box12112_11_gram585_run0Rows.map Grid.ofRows
private theorem box12112_11_gram585_run0_eq : (box12112_11_gram583_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_11_gram585_run0 := by decide +kernel

private theorem box12112_11_gram585_run : box12112_11_gram583_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_11_gram585_run0 :=
  box12112_11_gram585_run0_eq

def box12112_11_gram585 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_11_gram585_checked : box12112_11_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram583_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram585_run (by decide +kernel)

def box12112_11_gram583 : Tree 12 := .split 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 3 6 (133957653013271) box12112_11_gram584 box12112_11_gram585
private theorem box12112_11_gram583_checked : box12112_11_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram579_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram583_run box12112_11_gram583_left_eq box12112_11_gram583_right_eq box12112_11_gram584_checked box12112_11_gram585_checked

def box12112_11_gram579 : Tree 12 := .split 36 0xb38732b6b8738673b263b38732b6b873b362b387b873b263b362b38732b6b873b263b362b387b87332b6b387b873b173b263b362b387b873b263b362b387b873b263b362b2636130 2 8 (-158436376263896) box12112_11_gram580 box12112_11_gram583
private theorem box12112_11_gram579_checked : box12112_11_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram579_run box12112_11_gram579_left_eq box12112_11_gram579_right_eq box12112_11_gram580_checked box12112_11_gram583_checked

private def box12112_11_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram578_right.bind (run row12112Orientation.signs 3 0x806386526583))).map Grid.toRows)
private def box12112_11_gram586_run0 : Option (Grid 12) := box12112_11_gram586_run0Rows.map Grid.ofRows
private theorem box12112_11_gram586_run0_eq : (box12112_11_gram578_right.bind (run row12112Orientation.signs 3 0x806386526583)) = box12112_11_gram586_run0 := by decide +kernel

private theorem box12112_11_gram586_run : box12112_11_gram578_right.bind (run row12112Orientation.signs 3 0x806386526583) = box12112_11_gram586_run0 :=
  box12112_11_gram586_run0_eq

def box12112_11_gram586 : Tree 12 := .close 3 0x806386526583
private theorem box12112_11_gram586_checked : box12112_11_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram578_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram586_run (by decide +kernel)

def box12112_11_gram578 : Tree 12 := .split 0 0x0 3 6 (157973268202217) box12112_11_gram579 box12112_11_gram586
private theorem box12112_11_gram578_checked : box12112_11_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram577_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram578_run box12112_11_gram578_left_eq box12112_11_gram578_right_eq box12112_11_gram579_checked box12112_11_gram586_checked

private def box12112_11_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram577_right.bind (run row12112Orientation.signs 20 0x32106582762121303210728386738132613260328231213032102130321021306120321072302130))).map Grid.toRows)
private def box12112_11_gram587_run0 : Option (Grid 12) := box12112_11_gram587_run0Rows.map Grid.ofRows
private theorem box12112_11_gram587_run0_eq : (box12112_11_gram577_right.bind (run row12112Orientation.signs 20 0x32106582762121303210728386738132613260328231213032102130321021306120321072302130)) = box12112_11_gram587_run0 := by decide +kernel

private theorem box12112_11_gram587_run : box12112_11_gram577_right.bind (run row12112Orientation.signs 20 0x32106582762121303210728386738132613260328231213032102130321021306120321072302130) = box12112_11_gram587_run0 :=
  box12112_11_gram587_run0_eq

private def box12112_11_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram587_run0 0 0 3 6 (157973268202217) false).map Grid.toRows)
private def box12112_11_gram587_left : Option (Grid 12) := box12112_11_gram587_leftRows.map Grid.ofRows
private theorem box12112_11_gram587_left_eq : splitChild? row12112Orientation.signs box12112_11_gram587_run0 0 0 3 6 (157973268202217) false = box12112_11_gram587_left := by decide +kernel

private def box12112_11_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram587_run0 0 0 3 6 (157973268202217) true).map Grid.toRows)
private def box12112_11_gram587_right : Option (Grid 12) := box12112_11_gram587_rightRows.map Grid.ofRows
private theorem box12112_11_gram587_right_eq : splitChild? row12112Orientation.signs box12112_11_gram587_run0 0 0 3 6 (157973268202217) true = box12112_11_gram587_right := by decide +kernel

private def box12112_11_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram587_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b387b873b3625132927151868673b173b263516265326132))).map Grid.toRows)
private def box12112_11_gram588_run0 : Option (Grid 12) := box12112_11_gram588_run0Rows.map Grid.ofRows
private theorem box12112_11_gram588_run0_eq : (box12112_11_gram587_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b387b873b3625132927151868673b173b263516265326132)) = box12112_11_gram588_run0 := by decide +kernel

private theorem box12112_11_gram588_run : box12112_11_gram587_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b387b873b3625132927151868673b173b263516265326132) = box12112_11_gram588_run0 :=
  box12112_11_gram588_run0_eq

private def box12112_11_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram588_run0 0 0 3 6 (133957653013271) false).map Grid.toRows)
private def box12112_11_gram588_left : Option (Grid 12) := box12112_11_gram588_leftRows.map Grid.ofRows
private theorem box12112_11_gram588_left_eq : splitChild? row12112Orientation.signs box12112_11_gram588_run0 0 0 3 6 (133957653013271) false = box12112_11_gram588_left := by decide +kernel

private def box12112_11_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram588_run0 0 0 3 6 (133957653013271) true).map Grid.toRows)
private def box12112_11_gram588_right : Option (Grid 12) := box12112_11_gram588_rightRows.map Grid.ofRows
private theorem box12112_11_gram588_right_eq : splitChild? row12112Orientation.signs box12112_11_gram588_run0 0 0 3 6 (133957653013271) true = box12112_11_gram588_right := by decide +kernel

private def box12112_11_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram588_left.bind (run row12112Orientation.signs 7 0x752172639271a194768391626132))).map Grid.toRows)
private def box12112_11_gram589_run0 : Option (Grid 12) := box12112_11_gram589_run0Rows.map Grid.ofRows
private theorem box12112_11_gram589_run0_eq : (box12112_11_gram588_left.bind (run row12112Orientation.signs 7 0x752172639271a194768391626132)) = box12112_11_gram589_run0 := by decide +kernel

private theorem box12112_11_gram589_run : box12112_11_gram588_left.bind (run row12112Orientation.signs 7 0x752172639271a194768391626132) = box12112_11_gram589_run0 :=
  box12112_11_gram589_run0_eq

private def box12112_11_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram589_run0 0 0 2 8 (-132860308170439) false).map Grid.toRows)
private def box12112_11_gram589_left : Option (Grid 12) := box12112_11_gram589_leftRows.map Grid.ofRows
private theorem box12112_11_gram589_left_eq : splitChild? row12112Orientation.signs box12112_11_gram589_run0 0 0 2 8 (-132860308170439) false = box12112_11_gram589_left := by decide +kernel

private def box12112_11_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram589_run0 0 0 2 8 (-132860308170439) true).map Grid.toRows)
private def box12112_11_gram589_right : Option (Grid 12) := box12112_11_gram589_rightRows.map Grid.ofRows
private theorem box12112_11_gram589_right_eq : splitChild? row12112Orientation.signs box12112_11_gram589_run0 0 0 2 8 (-132860308170439) true = box12112_11_gram589_right := by decide +kernel

private def box12112_11_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram589_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_11_gram590_run0 : Option (Grid 12) := box12112_11_gram590_run0Rows.map Grid.ofRows
private theorem box12112_11_gram590_run0_eq : (box12112_11_gram589_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_11_gram590_run0 := by decide +kernel

private theorem box12112_11_gram590_run : box12112_11_gram589_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_11_gram590_run0 :=
  box12112_11_gram590_run0_eq

def box12112_11_gram590 : Tree 12 := .close 1 0x8032
private theorem box12112_11_gram590_checked : box12112_11_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram589_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram590_run (by decide +kernel)

private def box12112_11_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram589_right.bind (run row12112Orientation.signs 24 0xb873b263b372b263b372b362439193b6b263b982b372b362b873b263b372b362b263b372b362b263b372b3627285b263))).map Grid.toRows)
private def box12112_11_gram591_run0 : Option (Grid 12) := box12112_11_gram591_run0Rows.map Grid.ofRows
private theorem box12112_11_gram591_run0_eq : (box12112_11_gram589_right.bind (run row12112Orientation.signs 24 0xb873b263b372b263b372b362439193b6b263b982b372b362b873b263b372b362b263b372b362b263b372b3627285b263)) = box12112_11_gram591_run0 := by decide +kernel

private theorem box12112_11_gram591_run : box12112_11_gram589_right.bind (run row12112Orientation.signs 24 0xb873b263b372b263b372b362439193b6b263b982b372b362b873b263b372b362b263b372b362b263b372b3627285b263) = box12112_11_gram591_run0 :=
  box12112_11_gram591_run0_eq

private def box12112_11_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram591_run0 0 0 3 6 (121949845418798) false).map Grid.toRows)
private def box12112_11_gram591_left : Option (Grid 12) := box12112_11_gram591_leftRows.map Grid.ofRows
private theorem box12112_11_gram591_left_eq : splitChild? row12112Orientation.signs box12112_11_gram591_run0 0 0 3 6 (121949845418798) false = box12112_11_gram591_left := by decide +kernel

private def box12112_11_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram591_run0 0 0 3 6 (121949845418798) true).map Grid.toRows)
private def box12112_11_gram591_right : Option (Grid 12) := box12112_11_gram591_rightRows.map Grid.ofRows
private theorem box12112_11_gram591_right_eq : splitChild? row12112Orientation.signs box12112_11_gram591_run0 0 0 3 6 (121949845418798) true = box12112_11_gram591_right := by decide +kernel

private def box12112_11_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram591_left.bind (run row12112Orientation.signs 32 0xa042a2b142b1b271b421421042a5b1a4b263b372b172b362a152b432403143214210a2b8a8b542a572b3b873b563b263b372b36243914031a2b893b6a8b5b873b563b2637263b372b36293624391927193b67683b2637263b982b372b3629362916265326132))).map Grid.toRows)
private def box12112_11_gram592_run0 : Option (Grid 12) := box12112_11_gram592_run0Rows.map Grid.ofRows
private theorem box12112_11_gram592_run0_eq : (box12112_11_gram591_left.bind (run row12112Orientation.signs 32 0xa042a2b142b1b271b421421042a5b1a4b263b372b172b362a152b432403143214210a2b8a8b542a572b3b873b563b263b372b36243914031a2b893b6a8b5b873b563b2637263b372b36293624391927193b67683b2637263b982b372b3629362916265326132)) = box12112_11_gram592_run0 := by decide +kernel

private def box12112_11_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram592_run0.bind (run row12112Orientation.signs 19 0xa042a2b142b1b271b421421042a5b1a4b263b372b172b362a152b432403143214210a2b8a8b5))).map Grid.toRows)
private def box12112_11_gram592_run32 : Option (Grid 12) := box12112_11_gram592_run32Rows.map Grid.ofRows
private theorem box12112_11_gram592_run32_eq : (box12112_11_gram592_run0.bind (run row12112Orientation.signs 19 0xa042a2b142b1b271b421421042a5b1a4b263b372b172b362a152b432403143214210a2b8a8b5)) = box12112_11_gram592_run32 := by decide +kernel

private theorem box12112_11_gram592_run : box12112_11_gram591_left.bind (run row12112Orientation.signs 51 0xa042a2b142b1b271b421421042a5b1a4b263b372b172b362a152b432403143214210a2b8a8b542a572b3b873b563b263b372b36243914031a2b893b6a8b5b873b563b2637263b372b36293624391927193b67683b2637263b982b372b3629362916265326132) = box12112_11_gram592_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa042a2b142b1b271b421421042a5b1a4b263b372b172b362a152b432403143214210a2b8a8b542a572b3b873b563b263b372b36243914031a2b893b6a8b5b873b563b2637263b372b36293624391927193b67683b2637263b982b372b3629362916265326132 box12112_11_gram592_run0_eq (box12112_11_gram592_run32_eq)

def box12112_11_gram592 : Tree 12 := .close 51 0xa042a2b142b1b271b421421042a5b1a4b263b372b172b362a152b432403143214210a2b8a8b542a572b3b873b563b263b372b36243914031a2b893b6a8b5b873b563b2637263b372b36293624391927193b67683b2637263b982b372b3629362916265326132
private theorem box12112_11_gram592_checked : box12112_11_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram591_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram592_run (by decide +kernel)

private def box12112_11_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram591_right.bind (run row12112Orientation.signs 29 0xb14242b14251b421b48051ba42a5b1a4b583b873b263b372b172b362a152b4804210a2b8a8b572b3b873b073b563b263b063b362653260324031))).map Grid.toRows)
private def box12112_11_gram593_run0 : Option (Grid 12) := box12112_11_gram593_run0Rows.map Grid.ofRows
private theorem box12112_11_gram593_run0_eq : (box12112_11_gram591_right.bind (run row12112Orientation.signs 29 0xb14242b14251b421b48051ba42a5b1a4b583b873b263b372b172b362a152b4804210a2b8a8b572b3b873b073b563b263b063b362653260324031)) = box12112_11_gram593_run0 := by decide +kernel

private theorem box12112_11_gram593_run : box12112_11_gram591_right.bind (run row12112Orientation.signs 29 0xb14242b14251b421b48051ba42a5b1a4b583b873b263b372b172b362a152b4804210a2b8a8b572b3b873b073b563b263b063b362653260324031) = box12112_11_gram593_run0 :=
  box12112_11_gram593_run0_eq

def box12112_11_gram593 : Tree 12 := .close 29 0xb14242b14251b421b48051ba42a5b1a4b583b873b263b372b172b362a152b4804210a2b8a8b572b3b873b073b563b263b063b362653260324031
private theorem box12112_11_gram593_checked : box12112_11_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram591_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram593_run (by decide +kernel)

def box12112_11_gram591 : Tree 12 := .split 24 0xb873b263b372b263b372b362439193b6b263b982b372b362b873b263b372b362b263b372b362b263b372b3627285b263 3 6 (121949845418798) box12112_11_gram592 box12112_11_gram593
private theorem box12112_11_gram591_checked : box12112_11_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram589_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram591_run box12112_11_gram591_left_eq box12112_11_gram591_right_eq box12112_11_gram592_checked box12112_11_gram593_checked

def box12112_11_gram589 : Tree 12 := .split 7 0x752172639271a194768391626132 2 8 (-132860308170439) box12112_11_gram590 box12112_11_gram591
private theorem box12112_11_gram589_checked : box12112_11_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram588_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram589_run box12112_11_gram589_left_eq box12112_11_gram589_right_eq box12112_11_gram590_checked box12112_11_gram591_checked

private def box12112_11_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram588_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b1729172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6a8b5728572b35493b58395837583b873b2634253b36240317521a7b8b38793b6b5865386b8738673b263b3624391823176216521b980b38793b6b873b2638163b063b3629162b062906261326032))).map Grid.toRows)
private def box12112_11_gram594_run0 : Option (Grid 12) := box12112_11_gram594_run0Rows.map Grid.ofRows
private theorem box12112_11_gram594_run0_eq : (box12112_11_gram588_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b1729172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6a8b5728572b35493b58395837583b873b2634253b36240317521a7b8b38793b6b5865386b8738673b263b3624391823176216521b980b38793b6b873b2638163b063b3629162b062906261326032)) = box12112_11_gram594_run0 := by decide +kernel

private def box12112_11_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram594_run0.bind (run row12112Orientation.signs 25 0xb1a4a194a953b453b1729172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6a8b5728572b35493b58395837583))).map Grid.toRows)
private def box12112_11_gram594_run32 : Option (Grid 12) := box12112_11_gram594_run32Rows.map Grid.ofRows
private theorem box12112_11_gram594_run32_eq : (box12112_11_gram594_run0.bind (run row12112Orientation.signs 25 0xb1a4a194a953b453b1729172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6a8b5728572b35493b58395837583)) = box12112_11_gram594_run32 := by decide +kernel

private theorem box12112_11_gram594_run : box12112_11_gram588_right.bind (run row12112Orientation.signs 57 0xb1a4a194a953b453b1729172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6a8b5728572b35493b58395837583b873b2634253b36240317521a7b8b38793b6b5865386b8738673b263b3624391823176216521b980b38793b6b873b2638163b063b3629162b062906261326032) = box12112_11_gram594_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb1a4a194a953b453b1729172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6a8b5728572b35493b58395837583b873b2634253b36240317521a7b8b38793b6b5865386b8738673b263b3624391823176216521b980b38793b6b873b2638163b063b3629162b062906261326032 box12112_11_gram594_run0_eq (box12112_11_gram594_run32_eq)

def box12112_11_gram594 : Tree 12 := .close 57 0xb1a4a194a953b453b1729172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6a8b5728572b35493b58395837583b873b2634253b36240317521a7b8b38793b6b5865386b8738673b263b3624391823176216521b980b38793b6b873b2638163b063b3629162b062906261326032
private theorem box12112_11_gram594_checked : box12112_11_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram588_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram594_run (by decide +kernel)

def box12112_11_gram588 : Tree 12 := .split 19 0xb387b873b263b362b387b873b263b387b873b3625132927151868673b173b263516265326132 3 6 (133957653013271) box12112_11_gram589 box12112_11_gram594
private theorem box12112_11_gram588_checked : box12112_11_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram587_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram588_run box12112_11_gram588_left_eq box12112_11_gram588_right_eq box12112_11_gram589_checked box12112_11_gram594_checked

private def box12112_11_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram587_right.bind (run row12112Orientation.signs 5 0x86526583867376216130))).map Grid.toRows)
private def box12112_11_gram595_run0 : Option (Grid 12) := box12112_11_gram595_run0Rows.map Grid.ofRows
private theorem box12112_11_gram595_run0_eq : (box12112_11_gram587_right.bind (run row12112Orientation.signs 5 0x86526583867376216130)) = box12112_11_gram595_run0 := by decide +kernel

private theorem box12112_11_gram595_run : box12112_11_gram587_right.bind (run row12112Orientation.signs 5 0x86526583867376216130) = box12112_11_gram595_run0 :=
  box12112_11_gram595_run0_eq

def box12112_11_gram595 : Tree 12 := .close 5 0x86526583867376216130
private theorem box12112_11_gram595_checked : box12112_11_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram595_run (by decide +kernel)

def box12112_11_gram587 : Tree 12 := .split 20 0x32106582762121303210728386738132613260328231213032102130321021306120321072302130 3 6 (157973268202217) box12112_11_gram588 box12112_11_gram595
private theorem box12112_11_gram587_checked : box12112_11_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram577_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram587_run box12112_11_gram587_left_eq box12112_11_gram587_right_eq box12112_11_gram588_checked box12112_11_gram595_checked

def box12112_11_gram577 : Tree 12 := .split 0 0x0 2 3 (77640292251352) box12112_11_gram578 box12112_11_gram587
private theorem box12112_11_gram577_checked : box12112_11_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram576_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram577_run box12112_11_gram577_left_eq box12112_11_gram577_right_eq box12112_11_gram578_checked box12112_11_gram587_checked

private theorem box12112_11_gram596_run : box12112_11_gram576_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram576_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram576_right

private def box12112_11_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram576_right 0 0 2 3 (85246305202613) false).map Grid.toRows)
private def box12112_11_gram596_left : Option (Grid 12) := box12112_11_gram596_leftRows.map Grid.ofRows
private theorem box12112_11_gram596_left_eq : splitChild? row12112Orientation.signs box12112_11_gram576_right 0 0 2 3 (85246305202613) false = box12112_11_gram596_left := by decide +kernel

private def box12112_11_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram576_right 0 0 2 3 (85246305202613) true).map Grid.toRows)
private def box12112_11_gram596_right : Option (Grid 12) := box12112_11_gram596_rightRows.map Grid.ofRows
private theorem box12112_11_gram596_right_eq : splitChild? row12112Orientation.signs box12112_11_gram576_right 0 0 2 3 (85246305202613) true = box12112_11_gram596_right := by decide +kernel

private theorem box12112_11_gram597_run : box12112_11_gram596_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram596_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram596_left

private def box12112_11_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram596_left 0 0 3 6 (157973268202217) false).map Grid.toRows)
private def box12112_11_gram597_left : Option (Grid 12) := box12112_11_gram597_leftRows.map Grid.ofRows
private theorem box12112_11_gram597_left_eq : splitChild? row12112Orientation.signs box12112_11_gram596_left 0 0 3 6 (157973268202217) false = box12112_11_gram597_left := by decide +kernel

private def box12112_11_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram596_left 0 0 3 6 (157973268202217) true).map Grid.toRows)
private def box12112_11_gram597_right : Option (Grid 12) := box12112_11_gram597_rightRows.map Grid.ofRows
private theorem box12112_11_gram597_right_eq : splitChild? row12112Orientation.signs box12112_11_gram596_left 0 0 3 6 (157973268202217) true = box12112_11_gram597_right := by decide +kernel

private def box12112_11_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram597_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263))).map Grid.toRows)
private def box12112_11_gram598_run0 : Option (Grid 12) := box12112_11_gram598_run0Rows.map Grid.ofRows
private theorem box12112_11_gram598_run0_eq : (box12112_11_gram597_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263)) = box12112_11_gram598_run0 := by decide +kernel

private def box12112_11_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram598_run0.bind (run row12112Orientation.signs 19 0xb38732b6b873b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_11_gram598_run32 : Option (Grid 12) := box12112_11_gram598_run32Rows.map Grid.ofRows
private theorem box12112_11_gram598_run32_eq : (box12112_11_gram598_run0.bind (run row12112Orientation.signs 19 0xb38732b6b873b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_11_gram598_run32 := by decide +kernel

private theorem box12112_11_gram598_run : box12112_11_gram597_left.bind (run row12112Orientation.signs 51 0xb38732b6b873b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263) = box12112_11_gram598_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb38732b6b873b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 box12112_11_gram598_run0_eq (box12112_11_gram598_run32_eq)

private def box12112_11_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram598_run32 0 0 2 8 (-66143816184665) false).map Grid.toRows)
private def box12112_11_gram598_left : Option (Grid 12) := box12112_11_gram598_leftRows.map Grid.ofRows
private theorem box12112_11_gram598_left_eq : splitChild? row12112Orientation.signs box12112_11_gram598_run32 0 0 2 8 (-66143816184665) false = box12112_11_gram598_left := by decide +kernel

private def box12112_11_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram598_run32 0 0 2 8 (-66143816184665) true).map Grid.toRows)
private def box12112_11_gram598_right : Option (Grid 12) := box12112_11_gram598_rightRows.map Grid.ofRows
private theorem box12112_11_gram598_right_eq : splitChild? row12112Orientation.signs box12112_11_gram598_run32 0 0 2 8 (-66143816184665) true = box12112_11_gram598_right := by decide +kernel

private def box12112_11_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram598_left.bind (run row12112Orientation.signs 2 0x65826130))).map Grid.toRows)
private def box12112_11_gram599_run0 : Option (Grid 12) := box12112_11_gram599_run0Rows.map Grid.ofRows
private theorem box12112_11_gram599_run0_eq : (box12112_11_gram598_left.bind (run row12112Orientation.signs 2 0x65826130)) = box12112_11_gram599_run0 := by decide +kernel

private theorem box12112_11_gram599_run : box12112_11_gram598_left.bind (run row12112Orientation.signs 2 0x65826130) = box12112_11_gram599_run0 :=
  box12112_11_gram599_run0_eq

private def box12112_11_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram599_run0 0 0 2 3 (55620355847209) false).map Grid.toRows)
private def box12112_11_gram599_left : Option (Grid 12) := box12112_11_gram599_leftRows.map Grid.ofRows
private theorem box12112_11_gram599_left_eq : splitChild? row12112Orientation.signs box12112_11_gram599_run0 0 0 2 3 (55620355847209) false = box12112_11_gram599_left := by decide +kernel

private def box12112_11_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram599_run0 0 0 2 3 (55620355847209) true).map Grid.toRows)
private def box12112_11_gram599_right : Option (Grid 12) := box12112_11_gram599_rightRows.map Grid.ofRows
private theorem box12112_11_gram599_right_eq : splitChild? row12112Orientation.signs box12112_11_gram599_run0 0 0 2 3 (55620355847209) true = box12112_11_gram599_right := by decide +kernel

private def box12112_11_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram599_left.bind (run row12112Orientation.signs 3 0x32b6b283b362))).map Grid.toRows)
private def box12112_11_gram600_run0 : Option (Grid 12) := box12112_11_gram600_run0Rows.map Grid.ofRows
private theorem box12112_11_gram600_run0_eq : (box12112_11_gram599_left.bind (run row12112Orientation.signs 3 0x32b6b283b362)) = box12112_11_gram600_run0 := by decide +kernel

private theorem box12112_11_gram600_run : box12112_11_gram599_left.bind (run row12112Orientation.signs 3 0x32b6b283b362) = box12112_11_gram600_run0 :=
  box12112_11_gram600_run0_eq

def box12112_11_gram600 : Tree 12 := .close 3 0x32b6b283b362
private theorem box12112_11_gram600_checked : box12112_11_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram599_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram600_run (by decide +kernel)

private def box12112_11_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram599_right.bind (run row12112Orientation.signs 28 0xb387b873b263b387b873b3625132b38751867183b873b26361825182b36251628130b387b873b263b3628162806286526532613260322130))).map Grid.toRows)
private def box12112_11_gram601_run0 : Option (Grid 12) := box12112_11_gram601_run0Rows.map Grid.ofRows
private theorem box12112_11_gram601_run0_eq : (box12112_11_gram599_right.bind (run row12112Orientation.signs 28 0xb387b873b263b387b873b3625132b38751867183b873b26361825182b36251628130b387b873b263b3628162806286526532613260322130)) = box12112_11_gram601_run0 := by decide +kernel

private theorem box12112_11_gram601_run : box12112_11_gram599_right.bind (run row12112Orientation.signs 28 0xb387b873b263b387b873b3625132b38751867183b873b26361825182b36251628130b387b873b263b3628162806286526532613260322130) = box12112_11_gram601_run0 :=
  box12112_11_gram601_run0_eq

private def box12112_11_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram601_run0 0 0 3 6 (133957653013271) false).map Grid.toRows)
private def box12112_11_gram601_left : Option (Grid 12) := box12112_11_gram601_leftRows.map Grid.ofRows
private theorem box12112_11_gram601_left_eq : splitChild? row12112Orientation.signs box12112_11_gram601_run0 0 0 3 6 (133957653013271) false = box12112_11_gram601_left := by decide +kernel

private def box12112_11_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram601_run0 0 0 3 6 (133957653013271) true).map Grid.toRows)
private def box12112_11_gram601_right : Option (Grid 12) := box12112_11_gram601_rightRows.map Grid.ofRows
private theorem box12112_11_gram601_right_eq : splitChild? row12112Orientation.signs box12112_11_gram601_run0 0 0 3 6 (133957653013271) true = box12112_11_gram601_right := by decide +kernel

private def box12112_11_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram601_left.bind (run row12112Orientation.signs 22 0x72b3b2837283b873b263b372728582b3b873b263b372b3627231752172807230728570837563b2637063b362))).map Grid.toRows)
private def box12112_11_gram602_run0 : Option (Grid 12) := box12112_11_gram602_run0Rows.map Grid.ofRows
private theorem box12112_11_gram602_run0_eq : (box12112_11_gram601_left.bind (run row12112Orientation.signs 22 0x72b3b2837283b873b263b372728582b3b873b263b372b3627231752172807230728570837563b2637063b362)) = box12112_11_gram602_run0 := by decide +kernel

private theorem box12112_11_gram602_run : box12112_11_gram601_left.bind (run row12112Orientation.signs 22 0x72b3b2837283b873b263b372728582b3b873b263b372b3627231752172807230728570837563b2637063b362) = box12112_11_gram602_run0 :=
  box12112_11_gram602_run0_eq

def box12112_11_gram602 : Tree 12 := .close 22 0x72b3b2837283b873b263b372728582b3b873b263b372b3627231752172807230728570837563b2637063b362
private theorem box12112_11_gram602_checked : box12112_11_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram601_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram602_run (by decide +kernel)

private def box12112_11_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram601_right.bind (run row12112Orientation.signs 9 0x873272803280823072307083706380626032))).map Grid.toRows)
private def box12112_11_gram603_run0 : Option (Grid 12) := box12112_11_gram603_run0Rows.map Grid.ofRows
private theorem box12112_11_gram603_run0_eq : (box12112_11_gram601_right.bind (run row12112Orientation.signs 9 0x873272803280823072307083706380626032)) = box12112_11_gram603_run0 := by decide +kernel

private theorem box12112_11_gram603_run : box12112_11_gram601_right.bind (run row12112Orientation.signs 9 0x873272803280823072307083706380626032) = box12112_11_gram603_run0 :=
  box12112_11_gram603_run0_eq

def box12112_11_gram603 : Tree 12 := .close 9 0x873272803280823072307083706380626032
private theorem box12112_11_gram603_checked : box12112_11_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram601_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram603_run (by decide +kernel)

def box12112_11_gram601 : Tree 12 := .split 28 0xb387b873b263b387b873b3625132b38751867183b873b26361825182b36251628130b387b873b263b3628162806286526532613260322130 3 6 (133957653013271) box12112_11_gram602 box12112_11_gram603
private theorem box12112_11_gram601_checked : box12112_11_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram599_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram601_run box12112_11_gram601_left_eq box12112_11_gram601_right_eq box12112_11_gram602_checked box12112_11_gram603_checked

def box12112_11_gram599 : Tree 12 := .split 2 0x65826130 2 3 (55620355847209) box12112_11_gram600 box12112_11_gram601
private theorem box12112_11_gram599_checked : box12112_11_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram598_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram599_run box12112_11_gram599_left_eq box12112_11_gram599_right_eq box12112_11_gram600_checked box12112_11_gram601_checked

private def box12112_11_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram598_right.bind (run row12112Orientation.signs 5 0xb283b863b263b3628620))).map Grid.toRows)
private def box12112_11_gram604_run0 : Option (Grid 12) := box12112_11_gram604_run0Rows.map Grid.ofRows
private theorem box12112_11_gram604_run0_eq : (box12112_11_gram598_right.bind (run row12112Orientation.signs 5 0xb283b863b263b3628620)) = box12112_11_gram604_run0 := by decide +kernel

private theorem box12112_11_gram604_run : box12112_11_gram598_right.bind (run row12112Orientation.signs 5 0xb283b863b263b3628620) = box12112_11_gram604_run0 :=
  box12112_11_gram604_run0_eq

def box12112_11_gram604 : Tree 12 := .close 5 0xb283b863b263b3628620
private theorem box12112_11_gram604_checked : box12112_11_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram598_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram604_run (by decide +kernel)

def box12112_11_gram598 : Tree 12 := .split 51 0xb38732b6b873b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 2 8 (-66143816184665) box12112_11_gram599 box12112_11_gram604
private theorem box12112_11_gram598_checked : box12112_11_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram597_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram598_run box12112_11_gram598_left_eq box12112_11_gram598_right_eq box12112_11_gram599_checked box12112_11_gram604_checked

private def box12112_11_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram597_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362))).map Grid.toRows)
private def box12112_11_gram605_run0 : Option (Grid 12) := box12112_11_gram605_run0Rows.map Grid.ofRows
private theorem box12112_11_gram605_run0_eq : (box12112_11_gram597_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362)) = box12112_11_gram605_run0 := by decide +kernel

private theorem box12112_11_gram605_run : box12112_11_gram597_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362) = box12112_11_gram605_run0 :=
  box12112_11_gram605_run0_eq

def box12112_11_gram605 : Tree 12 := .close 6 0x32b6b386b387b8738673b362
private theorem box12112_11_gram605_checked : box12112_11_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram597_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram605_run (by decide +kernel)

def box12112_11_gram597 : Tree 12 := .split 0 0x0 3 6 (157973268202217) box12112_11_gram598 box12112_11_gram605
private theorem box12112_11_gram597_checked : box12112_11_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram596_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram597_run box12112_11_gram597_left_eq box12112_11_gram597_right_eq box12112_11_gram598_checked box12112_11_gram605_checked

private def box12112_11_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram596_right.bind (run row12112Orientation.signs 32 0x65829162816272838673927182317621213032107283816261328231213032102130321086738162763261322130612032107283867321303210425372302130))).map Grid.toRows)
private def box12112_11_gram606_run0 : Option (Grid 12) := box12112_11_gram606_run0Rows.map Grid.ofRows
private theorem box12112_11_gram606_run0_eq : (box12112_11_gram596_right.bind (run row12112Orientation.signs 32 0x65829162816272838673927182317621213032107283816261328231213032102130321086738162763261322130612032107283867321303210425372302130)) = box12112_11_gram606_run0 := by decide +kernel

private theorem box12112_11_gram606_run : box12112_11_gram596_right.bind (run row12112Orientation.signs 32 0x65829162816272838673927182317621213032107283816261328231213032102130321086738162763261322130612032107283867321303210425372302130) = box12112_11_gram606_run0 :=
  box12112_11_gram606_run0_eq

private def box12112_11_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram606_run0 0 0 3 6 (157973268202217) false).map Grid.toRows)
private def box12112_11_gram606_left : Option (Grid 12) := box12112_11_gram606_leftRows.map Grid.ofRows
private theorem box12112_11_gram606_left_eq : splitChild? row12112Orientation.signs box12112_11_gram606_run0 0 0 3 6 (157973268202217) false = box12112_11_gram606_left := by decide +kernel

private def box12112_11_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram606_run0 0 0 3 6 (157973268202217) true).map Grid.toRows)
private def box12112_11_gram606_right : Option (Grid 12) := box12112_11_gram606_rightRows.map Grid.ofRows
private theorem box12112_11_gram606_right_eq : splitChild? row12112Orientation.signs box12112_11_gram606_run0 0 0 3 6 (157973268202217) true = box12112_11_gram606_right := by decide +kernel

private def box12112_11_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram606_left.bind (run row12112Orientation.signs 32 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031762143214210b3877285b873b263b36291629062439140317521b387b873b26361826082b362936291625132439192718231723170318621b120b3875186a1947183b873b2637263b06370636082b36293629162816251628062865265326132603292718231))).map Grid.toRows)
private def box12112_11_gram607_run0 : Option (Grid 12) := box12112_11_gram607_run0Rows.map Grid.ofRows
private theorem box12112_11_gram607_run0_eq : (box12112_11_gram606_left.bind (run row12112Orientation.signs 32 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031762143214210b3877285b873b263b36291629062439140317521b387b873b26361826082b362936291625132439192718231723170318621b120b3875186a1947183b873b2637263b06370636082b36293629162816251628062865265326132603292718231)) = box12112_11_gram607_run0 := by decide +kernel

private def box12112_11_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram607_run0.bind (run row12112Orientation.signs 32 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031762143214210b3877285b873b263b36291629062439140317521b387b873b26361826082b362))).map Grid.toRows)
private def box12112_11_gram607_run32 : Option (Grid 12) := box12112_11_gram607_run32Rows.map Grid.ofRows
private theorem box12112_11_gram607_run32_eq : (box12112_11_gram607_run0.bind (run row12112Orientation.signs 32 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031762143214210b3877285b873b263b36291629062439140317521b387b873b26361826082b362)) = box12112_11_gram607_run32 := by decide +kernel

private def box12112_11_gram607_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram607_run32.bind (run row12112Orientation.signs 32 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b263))).map Grid.toRows)
private def box12112_11_gram607_run64 : Option (Grid 12) := box12112_11_gram607_run64Rows.map Grid.ofRows
private theorem box12112_11_gram607_run64_eq : (box12112_11_gram607_run32.bind (run row12112Orientation.signs 32 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b263)) = box12112_11_gram607_run64 := by decide +kernel

private def box12112_11_gram607_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram607_run64.bind (run row12112Orientation.signs 5 0xb071b061703161b7b073))).map Grid.toRows)
private def box12112_11_gram607_run96 : Option (Grid 12) := box12112_11_gram607_run96Rows.map Grid.ofRows
private theorem box12112_11_gram607_run96_eq : (box12112_11_gram607_run64.bind (run row12112Orientation.signs 5 0xb071b061703161b7b073)) = box12112_11_gram607_run96 := by decide +kernel

private theorem box12112_11_gram607_run : box12112_11_gram606_left.bind (run row12112Orientation.signs 101 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031762143214210b3877285b873b263b36291629062439140317521b387b873b26361826082b362936291625132439192718231723170318621b120b3875186a1947183b873b2637263b06370636082b36293629162816251628062865265326132603292718231) = box12112_11_gram607_run96 :=
  run_from_eq row12112Orientation.signs 32 69 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031762143214210b3877285b873b263b36291629062439140317521b387b873b26361826082b362936291625132439192718231723170318621b120b3875186a1947183b873b2637263b06370636082b36293629162816251628062865265326132603292718231 box12112_11_gram607_run0_eq (run_from_eq row12112Orientation.signs 32 37 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031762143214210b3877285b873b263b36291629062439140317521b387b873b26361826082b362 box12112_11_gram607_run32_eq (run_from_eq row12112Orientation.signs 32 5 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b263 box12112_11_gram607_run64_eq (box12112_11_gram607_run96_eq)))

def box12112_11_gram607 : Tree 12 := .close 101 0xb071b061703161b7b073b06371b2b172b342b142b432b261432142304296b1a4b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031762143214210b3877285b873b263b36291629062439140317521b387b873b26361826082b362936291625132439192718231723170318621b120b3875186a1947183b873b2637263b06370636082b36293629162816251628062865265326132603292718231
private theorem box12112_11_gram607_checked : box12112_11_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram606_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram607_run (by decide +kernel)

private def box12112_11_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram606_right.bind (run row12112Orientation.signs 5 0x86206083867380626032))).map Grid.toRows)
private def box12112_11_gram608_run0 : Option (Grid 12) := box12112_11_gram608_run0Rows.map Grid.ofRows
private theorem box12112_11_gram608_run0_eq : (box12112_11_gram606_right.bind (run row12112Orientation.signs 5 0x86206083867380626032)) = box12112_11_gram608_run0 := by decide +kernel

private theorem box12112_11_gram608_run : box12112_11_gram606_right.bind (run row12112Orientation.signs 5 0x86206083867380626032) = box12112_11_gram608_run0 :=
  box12112_11_gram608_run0_eq

def box12112_11_gram608 : Tree 12 := .close 5 0x86206083867380626032
private theorem box12112_11_gram608_checked : box12112_11_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram606_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram608_run (by decide +kernel)

def box12112_11_gram606 : Tree 12 := .split 32 0x65829162816272838673927182317621213032107283816261328231213032102130321086738162763261322130612032107283867321303210425372302130 3 6 (157973268202217) box12112_11_gram607 box12112_11_gram608
private theorem box12112_11_gram606_checked : box12112_11_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram596_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram606_run box12112_11_gram606_left_eq box12112_11_gram606_right_eq box12112_11_gram607_checked box12112_11_gram608_checked

def box12112_11_gram596 : Tree 12 := .split 0 0x0 2 3 (85246305202613) box12112_11_gram597 box12112_11_gram606
private theorem box12112_11_gram596_checked : box12112_11_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram576_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram596_run box12112_11_gram596_left_eq box12112_11_gram596_right_eq box12112_11_gram597_checked box12112_11_gram606_checked

def box12112_11_gram576 : Tree 12 := .split 0 0x0 2 8 (-112764043649813) box12112_11_gram577 box12112_11_gram596
theorem box12112_11_gram576_checked : box12112_11_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram576_run box12112_11_gram576_left_eq box12112_11_gram576_right_eq box12112_11_gram577_checked box12112_11_gram596_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
