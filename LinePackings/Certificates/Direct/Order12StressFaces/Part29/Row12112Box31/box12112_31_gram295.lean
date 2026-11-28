module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_31_gram295_run : box12112_31_gram294_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram294_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram294_left

private def box12112_31_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram294_left 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram295_left : Option (Grid 12) := box12112_31_gram295_leftRows.map Grid.ofRows
private theorem box12112_31_gram295_left_eq : splitChild? row12112Orientation.signs box12112_31_gram294_left 0 0 2 8 (-153676122173987) false = box12112_31_gram295_left := by decide +kernel

private def box12112_31_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram294_left 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram295_right : Option (Grid 12) := box12112_31_gram295_rightRows.map Grid.ofRows
private theorem box12112_31_gram295_right_eq : splitChild? row12112Orientation.signs box12112_31_gram294_left 0 0 2 8 (-153676122173987) true = box12112_31_gram295_right := by decide +kernel

private def box12112_31_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram295_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372a285b263b372928672858673b173b263b3727632753271327285b2637532b38772857283b86350828632))).map Grid.toRows)
private def box12112_31_gram296_run0 : Option (Grid 12) := box12112_31_gram296_run0Rows.map Grid.ofRows
private theorem box12112_31_gram296_run0_eq : (box12112_31_gram295_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372a285b263b372928672858673b173b263b3727632753271327285b2637532b38772857283b86350828632)) = box12112_31_gram296_run0 := by decide +kernel

private theorem box12112_31_gram296_run : box12112_31_gram295_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372a285b263b372928672858673b173b263b3727632753271327285b2637532b38772857283b86350828632) = box12112_31_gram296_run0 :=
  box12112_31_gram296_run0_eq

private def box12112_31_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram296_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram296_left : Option (Grid 12) := box12112_31_gram296_leftRows.map Grid.ofRows
private theorem box12112_31_gram296_left_eq : splitChild? row12112Orientation.signs box12112_31_gram296_run0 0 0 2 3 (36331608302049) false = box12112_31_gram296_left := by decide +kernel

private def box12112_31_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram296_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram296_right : Option (Grid 12) := box12112_31_gram296_rightRows.map Grid.ofRows
private theorem box12112_31_gram296_right_eq : splitChild? row12112Orientation.signs box12112_31_gram296_run0 0 0 2 3 (36331608302049) true = box12112_31_gram296_right := by decide +kernel

private def box12112_31_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram296_left.bind (run row12112Orientation.signs 7 0x4210a8b5b863b563b37265322130))).map Grid.toRows)
private def box12112_31_gram297_run0 : Option (Grid 12) := box12112_31_gram297_run0Rows.map Grid.ofRows
private theorem box12112_31_gram297_run0_eq : (box12112_31_gram296_left.bind (run row12112Orientation.signs 7 0x4210a8b5b863b563b37265322130)) = box12112_31_gram297_run0 := by decide +kernel

private theorem box12112_31_gram297_run : box12112_31_gram296_left.bind (run row12112Orientation.signs 7 0x4210a8b5b863b563b37265322130) = box12112_31_gram297_run0 :=
  box12112_31_gram297_run0_eq

private def box12112_31_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram297_run0 0 0 3 6 (4662040155617) false).map Grid.toRows)
private def box12112_31_gram297_left : Option (Grid 12) := box12112_31_gram297_leftRows.map Grid.ofRows
private theorem box12112_31_gram297_left_eq : splitChild? row12112Orientation.signs box12112_31_gram297_run0 0 0 3 6 (4662040155617) false = box12112_31_gram297_left := by decide +kernel

private def box12112_31_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram297_run0 0 0 3 6 (4662040155617) true).map Grid.toRows)
private def box12112_31_gram297_right : Option (Grid 12) := box12112_31_gram297_rightRows.map Grid.ofRows
private theorem box12112_31_gram297_right_eq : splitChild? row12112Orientation.signs box12112_31_gram297_run0 0 0 3 6 (4662040155617) true = box12112_31_gram297_right := by decide +kernel

private def box12112_31_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram297_left.bind (run row12112Orientation.signs 8 0xb063a085867350628632763261326032))).map Grid.toRows)
private def box12112_31_gram298_run0 : Option (Grid 12) := box12112_31_gram298_run0Rows.map Grid.ofRows
private theorem box12112_31_gram298_run0_eq : (box12112_31_gram297_left.bind (run row12112Orientation.signs 8 0xb063a085867350628632763261326032)) = box12112_31_gram298_run0 := by decide +kernel

private theorem box12112_31_gram298_run : box12112_31_gram297_left.bind (run row12112Orientation.signs 8 0xb063a085867350628632763261326032) = box12112_31_gram298_run0 :=
  box12112_31_gram298_run0_eq

private def box12112_31_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram298_run0 0 0 2 8 (-159278395721532) false).map Grid.toRows)
private def box12112_31_gram298_left : Option (Grid 12) := box12112_31_gram298_leftRows.map Grid.ofRows
private theorem box12112_31_gram298_left_eq : splitChild? row12112Orientation.signs box12112_31_gram298_run0 0 0 2 8 (-159278395721532) false = box12112_31_gram298_left := by decide +kernel

private def box12112_31_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram298_run0 0 0 2 8 (-159278395721532) true).map Grid.toRows)
private def box12112_31_gram298_right : Option (Grid 12) := box12112_31_gram298_rightRows.map Grid.ofRows
private theorem box12112_31_gram298_right_eq : splitChild? row12112Orientation.signs box12112_31_gram298_run0 0 0 2 8 (-159278395721532) true = box12112_31_gram298_right := by decide +kernel

private def box12112_31_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram298_left.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532a150a0b89286a8b5728575837283816351635382b0825082b8328632b1328032))).map Grid.toRows)
private def box12112_31_gram299_run0 : Option (Grid 12) := box12112_31_gram299_run0Rows.map Grid.ofRows
private theorem box12112_31_gram299_run0_eq : (box12112_31_gram298_left.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532a150a0b89286a8b5728575837283816351635382b0825082b8328632b1328032)) = box12112_31_gram299_run0 := by decide +kernel

private theorem box12112_31_gram299_run : box12112_31_gram298_left.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532a150a0b89286a8b5728575837283816351635382b0825082b8328632b1328032) = box12112_31_gram299_run0 :=
  box12112_31_gram299_run0_eq

def box12112_31_gram299 : Tree 12 := .close 27 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532a150a0b89286a8b5728575837283816351635382b0825082b8328632b1328032
private theorem box12112_31_gram299_checked : box12112_31_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram299_run (by decide +kernel)

private def box12112_31_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram298_right.bind (run row12112Orientation.signs 26 0xa0b8b372b263b063b872b372a051a8b5b563b263b872b372a194b2635163b3729172653271329286728575825382508286528032))).map Grid.toRows)
private def box12112_31_gram300_run0 : Option (Grid 12) := box12112_31_gram300_run0Rows.map Grid.ofRows
private theorem box12112_31_gram300_run0_eq : (box12112_31_gram298_right.bind (run row12112Orientation.signs 26 0xa0b8b372b263b063b872b372a051a8b5b563b263b872b372a194b2635163b3729172653271329286728575825382508286528032)) = box12112_31_gram300_run0 := by decide +kernel

private theorem box12112_31_gram300_run : box12112_31_gram298_right.bind (run row12112Orientation.signs 26 0xa0b8b372b263b063b872b372a051a8b5b563b263b872b372a194b2635163b3729172653271329286728575825382508286528032) = box12112_31_gram300_run0 :=
  box12112_31_gram300_run0_eq

private def box12112_31_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram300_run0 0 0 2 3 (33378856215019) false).map Grid.toRows)
private def box12112_31_gram300_left : Option (Grid 12) := box12112_31_gram300_leftRows.map Grid.ofRows
private theorem box12112_31_gram300_left_eq : splitChild? row12112Orientation.signs box12112_31_gram300_run0 0 0 2 3 (33378856215019) false = box12112_31_gram300_left := by decide +kernel

private def box12112_31_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram300_run0 0 0 2 3 (33378856215019) true).map Grid.toRows)
private def box12112_31_gram300_right : Option (Grid 12) := box12112_31_gram300_rightRows.map Grid.ofRows
private theorem box12112_31_gram300_right_eq : splitChild? row12112Orientation.signs box12112_31_gram300_run0 0 0 2 3 (33378856215019) true = box12112_31_gram300_right := by decide +kernel

private def box12112_31_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram300_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a194b563816351635382b372917286326532b13271326132a1502130))).map Grid.toRows)
private def box12112_31_gram301_run0 : Option (Grid 12) := box12112_31_gram301_run0Rows.map Grid.ofRows
private theorem box12112_31_gram301_run0_eq : (box12112_31_gram300_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a194b563816351635382b372917286326532b13271326132a1502130)) = box12112_31_gram301_run0 := by decide +kernel

private theorem box12112_31_gram301_run : box12112_31_gram300_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a194b563816351635382b372917286326532b13271326132a1502130) = box12112_31_gram301_run0 :=
  box12112_31_gram301_run0_eq

def box12112_31_gram301 : Tree 12 := .close 18 0x51baa1b8a8b5b1a5a194b563816351635382b372917286326532b13271326132a1502130
private theorem box12112_31_gram301_checked : box12112_31_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram300_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram301_run (by decide +kernel)

private def box12112_31_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram300_right.bind (run row12112Orientation.signs 11 0xb1a5a194b563516353829172b13271326132a1502130))).map Grid.toRows)
private def box12112_31_gram302_run0 : Option (Grid 12) := box12112_31_gram302_run0Rows.map Grid.ofRows
private theorem box12112_31_gram302_run0_eq : (box12112_31_gram300_right.bind (run row12112Orientation.signs 11 0xb1a5a194b563516353829172b13271326132a1502130)) = box12112_31_gram302_run0 := by decide +kernel

private theorem box12112_31_gram302_run : box12112_31_gram300_right.bind (run row12112Orientation.signs 11 0xb1a5a194b563516353829172b13271326132a1502130) = box12112_31_gram302_run0 :=
  box12112_31_gram302_run0_eq

def box12112_31_gram302 : Tree 12 := .close 11 0xb1a5a194b563516353829172b13271326132a1502130
private theorem box12112_31_gram302_checked : box12112_31_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram302_run (by decide +kernel)

def box12112_31_gram300 : Tree 12 := .split 26 0xa0b8b372b263b063b872b372a051a8b5b563b263b872b372a194b2635163b3729172653271329286728575825382508286528032 2 3 (33378856215019) box12112_31_gram301 box12112_31_gram302
private theorem box12112_31_gram300_checked : box12112_31_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram300_run box12112_31_gram300_left_eq box12112_31_gram300_right_eq box12112_31_gram301_checked box12112_31_gram302_checked

def box12112_31_gram298 : Tree 12 := .split 8 0xb063a085867350628632763261326032 2 8 (-159278395721532) box12112_31_gram299 box12112_31_gram300
private theorem box12112_31_gram298_checked : box12112_31_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram297_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram298_run box12112_31_gram298_left_eq box12112_31_gram298_right_eq box12112_31_gram299_checked box12112_31_gram300_checked

private def box12112_31_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram297_right.bind (run row12112Orientation.signs 23 0xb263b063b372b263b372b263b372b263b372b263b372b263b372b263b3727285a085756350628652763265326132))).map Grid.toRows)
private def box12112_31_gram303_run0 : Option (Grid 12) := box12112_31_gram303_run0Rows.map Grid.ofRows
private theorem box12112_31_gram303_run0_eq : (box12112_31_gram297_right.bind (run row12112Orientation.signs 23 0xb263b063b372b263b372b263b372b263b372b263b372b263b372b263b3727285a085756350628652763265326132)) = box12112_31_gram303_run0 := by decide +kernel

private theorem box12112_31_gram303_run : box12112_31_gram297_right.bind (run row12112Orientation.signs 23 0xb263b063b372b263b372b263b372b263b372b263b372b263b372b263b3727285a085756350628652763265326132) = box12112_31_gram303_run0 :=
  box12112_31_gram303_run0_eq

private def box12112_31_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram303_run0 0 0 2 8 (-159278395721532) false).map Grid.toRows)
private def box12112_31_gram303_left : Option (Grid 12) := box12112_31_gram303_leftRows.map Grid.ofRows
private theorem box12112_31_gram303_left_eq : splitChild? row12112Orientation.signs box12112_31_gram303_run0 0 0 2 8 (-159278395721532) false = box12112_31_gram303_left := by decide +kernel

private def box12112_31_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram303_run0 0 0 2 8 (-159278395721532) true).map Grid.toRows)
private def box12112_31_gram303_right : Option (Grid 12) := box12112_31_gram303_rightRows.map Grid.ofRows
private theorem box12112_31_gram303_right_eq : splitChild? row12112Orientation.signs box12112_31_gram303_run0 0 0 2 8 (-159278395721532) true = box12112_31_gram303_right := by decide +kernel

private def box12112_31_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram303_left.bind (run row12112Orientation.signs 21 0x51bab1a5a194b563917265327132a150a0b89286a8b57283b863b56351635382b08250828632b1328032))).map Grid.toRows)
private def box12112_31_gram304_run0 : Option (Grid 12) := box12112_31_gram304_run0Rows.map Grid.ofRows
private theorem box12112_31_gram304_run0_eq : (box12112_31_gram303_left.bind (run row12112Orientation.signs 21 0x51bab1a5a194b563917265327132a150a0b89286a8b57283b863b56351635382b08250828632b1328032)) = box12112_31_gram304_run0 := by decide +kernel

private theorem box12112_31_gram304_run : box12112_31_gram303_left.bind (run row12112Orientation.signs 21 0x51bab1a5a194b563917265327132a150a0b89286a8b57283b863b56351635382b08250828632b1328032) = box12112_31_gram304_run0 :=
  box12112_31_gram304_run0_eq

def box12112_31_gram304 : Tree 12 := .close 21 0x51bab1a5a194b563917265327132a150a0b89286a8b57283b863b56351635382b08250828632b1328032
private theorem box12112_31_gram304_checked : box12112_31_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram303_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram304_run (by decide +kernel)

private def box12112_31_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram303_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b43274327431643142314310429643b264514251405154ba9265b563b2639582b372b4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b2635163b3729172653271329286728575638163538250828652))).map Grid.toRows)
private def box12112_31_gram305_run0 : Option (Grid 12) := box12112_31_gram305_run0Rows.map Grid.ofRows
private theorem box12112_31_gram305_run0_eq : (box12112_31_gram303_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b43274327431643142314310429643b264514251405154ba9265b563b2639582b372b4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b2635163b3729172653271329286728575638163538250828652)) = box12112_31_gram305_run0 := by decide +kernel

private def box12112_31_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram305_run0.bind (run row12112Orientation.signs 20 0x81966194917474b2b43274327431643142314310429643b264514251405154ba9265b563b2639582))).map Grid.toRows)
private def box12112_31_gram305_run32 : Option (Grid 12) := box12112_31_gram305_run32Rows.map Grid.ofRows
private theorem box12112_31_gram305_run32_eq : (box12112_31_gram305_run0.bind (run row12112Orientation.signs 20 0x81966194917474b2b43274327431643142314310429643b264514251405154ba9265b563b2639582)) = box12112_31_gram305_run32 := by decide +kernel

private theorem box12112_31_gram305_run : box12112_31_gram303_right.bind (run row12112Orientation.signs 52 0x81966194917474b2b43274327431643142314310429643b264514251405154ba9265b563b2639582b372b4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b2635163b3729172653271329286728575638163538250828652) = box12112_31_gram305_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x81966194917474b2b43274327431643142314310429643b264514251405154ba9265b563b2639582b372b4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b2635163b3729172653271329286728575638163538250828652 box12112_31_gram305_run0_eq (box12112_31_gram305_run32_eq)

def box12112_31_gram305 : Tree 12 := .close 52 0x81966194917474b2b43274327431643142314310429643b264514251405154ba9265b563b2639582b372b4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b2635163b3729172653271329286728575638163538250828652
private theorem box12112_31_gram305_checked : box12112_31_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram303_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram305_run (by decide +kernel)

def box12112_31_gram303 : Tree 12 := .split 23 0xb263b063b372b263b372b263b372b263b372b263b372b263b372b263b3727285a085756350628652763265326132 2 8 (-159278395721532) box12112_31_gram304 box12112_31_gram305
private theorem box12112_31_gram303_checked : box12112_31_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram297_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram303_run box12112_31_gram303_left_eq box12112_31_gram303_right_eq box12112_31_gram304_checked box12112_31_gram305_checked

def box12112_31_gram297 : Tree 12 := .split 7 0x4210a8b5b863b563b37265322130 3 6 (4662040155617) box12112_31_gram298 box12112_31_gram303
private theorem box12112_31_gram297_checked : box12112_31_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram296_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram297_run box12112_31_gram297_left_eq box12112_31_gram297_right_eq box12112_31_gram298_checked box12112_31_gram303_checked

private def box12112_31_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram296_right.bind (run row12112Orientation.signs 25 0x51bab1a5b563b372a1726532b1327132a251a72151207285a194758372839183b2635382b372936281327132513292712130))).map Grid.toRows)
private def box12112_31_gram306_run0 : Option (Grid 12) := box12112_31_gram306_run0Rows.map Grid.ofRows
private theorem box12112_31_gram306_run0_eq : (box12112_31_gram296_right.bind (run row12112Orientation.signs 25 0x51bab1a5b563b372a1726532b1327132a251a72151207285a194758372839183b2635382b372936281327132513292712130)) = box12112_31_gram306_run0 := by decide +kernel

private theorem box12112_31_gram306_run : box12112_31_gram296_right.bind (run row12112Orientation.signs 25 0x51bab1a5b563b372a1726532b1327132a251a72151207285a194758372839183b2635382b372936281327132513292712130) = box12112_31_gram306_run0 :=
  box12112_31_gram306_run0_eq

def box12112_31_gram306 : Tree 12 := .close 25 0x51bab1a5b563b372a1726532b1327132a251a72151207285a194758372839183b2635382b372936281327132513292712130
private theorem box12112_31_gram306_checked : box12112_31_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram296_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram306_run (by decide +kernel)

def box12112_31_gram296 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372a285b263b372928672858673b173b263b3727632753271327285b2637532b38772857283b86350828632 2 3 (36331608302049) box12112_31_gram297 box12112_31_gram306
private theorem box12112_31_gram296_checked : box12112_31_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram295_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram296_run box12112_31_gram296_left_eq box12112_31_gram296_right_eq box12112_31_gram297_checked box12112_31_gram306_checked

private def box12112_31_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram295_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b173b263b3727285b263753272855082))).map Grid.toRows)
private def box12112_31_gram307_run0 : Option (Grid 12) := box12112_31_gram307_run0Rows.map Grid.ofRows
private theorem box12112_31_gram307_run0_eq : (box12112_31_gram295_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b173b263b3727285b263753272855082)) = box12112_31_gram307_run0 := by decide +kernel

private theorem box12112_31_gram307_run : box12112_31_gram295_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b173b263b3727285b263753272855082) = box12112_31_gram307_run0 :=
  box12112_31_gram307_run0_eq

private def box12112_31_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram307_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram307_left : Option (Grid 12) := box12112_31_gram307_leftRows.map Grid.ofRows
private theorem box12112_31_gram307_left_eq : splitChild? row12112Orientation.signs box12112_31_gram307_run0 0 0 2 3 (36331608302049) false = box12112_31_gram307_left := by decide +kernel

private def box12112_31_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram307_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram307_right : Option (Grid 12) := box12112_31_gram307_rightRows.map Grid.ofRows
private theorem box12112_31_gram307_right_eq : splitChild? row12112Orientation.signs box12112_31_gram307_run0 0 0 2 3 (36331608302049) true = box12112_31_gram307_right := by decide +kernel

private def box12112_31_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram307_left.bind (run row12112Orientation.signs 32 0xb1a4a142b432b13242314310a25343b2b3724251405154baa3b5b563b263b372b432425154baa3b6b563b2635163b3726532513242107283b2635382b37261322130))).map Grid.toRows)
private def box12112_31_gram308_run0 : Option (Grid 12) := box12112_31_gram308_run0Rows.map Grid.ofRows
private theorem box12112_31_gram308_run0_eq : (box12112_31_gram307_left.bind (run row12112Orientation.signs 32 0xb1a4a142b432b13242314310a25343b2b3724251405154baa3b5b563b263b372b432425154baa3b6b563b2635163b3726532513242107283b2635382b37261322130)) = box12112_31_gram308_run0 := by decide +kernel

private def box12112_31_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram308_run0.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_31_gram308_run32 : Option (Grid 12) := box12112_31_gram308_run32Rows.map Grid.ofRows
private theorem box12112_31_gram308_run32_eq : (box12112_31_gram308_run0.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_31_gram308_run32 := by decide +kernel

private theorem box12112_31_gram308_run : box12112_31_gram307_left.bind (run row12112Orientation.signs 33 0xb1a4a142b432b13242314310a25343b2b3724251405154baa3b5b563b263b372b432425154baa3b6b563b2635163b3726532513242107283b2635382b37261322130) = box12112_31_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a4a142b432b13242314310a25343b2b3724251405154baa3b5b563b263b372b432425154baa3b6b563b2635163b3726532513242107283b2635382b37261322130 box12112_31_gram308_run0_eq (box12112_31_gram308_run32_eq)

def box12112_31_gram308 : Tree 12 := .close 33 0xb1a4a142b432b13242314310a25343b2b3724251405154baa3b5b563b263b372b432425154baa3b6b563b2635163b3726532513242107283b2635382b37261322130
private theorem box12112_31_gram308_checked : box12112_31_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram308_run (by decide +kernel)

private def box12112_31_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram307_right.bind (run row12112Orientation.signs 10 0xb37271327283b263b37286528632513280322130))).map Grid.toRows)
private def box12112_31_gram309_run0 : Option (Grid 12) := box12112_31_gram309_run0Rows.map Grid.ofRows
private theorem box12112_31_gram309_run0_eq : (box12112_31_gram307_right.bind (run row12112Orientation.signs 10 0xb37271327283b263b37286528632513280322130)) = box12112_31_gram309_run0 := by decide +kernel

private theorem box12112_31_gram309_run : box12112_31_gram307_right.bind (run row12112Orientation.signs 10 0xb37271327283b263b37286528632513280322130) = box12112_31_gram309_run0 :=
  box12112_31_gram309_run0_eq

private def box12112_31_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram309_run0 0 0 3 6 (4662040155617) false).map Grid.toRows)
private def box12112_31_gram309_left : Option (Grid 12) := box12112_31_gram309_leftRows.map Grid.ofRows
private theorem box12112_31_gram309_left_eq : splitChild? row12112Orientation.signs box12112_31_gram309_run0 0 0 3 6 (4662040155617) false = box12112_31_gram309_left := by decide +kernel

private def box12112_31_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram309_run0 0 0 3 6 (4662040155617) true).map Grid.toRows)
private def box12112_31_gram309_right : Option (Grid 12) := box12112_31_gram309_rightRows.map Grid.ofRows
private theorem box12112_31_gram309_right_eq : splitChild? row12112Orientation.signs box12112_31_gram309_run0 0 0 3 6 (4662040155617) true = box12112_31_gram309_right := by decide +kernel

private def box12112_31_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram309_left.bind (run row12112Orientation.signs 32 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372b263b372b032a051a150a0b8a8b5a1949183b863b563b263b3729362b0329271a051a1949183b263b372936292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a65350628632653261326032))).map Grid.toRows)
private def box12112_31_gram310_run0 : Option (Grid 12) := box12112_31_gram310_run0Rows.map Grid.ofRows
private theorem box12112_31_gram310_run0_eq : (box12112_31_gram309_left.bind (run row12112Orientation.signs 32 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372b263b372b032a051a150a0b8a8b5a1949183b863b563b263b3729362b0329271a051a1949183b263b372936292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a65350628632653261326032)) = box12112_31_gram310_run0 := by decide +kernel

private def box12112_31_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram310_run0.bind (run row12112Orientation.signs 24 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372b263b372b032a051a150a0b8a8b5a1949183b863b563b263))).map Grid.toRows)
private def box12112_31_gram310_run32 : Option (Grid 12) := box12112_31_gram310_run32Rows.map Grid.ofRows
private theorem box12112_31_gram310_run32_eq : (box12112_31_gram310_run0.bind (run row12112Orientation.signs 24 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372b263b372b032a051a150a0b8a8b5a1949183b863b563b263)) = box12112_31_gram310_run32 := by decide +kernel

private theorem box12112_31_gram310_run : box12112_31_gram309_left.bind (run row12112Orientation.signs 56 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372b263b372b032a051a150a0b8a8b5a1949183b863b563b263b3729362b0329271a051a1949183b263b372936292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a65350628632653261326032) = box12112_31_gram310_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372b263b372b032a051a150a0b8a8b5a1949183b863b563b263b3729362b0329271a051a1949183b263b372936292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a65350628632653261326032 box12112_31_gram310_run0_eq (box12112_31_gram310_run32_eq)

private def box12112_31_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram310_run32 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram310_left : Option (Grid 12) := box12112_31_gram310_leftRows.map Grid.ofRows
private theorem box12112_31_gram310_left_eq : splitChild? row12112Orientation.signs box12112_31_gram310_run32 0 0 2 8 (-148073848626442) false = box12112_31_gram310_left := by decide +kernel

private def box12112_31_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram310_run32 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram310_right : Option (Grid 12) := box12112_31_gram310_rightRows.map Grid.ofRows
private theorem box12112_31_gram310_right_eq : splitChild? row12112Orientation.signs box12112_31_gram310_run32 0 0 2 8 (-148073848626442) true = box12112_31_gram310_right := by decide +kernel

private def box12112_31_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram310_left.bind (run row12112Orientation.signs 20 0xb532b5a1b3215321a150512051baa0b8a8b5b1a5a1949183b863b563516353825082863281328032))).map Grid.toRows)
private def box12112_31_gram311_run0 : Option (Grid 12) := box12112_31_gram311_run0Rows.map Grid.ofRows
private theorem box12112_31_gram311_run0_eq : (box12112_31_gram310_left.bind (run row12112Orientation.signs 20 0xb532b5a1b3215321a150512051baa0b8a8b5b1a5a1949183b863b563516353825082863281328032)) = box12112_31_gram311_run0 := by decide +kernel

private theorem box12112_31_gram311_run : box12112_31_gram310_left.bind (run row12112Orientation.signs 20 0xb532b5a1b3215321a150512051baa0b8a8b5b1a5a1949183b863b563516353825082863281328032) = box12112_31_gram311_run0 :=
  box12112_31_gram311_run0_eq

def box12112_31_gram311 : Tree 12 := .close 20 0xb532b5a1b3215321a150512051baa0b8a8b5b1a5a1949183b863b563516353825082863281328032
private theorem box12112_31_gram311_checked : box12112_31_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram310_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram311_run (by decide +kernel)

private def box12112_31_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram310_right.bind (run row12112Orientation.signs 22 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b863b563516350636582538286328132))).map Grid.toRows)
private def box12112_31_gram312_run0 : Option (Grid 12) := box12112_31_gram312_run0Rows.map Grid.ofRows
private theorem box12112_31_gram312_run0_eq : (box12112_31_gram310_right.bind (run row12112Orientation.signs 22 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b863b563516350636582538286328132)) = box12112_31_gram312_run0 := by decide +kernel

private theorem box12112_31_gram312_run : box12112_31_gram310_right.bind (run row12112Orientation.signs 22 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b863b563516350636582538286328132) = box12112_31_gram312_run0 :=
  box12112_31_gram312_run0_eq

def box12112_31_gram312 : Tree 12 := .close 22 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b863b563516350636582538286328132
private theorem box12112_31_gram312_checked : box12112_31_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram310_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram312_run (by decide +kernel)

def box12112_31_gram310 : Tree 12 := .split 56 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372b263b372b032a051a150a0b8a8b5a1949183b863b563b263b3729362b0329271a051a1949183b263b372936292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a65350628632653261326032 2 8 (-148073848626442) box12112_31_gram311 box12112_31_gram312
private theorem box12112_31_gram310_checked : box12112_31_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram309_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram310_run box12112_31_gram310_left_eq box12112_31_gram310_right_eq box12112_31_gram311_checked box12112_31_gram312_checked

private def box12112_31_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram309_right.bind (run row12112Orientation.signs 32 0xa0b8b132b032a051a150a0b8a8b5a051b863b563b263b372a1949183b263b3729362b03292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a653806250628652653261326032))).map Grid.toRows)
private def box12112_31_gram313_run0 : Option (Grid 12) := box12112_31_gram313_run0Rows.map Grid.ofRows
private theorem box12112_31_gram313_run0_eq : (box12112_31_gram309_right.bind (run row12112Orientation.signs 32 0xa0b8b132b032a051a150a0b8a8b5a051b863b563b263b372a1949183b263b3729362b03292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a653806250628652653261326032)) = box12112_31_gram313_run0 := by decide +kernel

private def box12112_31_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram313_run0.bind (run row12112Orientation.signs 9 0xa0b8b132b032a051a150a0b8a8b5a051b863))).map Grid.toRows)
private def box12112_31_gram313_run32 : Option (Grid 12) := box12112_31_gram313_run32Rows.map Grid.ofRows
private theorem box12112_31_gram313_run32_eq : (box12112_31_gram313_run0.bind (run row12112Orientation.signs 9 0xa0b8b132b032a051a150a0b8a8b5a051b863)) = box12112_31_gram313_run32 := by decide +kernel

private theorem box12112_31_gram313_run : box12112_31_gram309_right.bind (run row12112Orientation.signs 41 0xa0b8b132b032a051a150a0b8a8b5a051b863b563b263b372a1949183b263b3729362b03292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a653806250628652653261326032) = box12112_31_gram313_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa0b8b132b032a051a150a0b8a8b5a051b863b563b263b372a1949183b263b3729362b03292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a653806250628652653261326032 box12112_31_gram313_run0_eq (box12112_31_gram313_run32_eq)

private def box12112_31_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram313_run32 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram313_left : Option (Grid 12) := box12112_31_gram313_leftRows.map Grid.ofRows
private theorem box12112_31_gram313_left_eq : splitChild? row12112Orientation.signs box12112_31_gram313_run32 0 0 2 8 (-148073848626442) false = box12112_31_gram313_left := by decide +kernel

private def box12112_31_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram313_run32 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram313_right : Option (Grid 12) := box12112_31_gram313_rightRows.map Grid.ofRows
private theorem box12112_31_gram313_right_eq : splitChild? row12112Orientation.signs box12112_31_gram313_run32 0 0 2 8 (-148073848626442) true = box12112_31_gram313_right := by decide +kernel

private def box12112_31_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram313_left.bind (run row12112Orientation.signs 10 0x805151bab1a5a1949183b563516353828132a150))).map Grid.toRows)
private def box12112_31_gram314_run0 : Option (Grid 12) := box12112_31_gram314_run0Rows.map Grid.ofRows
private theorem box12112_31_gram314_run0_eq : (box12112_31_gram313_left.bind (run row12112Orientation.signs 10 0x805151bab1a5a1949183b563516353828132a150)) = box12112_31_gram314_run0 := by decide +kernel

private theorem box12112_31_gram314_run : box12112_31_gram313_left.bind (run row12112Orientation.signs 10 0x805151bab1a5a1949183b563516353828132a150) = box12112_31_gram314_run0 :=
  box12112_31_gram314_run0_eq

def box12112_31_gram314 : Tree 12 := .close 10 0x805151bab1a5a1949183b563516353828132a150
private theorem box12112_31_gram314_checked : box12112_31_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram313_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram314_run (by decide +kernel)

private def box12112_31_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram313_right.bind (run row12112Orientation.signs 23 0xb1a2b172a152a2b1a251a15051baa0b8a8b5b1a5a19472839183b863b5635163506365825382806286328132a150))).map Grid.toRows)
private def box12112_31_gram315_run0 : Option (Grid 12) := box12112_31_gram315_run0Rows.map Grid.ofRows
private theorem box12112_31_gram315_run0_eq : (box12112_31_gram313_right.bind (run row12112Orientation.signs 23 0xb1a2b172a152a2b1a251a15051baa0b8a8b5b1a5a19472839183b863b5635163506365825382806286328132a150)) = box12112_31_gram315_run0 := by decide +kernel

private theorem box12112_31_gram315_run : box12112_31_gram313_right.bind (run row12112Orientation.signs 23 0xb1a2b172a152a2b1a251a15051baa0b8a8b5b1a5a19472839183b863b5635163506365825382806286328132a150) = box12112_31_gram315_run0 :=
  box12112_31_gram315_run0_eq

def box12112_31_gram315 : Tree 12 := .close 23 0xb1a2b172a152a2b1a251a15051baa0b8a8b5b1a5a19472839183b863b5635163506365825382806286328132a150
private theorem box12112_31_gram315_checked : box12112_31_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram315_run (by decide +kernel)

def box12112_31_gram313 : Tree 12 := .split 41 0xa0b8b132b032a051a150a0b8a8b5a051b863b563b263b372a1949183b263b3729362b03292719183b263b372936292719183b263b37293629271a0b69286b2638163b063a653806250628652653261326032 2 8 (-148073848626442) box12112_31_gram314 box12112_31_gram315
private theorem box12112_31_gram313_checked : box12112_31_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram309_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram313_run box12112_31_gram313_left_eq box12112_31_gram313_right_eq box12112_31_gram314_checked box12112_31_gram315_checked

def box12112_31_gram309 : Tree 12 := .split 10 0xb37271327283b263b37286528632513280322130 3 6 (4662040155617) box12112_31_gram310 box12112_31_gram313
private theorem box12112_31_gram309_checked : box12112_31_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram309_run box12112_31_gram309_left_eq box12112_31_gram309_right_eq box12112_31_gram310_checked box12112_31_gram313_checked

def box12112_31_gram307 : Tree 12 := .split 12 0xb263b372b263b372b173b263b3727285b263753272855082 2 3 (36331608302049) box12112_31_gram308 box12112_31_gram309
private theorem box12112_31_gram307_checked : box12112_31_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram307_run box12112_31_gram307_left_eq box12112_31_gram307_right_eq box12112_31_gram308_checked box12112_31_gram309_checked

def box12112_31_gram295 : Tree 12 := .split 0 0x0 2 8 (-153676122173987) box12112_31_gram296 box12112_31_gram307
theorem box12112_31_gram295_checked : box12112_31_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram294_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram295_run box12112_31_gram295_left_eq box12112_31_gram295_right_eq box12112_31_gram296_checked box12112_31_gram307_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
