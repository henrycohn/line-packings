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
private theorem box12112_16_gram712_run : box12112_16_gram430_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram430_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram430_right

private def box12112_16_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram430_right 0 0 2 8 (-114579561372767) false).map Grid.toRows)
private def box12112_16_gram712_left : Option (Grid 12) := box12112_16_gram712_leftRows.map Grid.ofRows
private theorem box12112_16_gram712_left_eq : splitChild? row12112Orientation.signs box12112_16_gram430_right 0 0 2 8 (-114579561372767) false = box12112_16_gram712_left := by decide +kernel

private def box12112_16_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram430_right 0 0 2 8 (-114579561372767) true).map Grid.toRows)
private def box12112_16_gram712_right : Option (Grid 12) := box12112_16_gram712_rightRows.map Grid.ofRows
private theorem box12112_16_gram712_right_eq : splitChild? row12112Orientation.signs box12112_16_gram430_right 0 0 2 8 (-114579561372767) true = box12112_16_gram712_right := by decide +kernel

private theorem box12112_16_gram713_run : box12112_16_gram712_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram712_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram712_left

private def box12112_16_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram712_left 0 0 2 3 (77743248606387) false).map Grid.toRows)
private def box12112_16_gram713_left : Option (Grid 12) := box12112_16_gram713_leftRows.map Grid.ofRows
private theorem box12112_16_gram713_left_eq : splitChild? row12112Orientation.signs box12112_16_gram712_left 0 0 2 3 (77743248606387) false = box12112_16_gram713_left := by decide +kernel

private def box12112_16_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram712_left 0 0 2 3 (77743248606387) true).map Grid.toRows)
private def box12112_16_gram713_right : Option (Grid 12) := box12112_16_gram713_rightRows.map Grid.ofRows
private theorem box12112_16_gram713_right_eq : splitChild? row12112Orientation.signs box12112_16_gram712_left 0 0 2 3 (77743248606387) true = box12112_16_gram713_right := by decide +kernel

private def box12112_16_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram713_left.bind (run row12112Orientation.signs 1 0xb362))).map Grid.toRows)
private def box12112_16_gram714_run0 : Option (Grid 12) := box12112_16_gram714_run0Rows.map Grid.ofRows
private theorem box12112_16_gram714_run0_eq : (box12112_16_gram713_left.bind (run row12112Orientation.signs 1 0xb362)) = box12112_16_gram714_run0 := by decide +kernel

private theorem box12112_16_gram714_run : box12112_16_gram713_left.bind (run row12112Orientation.signs 1 0xb362) = box12112_16_gram714_run0 :=
  box12112_16_gram714_run0_eq

private def box12112_16_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram714_run0 0 0 3 6 (159178235740855) false).map Grid.toRows)
private def box12112_16_gram714_left : Option (Grid 12) := box12112_16_gram714_leftRows.map Grid.ofRows
private theorem box12112_16_gram714_left_eq : splitChild? row12112Orientation.signs box12112_16_gram714_run0 0 0 3 6 (159178235740855) false = box12112_16_gram714_left := by decide +kernel

private def box12112_16_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram714_run0 0 0 3 6 (159178235740855) true).map Grid.toRows)
private def box12112_16_gram714_right : Option (Grid 12) := box12112_16_gram714_rightRows.map Grid.ofRows
private theorem box12112_16_gram714_right_eq : splitChild? row12112Orientation.signs box12112_16_gram714_run0 0 0 3 6 (159178235740855) true = box12112_16_gram714_right := by decide +kernel

private def box12112_16_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram714_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130))).map Grid.toRows)
private def box12112_16_gram715_run0 : Option (Grid 12) := box12112_16_gram715_run0Rows.map Grid.ofRows
private theorem box12112_16_gram715_run0_eq : (box12112_16_gram714_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130)) = box12112_16_gram715_run0 := by decide +kernel

private def box12112_16_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram715_run0.bind (run row12112Orientation.signs 26 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387))).map Grid.toRows)
private def box12112_16_gram715_run32 : Option (Grid 12) := box12112_16_gram715_run32Rows.map Grid.ofRows
private theorem box12112_16_gram715_run32_eq : (box12112_16_gram715_run0.bind (run row12112Orientation.signs 26 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387)) = box12112_16_gram715_run32 := by decide +kernel

private theorem box12112_16_gram715_run : box12112_16_gram714_left.bind (run row12112Orientation.signs 58 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130) = box12112_16_gram715_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130 box12112_16_gram715_run0_eq (box12112_16_gram715_run32_eq)

private def box12112_16_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram715_run32 0 0 2 8 (-160753824860105) false).map Grid.toRows)
private def box12112_16_gram715_left : Option (Grid 12) := box12112_16_gram715_leftRows.map Grid.ofRows
private theorem box12112_16_gram715_left_eq : splitChild? row12112Orientation.signs box12112_16_gram715_run32 0 0 2 8 (-160753824860105) false = box12112_16_gram715_left := by decide +kernel

private def box12112_16_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram715_run32 0 0 2 8 (-160753824860105) true).map Grid.toRows)
private def box12112_16_gram715_right : Option (Grid 12) := box12112_16_gram715_rightRows.map Grid.ofRows
private theorem box12112_16_gram715_right_eq : splitChild? row12112Orientation.signs box12112_16_gram715_run32 0 0 2 8 (-160753824860105) true = box12112_16_gram715_right := by decide +kernel

private def box12112_16_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram715_left.bind (run row12112Orientation.signs 8 0x803232b6b387b873b362b263b3623285))).map Grid.toRows)
private def box12112_16_gram716_run0 : Option (Grid 12) := box12112_16_gram716_run0Rows.map Grid.ofRows
private theorem box12112_16_gram716_run0_eq : (box12112_16_gram715_left.bind (run row12112Orientation.signs 8 0x803232b6b387b873b362b263b3623285)) = box12112_16_gram716_run0 := by decide +kernel

private theorem box12112_16_gram716_run : box12112_16_gram715_left.bind (run row12112Orientation.signs 8 0x803232b6b387b873b362b263b3623285) = box12112_16_gram716_run0 :=
  box12112_16_gram716_run0_eq

def box12112_16_gram716 : Tree 12 := .close 8 0x803232b6b387b873b362b263b3623285
private theorem box12112_16_gram716_checked : box12112_16_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram715_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram716_run (by decide +kernel)

private def box12112_16_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram715_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_16_gram717_run0 : Option (Grid 12) := box12112_16_gram717_run0Rows.map Grid.ofRows
private theorem box12112_16_gram717_run0_eq : (box12112_16_gram715_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_16_gram717_run0 := by decide +kernel

private def box12112_16_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram717_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_16_gram717_run32 : Option (Grid 12) := box12112_16_gram717_run32Rows.map Grid.ofRows
private theorem box12112_16_gram717_run32_eq : (box12112_16_gram717_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_16_gram717_run32 := by decide +kernel

private theorem box12112_16_gram717_run : box12112_16_gram715_right.bind (run row12112Orientation.signs 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_16_gram717_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 box12112_16_gram717_run0_eq (box12112_16_gram717_run32_eq)

private def box12112_16_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram717_run32 0 0 3 6 (135303309437561) false).map Grid.toRows)
private def box12112_16_gram717_left : Option (Grid 12) := box12112_16_gram717_leftRows.map Grid.ofRows
private theorem box12112_16_gram717_left_eq : splitChild? row12112Orientation.signs box12112_16_gram717_run32 0 0 3 6 (135303309437561) false = box12112_16_gram717_left := by decide +kernel

private def box12112_16_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram717_run32 0 0 3 6 (135303309437561) true).map Grid.toRows)
private def box12112_16_gram717_right : Option (Grid 12) := box12112_16_gram717_rightRows.map Grid.ofRows
private theorem box12112_16_gram717_right_eq : splitChild? row12112Orientation.signs box12112_16_gram717_run32 0 0 3 6 (135303309437561) true = box12112_16_gram717_right := by decide +kernel

private def box12112_16_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram717_left.bind (run row12112Orientation.signs 32 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653232b65186728576b372b386737563b2638163b36276326532613221305120b38732b6728576b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362))).map Grid.toRows)
private def box12112_16_gram718_run0 : Option (Grid 12) := box12112_16_gram718_run0Rows.map Grid.ofRows
private theorem box12112_16_gram718_run0_eq : (box12112_16_gram717_left.bind (run row12112Orientation.signs 32 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653232b65186728576b372b386737563b2638163b36276326532613221305120b38732b6728576b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362)) = box12112_16_gram718_run0 := by decide +kernel

private def box12112_16_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram718_run0.bind (run row12112Orientation.signs 32 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653232b65186728576b372b38673))).map Grid.toRows)
private def box12112_16_gram718_run32 : Option (Grid 12) := box12112_16_gram718_run32Rows.map Grid.ofRows
private theorem box12112_16_gram718_run32_eq : (box12112_16_gram718_run0.bind (run row12112Orientation.signs 32 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653232b65186728576b372b38673)) = box12112_16_gram718_run32 := by decide +kernel

private def box12112_16_gram718_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram718_run32.bind (run row12112Orientation.signs 32 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563))).map Grid.toRows)
private def box12112_16_gram718_run64 : Option (Grid 12) := box12112_16_gram718_run64Rows.map Grid.ofRows
private theorem box12112_16_gram718_run64_eq : (box12112_16_gram718_run32.bind (run row12112Orientation.signs 32 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563)) = box12112_16_gram718_run64 := by decide +kernel

private def box12112_16_gram718_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram718_run64.bind (run row12112Orientation.signs 4 0x217371b2b1a2a152))).map Grid.toRows)
private def box12112_16_gram718_run96 : Option (Grid 12) := box12112_16_gram718_run96Rows.map Grid.ofRows
private theorem box12112_16_gram718_run96_eq : (box12112_16_gram718_run64.bind (run row12112Orientation.signs 4 0x217371b2b1a2a152)) = box12112_16_gram718_run96 := by decide +kernel

private theorem box12112_16_gram718_run : box12112_16_gram717_left.bind (run row12112Orientation.signs 100 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653232b65186728576b372b386737563b2638163b36276326532613221305120b38732b6728576b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362) = box12112_16_gram718_run96 :=
  run_from_eq row12112Orientation.signs 32 68 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653232b65186728576b372b386737563b2638163b36276326532613221305120b38732b6728576b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362 box12112_16_gram718_run0_eq (run_from_eq row12112Orientation.signs 32 36 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653232b65186728576b372b38673 box12112_16_gram718_run32_eq (run_from_eq row12112Orientation.signs 32 4 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563 box12112_16_gram718_run64_eq (box12112_16_gram718_run96_eq)))

def box12112_16_gram718 : Tree 12 := .close 100 0x217371b2b1a2a152b1325132a251213051baa2b832b6a8b5a194b583b873b263b372b1729172b362a152b532b13271325132213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653253b832b6728576b3b873b5637563b263b372b362653232b65186728576b372b386737563b2638163b36276326532613221305120b38732b6728576b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362
private theorem box12112_16_gram718_checked : box12112_16_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram717_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram718_run (by decide +kernel)

private def box12112_16_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram717_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_16_gram719_run0 : Option (Grid 12) := box12112_16_gram719_run0Rows.map Grid.ofRows
private theorem box12112_16_gram719_run0_eq : (box12112_16_gram717_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_16_gram719_run0 := by decide +kernel

private theorem box12112_16_gram719_run : box12112_16_gram717_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_16_gram719_run0 :=
  box12112_16_gram719_run0_eq

def box12112_16_gram719 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_16_gram719_checked : box12112_16_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram717_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram719_run (by decide +kernel)

def box12112_16_gram717 : Tree 12 := .split 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 3 6 (135303309437561) box12112_16_gram718 box12112_16_gram719
private theorem box12112_16_gram717_checked : box12112_16_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram715_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram717_run box12112_16_gram717_left_eq box12112_16_gram717_right_eq box12112_16_gram718_checked box12112_16_gram719_checked

def box12112_16_gram715 : Tree 12 := .split 58 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b8738673b2636130 2 8 (-160753824860105) box12112_16_gram716 box12112_16_gram717
private theorem box12112_16_gram715_checked : box12112_16_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram714_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram715_run box12112_16_gram715_left_eq box12112_16_gram715_right_eq box12112_16_gram716_checked box12112_16_gram717_checked

private def box12112_16_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram714_right.bind (run row12112Orientation.signs 6 0x86528231213032b665838673))).map Grid.toRows)
private def box12112_16_gram720_run0 : Option (Grid 12) := box12112_16_gram720_run0Rows.map Grid.ofRows
private theorem box12112_16_gram720_run0_eq : (box12112_16_gram714_right.bind (run row12112Orientation.signs 6 0x86528231213032b665838673)) = box12112_16_gram720_run0 := by decide +kernel

private theorem box12112_16_gram720_run : box12112_16_gram714_right.bind (run row12112Orientation.signs 6 0x86528231213032b665838673) = box12112_16_gram720_run0 :=
  box12112_16_gram720_run0_eq

def box12112_16_gram720 : Tree 12 := .close 6 0x86528231213032b665838673
private theorem box12112_16_gram720_checked : box12112_16_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram714_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram720_run (by decide +kernel)

def box12112_16_gram714 : Tree 12 := .split 1 0xb362 3 6 (159178235740855) box12112_16_gram715 box12112_16_gram720
private theorem box12112_16_gram714_checked : box12112_16_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram713_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram714_run box12112_16_gram714_left_eq box12112_16_gram714_right_eq box12112_16_gram715_checked box12112_16_gram720_checked

private def box12112_16_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram713_right.bind (run row12112Orientation.signs 18 0x321082312130321072836582863281326032213061203210213032104253823172302130))).map Grid.toRows)
private def box12112_16_gram721_run0 : Option (Grid 12) := box12112_16_gram721_run0Rows.map Grid.ofRows
private theorem box12112_16_gram721_run0_eq : (box12112_16_gram713_right.bind (run row12112Orientation.signs 18 0x321082312130321072836582863281326032213061203210213032104253823172302130)) = box12112_16_gram721_run0 := by decide +kernel

private theorem box12112_16_gram721_run : box12112_16_gram713_right.bind (run row12112Orientation.signs 18 0x321082312130321072836582863281326032213061203210213032104253823172302130) = box12112_16_gram721_run0 :=
  box12112_16_gram721_run0_eq

private def box12112_16_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram721_run0 0 0 3 6 (159178235740855) false).map Grid.toRows)
private def box12112_16_gram721_left : Option (Grid 12) := box12112_16_gram721_leftRows.map Grid.ofRows
private theorem box12112_16_gram721_left_eq : splitChild? row12112Orientation.signs box12112_16_gram721_run0 0 0 3 6 (159178235740855) false = box12112_16_gram721_left := by decide +kernel

private def box12112_16_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram721_run0 0 0 3 6 (159178235740855) true).map Grid.toRows)
private def box12112_16_gram721_right : Option (Grid 12) := box12112_16_gram721_rightRows.map Grid.ofRows
private theorem box12112_16_gram721_right_eq : splitChild? row12112Orientation.signs box12112_16_gram721_run0 0 0 3 6 (159178235740855) true = box12112_16_gram721_right := by decide +kernel

private def box12112_16_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram721_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3629271b173b263))).map Grid.toRows)
private def box12112_16_gram722_run0 : Option (Grid 12) := box12112_16_gram722_run0Rows.map Grid.ofRows
private theorem box12112_16_gram722_run0_eq : (box12112_16_gram721_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3629271b173b263)) = box12112_16_gram722_run0 := by decide +kernel

private theorem box12112_16_gram722_run : box12112_16_gram721_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3629271b173b263) = box12112_16_gram722_run0 :=
  box12112_16_gram722_run0_eq

private def box12112_16_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram722_run0 0 0 3 6 (135303309437561) false).map Grid.toRows)
private def box12112_16_gram722_left : Option (Grid 12) := box12112_16_gram722_leftRows.map Grid.ofRows
private theorem box12112_16_gram722_left_eq : splitChild? row12112Orientation.signs box12112_16_gram722_run0 0 0 3 6 (135303309437561) false = box12112_16_gram722_left := by decide +kernel

private def box12112_16_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram722_run0 0 0 3 6 (135303309437561) true).map Grid.toRows)
private def box12112_16_gram722_right : Option (Grid 12) := box12112_16_gram722_rightRows.map Grid.ofRows
private theorem box12112_16_gram722_right_eq : splitChild? row12112Orientation.signs box12112_16_gram722_run0 0 0 3 6 (135303309437561) true = box12112_16_gram722_right := by decide +kernel

private def box12112_16_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram722_left.bind (run row12112Orientation.signs 13 0x4031439175217263936251325186768386739162516265326132))).map Grid.toRows)
private def box12112_16_gram723_run0 : Option (Grid 12) := box12112_16_gram723_run0Rows.map Grid.ofRows
private theorem box12112_16_gram723_run0_eq : (box12112_16_gram722_left.bind (run row12112Orientation.signs 13 0x4031439175217263936251325186768386739162516265326132)) = box12112_16_gram723_run0 := by decide +kernel

private theorem box12112_16_gram723_run : box12112_16_gram722_left.bind (run row12112Orientation.signs 13 0x4031439175217263936251325186768386739162516265326132) = box12112_16_gram723_run0 :=
  box12112_16_gram723_run0_eq

private def box12112_16_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram723_run0 0 0 2 8 (-133435227903209) false).map Grid.toRows)
private def box12112_16_gram723_left : Option (Grid 12) := box12112_16_gram723_leftRows.map Grid.ofRows
private theorem box12112_16_gram723_left_eq : splitChild? row12112Orientation.signs box12112_16_gram723_run0 0 0 2 8 (-133435227903209) false = box12112_16_gram723_left := by decide +kernel

private def box12112_16_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram723_run0 0 0 2 8 (-133435227903209) true).map Grid.toRows)
private def box12112_16_gram723_right : Option (Grid 12) := box12112_16_gram723_rightRows.map Grid.ofRows
private theorem box12112_16_gram723_right_eq : splitChild? row12112Orientation.signs box12112_16_gram723_run0 0 0 2 8 (-133435227903209) true = box12112_16_gram723_right := by decide +kernel

private def box12112_16_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram723_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram724_run0 : Option (Grid 12) := box12112_16_gram724_run0Rows.map Grid.ofRows
private theorem box12112_16_gram724_run0_eq : (box12112_16_gram723_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram724_run0 := by decide +kernel

private theorem box12112_16_gram724_run : box12112_16_gram723_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram724_run0 :=
  box12112_16_gram724_run0_eq

def box12112_16_gram724 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram724_checked : box12112_16_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram723_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram724_run (by decide +kernel)

private def box12112_16_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram723_right.bind (run row12112Orientation.signs 7 0xb263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_16_gram725_run0 : Option (Grid 12) := box12112_16_gram725_run0Rows.map Grid.ofRows
private theorem box12112_16_gram725_run0_eq : (box12112_16_gram723_right.bind (run row12112Orientation.signs 7 0xb263b372b362b263b3727285b263)) = box12112_16_gram725_run0 := by decide +kernel

private theorem box12112_16_gram725_run : box12112_16_gram723_right.bind (run row12112Orientation.signs 7 0xb263b372b362b263b3727285b263) = box12112_16_gram725_run0 :=
  box12112_16_gram725_run0_eq

private def box12112_16_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram725_run0 0 0 2 3 (90555026844442) false).map Grid.toRows)
private def box12112_16_gram725_left : Option (Grid 12) := box12112_16_gram725_leftRows.map Grid.ofRows
private theorem box12112_16_gram725_left_eq : splitChild? row12112Orientation.signs box12112_16_gram725_run0 0 0 2 3 (90555026844442) false = box12112_16_gram725_left := by decide +kernel

private def box12112_16_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram725_run0 0 0 2 3 (90555026844442) true).map Grid.toRows)
private def box12112_16_gram725_right : Option (Grid 12) := box12112_16_gram725_rightRows.map Grid.ofRows
private theorem box12112_16_gram725_right_eq : splitChild? row12112Orientation.signs box12112_16_gram725_run0 0 0 2 3 (90555026844442) true = box12112_16_gram725_right := by decide +kernel

private def box12112_16_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram725_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b4324321a2b8a8b572b3b873b563b263b372b362439165214210a19472b3b263b372b3629162613251322130))).map Grid.toRows)
private def box12112_16_gram726_run0 : Option (Grid 12) := box12112_16_gram726_run0Rows.map Grid.ofRows
private theorem box12112_16_gram726_run0_eq : (box12112_16_gram725_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b4324321a2b8a8b572b3b873b563b263b372b362439165214210a19472b3b263b372b3629162613251322130)) = box12112_16_gram726_run0 := by decide +kernel

private theorem box12112_16_gram726_run : box12112_16_gram725_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b4324321a2b8a8b572b3b873b563b263b372b362439165214210a19472b3b263b372b3629162613251322130) = box12112_16_gram726_run0 :=
  box12112_16_gram726_run0_eq

def box12112_16_gram726 : Tree 12 := .close 25 0xb1a4b172a152b4324321a2b8a8b572b3b873b563b263b372b362439165214210a19472b3b263b372b3629162613251322130
private theorem box12112_16_gram726_checked : box12112_16_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram725_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram726_run (by decide +kernel)

private def box12112_16_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram725_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram727_run0 : Option (Grid 12) := box12112_16_gram727_run0Rows.map Grid.ofRows
private theorem box12112_16_gram727_run0_eq : (box12112_16_gram725_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram727_run0 := by decide +kernel

private theorem box12112_16_gram727_run : box12112_16_gram725_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram727_run0 :=
  box12112_16_gram727_run0_eq

def box12112_16_gram727 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram727_checked : box12112_16_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram725_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram727_run (by decide +kernel)

def box12112_16_gram725 : Tree 12 := .split 7 0xb263b372b362b263b3727285b263 2 3 (90555026844442) box12112_16_gram726 box12112_16_gram727
private theorem box12112_16_gram725_checked : box12112_16_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram723_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram725_run box12112_16_gram725_left_eq box12112_16_gram725_right_eq box12112_16_gram726_checked box12112_16_gram727_checked

def box12112_16_gram723 : Tree 12 := .split 13 0x4031439175217263936251325186768386739162516265326132 2 8 (-133435227903209) box12112_16_gram724 box12112_16_gram725
private theorem box12112_16_gram723_checked : box12112_16_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram722_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram723_run box12112_16_gram723_left_eq box12112_16_gram723_right_eq box12112_16_gram724_checked box12112_16_gram725_checked

private def box12112_16_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram722_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6b5865386b286a8b5728572b35493b5839583b87386734253b36282314031762165212130b38793b632b6b986b5865386b286b8738673b362439176216521b980b38793b6b2867285b87386737563b3625132726182317621b38751867285759376839583b8738673b2638163b063b362936291625162b0629062653261326032))).map Grid.toRows)
private def box12112_16_gram728_run0 : Option (Grid 12) := box12112_16_gram728_run0Rows.map Grid.ofRows
private theorem box12112_16_gram728_run0_eq : (box12112_16_gram722_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6b5865386b286a8b5728572b35493b5839583b87386734253b36282314031762165212130b38793b632b6b986b5865386b286b8738673b362439176216521b980b38793b6b2867285b87386737563b3625132726182317621b38751867285759376839583b8738673b2638163b063b362936291625162b0629062653261326032)) = box12112_16_gram728_run0 := by decide +kernel

private def box12112_16_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram728_run0.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6b5865386b286a8b5728572b35493b5839583b87386734253b36282314031762165212130b38793b632b6b986b5865386b286b8738673b362439176216521b980))).map Grid.toRows)
private def box12112_16_gram728_run32 : Option (Grid 12) := box12112_16_gram728_run32Rows.map Grid.ofRows
private theorem box12112_16_gram728_run32_eq : (box12112_16_gram728_run0.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6b5865386b286a8b5728572b35493b5839583b87386734253b36282314031762165212130b38793b632b6b986b5865386b286b8738673b362439176216521b980)) = box12112_16_gram728_run32 := by decide +kernel

private def box12112_16_gram728_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram728_run32.bind (run row12112Orientation.signs 19 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6))).map Grid.toRows)
private def box12112_16_gram728_run64 : Option (Grid 12) := box12112_16_gram728_run64Rows.map Grid.ofRows
private theorem box12112_16_gram728_run64_eq : (box12112_16_gram728_run32.bind (run row12112Orientation.signs 19 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6)) = box12112_16_gram728_run64 := by decide +kernel

private theorem box12112_16_gram728_run : box12112_16_gram722_right.bind (run row12112Orientation.signs 83 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6b5865386b286a8b5728572b35493b5839583b87386734253b36282314031762165212130b38793b632b6b986b5865386b286b8738673b362439176216521b980b38793b6b2867285b87386737563b3625132726182317621b38751867285759376839583b8738673b2638163b063b362936291625162b0629062653261326032) = box12112_16_gram728_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6b5865386b286a8b5728572b35493b5839583b87386734253b36282314031762165212130b38793b632b6b986b5865386b286b8738673b362439176216521b980b38793b6b2867285b87386737563b3625132726182317621b38751867285759376839583b8738673b2638163b063b362936291625162b0629062653261326032 box12112_16_gram728_run0_eq (run_from_eq row12112Orientation.signs 32 19 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6b5865386b286a8b5728572b35493b5839583b87386734253b36282314031762165212130b38793b632b6b986b5865386b286b8738673b362439176216521b980 box12112_16_gram728_run32_eq (box12112_16_gram728_run64_eq))

def box12112_16_gram728 : Tree 12 := .close 83 0xb1a4a194a953b453b172b3629162a152b132613251324321213042103210a3b8a2b8b38732b6b5865386b286a8b5728572b35493b5839583b87386734253b36282314031762165212130b38793b632b6b986b5865386b286b8738673b362439176216521b980b38793b6b2867285b87386737563b3625132726182317621b38751867285759376839583b8738673b2638163b063b362936291625162b0629062653261326032
private theorem box12112_16_gram728_checked : box12112_16_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram722_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram728_run (by decide +kernel)

def box12112_16_gram722 : Tree 12 := .split 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3629271b173b263 3 6 (135303309437561) box12112_16_gram723 box12112_16_gram728
private theorem box12112_16_gram722_checked : box12112_16_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram721_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram722_run box12112_16_gram722_left_eq box12112_16_gram722_right_eq box12112_16_gram723_checked box12112_16_gram728_checked

private def box12112_16_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram721_right.bind (run row12112Orientation.signs 7 0x8265658386736582863276216130))).map Grid.toRows)
private def box12112_16_gram729_run0 : Option (Grid 12) := box12112_16_gram729_run0Rows.map Grid.ofRows
private theorem box12112_16_gram729_run0_eq : (box12112_16_gram721_right.bind (run row12112Orientation.signs 7 0x8265658386736582863276216130)) = box12112_16_gram729_run0 := by decide +kernel

private theorem box12112_16_gram729_run : box12112_16_gram721_right.bind (run row12112Orientation.signs 7 0x8265658386736582863276216130) = box12112_16_gram729_run0 :=
  box12112_16_gram729_run0_eq

def box12112_16_gram729 : Tree 12 := .close 7 0x8265658386736582863276216130
private theorem box12112_16_gram729_checked : box12112_16_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram721_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram729_run (by decide +kernel)

def box12112_16_gram721 : Tree 12 := .split 18 0x321082312130321072836582863281326032213061203210213032104253823172302130 3 6 (159178235740855) box12112_16_gram722 box12112_16_gram729
private theorem box12112_16_gram721_checked : box12112_16_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram713_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram721_run box12112_16_gram721_left_eq box12112_16_gram721_right_eq box12112_16_gram722_checked box12112_16_gram729_checked

def box12112_16_gram713 : Tree 12 := .split 0 0x0 2 3 (77743248606387) box12112_16_gram714 box12112_16_gram721
private theorem box12112_16_gram713_checked : box12112_16_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram712_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram713_run box12112_16_gram713_left_eq box12112_16_gram713_right_eq box12112_16_gram714_checked box12112_16_gram721_checked

private theorem box12112_16_gram730_run : box12112_16_gram712_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram712_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram712_right

private def box12112_16_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram712_right 0 0 2 3 (87278404321261) false).map Grid.toRows)
private def box12112_16_gram730_left : Option (Grid 12) := box12112_16_gram730_leftRows.map Grid.ofRows
private theorem box12112_16_gram730_left_eq : splitChild? row12112Orientation.signs box12112_16_gram712_right 0 0 2 3 (87278404321261) false = box12112_16_gram730_left := by decide +kernel

private def box12112_16_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram712_right 0 0 2 3 (87278404321261) true).map Grid.toRows)
private def box12112_16_gram730_right : Option (Grid 12) := box12112_16_gram730_rightRows.map Grid.ofRows
private theorem box12112_16_gram730_right_eq : splitChild? row12112Orientation.signs box12112_16_gram712_right 0 0 2 3 (87278404321261) true = box12112_16_gram730_right := by decide +kernel

private def box12112_16_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram730_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_16_gram731_run0 : Option (Grid 12) := box12112_16_gram731_run0Rows.map Grid.ofRows
private theorem box12112_16_gram731_run0_eq : (box12112_16_gram730_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_16_gram731_run0 := by decide +kernel

private theorem box12112_16_gram731_run : box12112_16_gram730_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_16_gram731_run0 :=
  box12112_16_gram731_run0_eq

private def box12112_16_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram731_run0 0 0 3 6 (159178235740855) false).map Grid.toRows)
private def box12112_16_gram731_left : Option (Grid 12) := box12112_16_gram731_leftRows.map Grid.ofRows
private theorem box12112_16_gram731_left_eq : splitChild? row12112Orientation.signs box12112_16_gram731_run0 0 0 3 6 (159178235740855) false = box12112_16_gram731_left := by decide +kernel

private def box12112_16_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram731_run0 0 0 3 6 (159178235740855) true).map Grid.toRows)
private def box12112_16_gram731_right : Option (Grid 12) := box12112_16_gram731_rightRows.map Grid.ofRows
private theorem box12112_16_gram731_right_eq : splitChild? row12112Orientation.signs box12112_16_gram731_run0 0 0 3 6 (159178235740855) true = box12112_16_gram731_right := by decide +kernel

private def box12112_16_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram731_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130))).map Grid.toRows)
private def box12112_16_gram732_run0 : Option (Grid 12) := box12112_16_gram732_run0Rows.map Grid.ofRows
private theorem box12112_16_gram732_run0_eq : (box12112_16_gram731_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130)) = box12112_16_gram732_run0 := by decide +kernel

private theorem box12112_16_gram732_run : box12112_16_gram731_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130) = box12112_16_gram732_run0 :=
  box12112_16_gram732_run0_eq

private def box12112_16_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram732_run0 0 0 2 8 (-68405297885430) false).map Grid.toRows)
private def box12112_16_gram732_left : Option (Grid 12) := box12112_16_gram732_leftRows.map Grid.ofRows
private theorem box12112_16_gram732_left_eq : splitChild? row12112Orientation.signs box12112_16_gram732_run0 0 0 2 8 (-68405297885430) false = box12112_16_gram732_left := by decide +kernel

private def box12112_16_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram732_run0 0 0 2 8 (-68405297885430) true).map Grid.toRows)
private def box12112_16_gram732_right : Option (Grid 12) := box12112_16_gram732_rightRows.map Grid.ofRows
private theorem box12112_16_gram732_right_eq : splitChild? row12112Orientation.signs box12112_16_gram732_run0 0 0 2 8 (-68405297885430) true = box12112_16_gram732_right := by decide +kernel

private def box12112_16_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram732_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_16_gram733_run0 : Option (Grid 12) := box12112_16_gram733_run0Rows.map Grid.ofRows
private theorem box12112_16_gram733_run0_eq : (box12112_16_gram732_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_16_gram733_run0 := by decide +kernel

private theorem box12112_16_gram733_run : box12112_16_gram732_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_16_gram733_run0 :=
  box12112_16_gram733_run0_eq

private def box12112_16_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram733_run0 0 0 2 3 (54754719359676) false).map Grid.toRows)
private def box12112_16_gram733_left : Option (Grid 12) := box12112_16_gram733_leftRows.map Grid.ofRows
private theorem box12112_16_gram733_left_eq : splitChild? row12112Orientation.signs box12112_16_gram733_run0 0 0 2 3 (54754719359676) false = box12112_16_gram733_left := by decide +kernel

private def box12112_16_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram733_run0 0 0 2 3 (54754719359676) true).map Grid.toRows)
private def box12112_16_gram733_right : Option (Grid 12) := box12112_16_gram733_rightRows.map Grid.ofRows
private theorem box12112_16_gram733_right_eq : splitChild? row12112Orientation.signs box12112_16_gram733_run0 0 0 2 3 (54754719359676) true = box12112_16_gram733_right := by decide +kernel

private def box12112_16_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram733_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362))).map Grid.toRows)
private def box12112_16_gram734_run0 : Option (Grid 12) := box12112_16_gram734_run0Rows.map Grid.ofRows
private theorem box12112_16_gram734_run0_eq : (box12112_16_gram733_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362)) = box12112_16_gram734_run0 := by decide +kernel

private theorem box12112_16_gram734_run : box12112_16_gram733_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362) = box12112_16_gram734_run0 :=
  box12112_16_gram734_run0_eq

def box12112_16_gram734 : Tree 12 := .close 4 0x32b6b283b873b362
private theorem box12112_16_gram734_checked : box12112_16_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram733_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram734_run (by decide +kernel)

private def box12112_16_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram733_right.bind (run row12112Orientation.signs 16 0xb387b263b873b3628130b387b873b173b263b362b26381628062613260322130))).map Grid.toRows)
private def box12112_16_gram735_run0 : Option (Grid 12) := box12112_16_gram735_run0Rows.map Grid.ofRows
private theorem box12112_16_gram735_run0_eq : (box12112_16_gram733_right.bind (run row12112Orientation.signs 16 0xb387b263b873b3628130b387b873b173b263b362b26381628062613260322130)) = box12112_16_gram735_run0 := by decide +kernel

private theorem box12112_16_gram735_run : box12112_16_gram733_right.bind (run row12112Orientation.signs 16 0xb387b263b873b3628130b387b873b173b263b362b26381628062613260322130) = box12112_16_gram735_run0 :=
  box12112_16_gram735_run0_eq

private def box12112_16_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram735_run0 0 0 3 6 (135303309437561) false).map Grid.toRows)
private def box12112_16_gram735_left : Option (Grid 12) := box12112_16_gram735_leftRows.map Grid.ofRows
private theorem box12112_16_gram735_left_eq : splitChild? row12112Orientation.signs box12112_16_gram735_run0 0 0 3 6 (135303309437561) false = box12112_16_gram735_left := by decide +kernel

private def box12112_16_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram735_run0 0 0 3 6 (135303309437561) true).map Grid.toRows)
private def box12112_16_gram735_right : Option (Grid 12) := box12112_16_gram735_rightRows.map Grid.ofRows
private theorem box12112_16_gram735_right_eq : splitChild? row12112Orientation.signs box12112_16_gram735_run0 0 0 3 6 (135303309437561) true = box12112_16_gram735_right := by decide +kernel

private def box12112_16_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram735_left.bind (run row12112Orientation.signs 31 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b87375637263b3625132518676837083b263706386535162653261326032))).map Grid.toRows)
private def box12112_16_gram736_run0 : Option (Grid 12) := box12112_16_gram736_run0Rows.map Grid.ofRows
private theorem box12112_16_gram736_run0_eq : (box12112_16_gram735_left.bind (run row12112Orientation.signs 31 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b87375637263b3625132518676837083b263706386535162653261326032)) = box12112_16_gram736_run0 := by decide +kernel

private theorem box12112_16_gram736_run : box12112_16_gram735_left.bind (run row12112Orientation.signs 31 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b87375637263b3625132518676837083b263706386535162653261326032) = box12112_16_gram736_run0 :=
  box12112_16_gram736_run0_eq

private def box12112_16_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram736_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram736_left : Option (Grid 12) := box12112_16_gram736_leftRows.map Grid.ofRows
private theorem box12112_16_gram736_left_eq : splitChild? row12112Orientation.signs box12112_16_gram736_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram736_left := by decide +kernel

private def box12112_16_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram736_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram736_right : Option (Grid 12) := box12112_16_gram736_rightRows.map Grid.ofRows
private theorem box12112_16_gram736_right_eq : splitChild? row12112Orientation.signs box12112_16_gram736_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram736_right := by decide +kernel

private def box12112_16_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram736_left.bind (run row12112Orientation.signs 32 0xb1a4a194a982b1729172a152b43271329271a251432121304210a2b832b6a8b542a57285a19482b372b3b873b2635182b3729172b36243914031917081302130a2b893b632b6a8b572b3b5837083b873b563b263b372b36280626532603243919071b980917093b632b6728572b3b263b063b372b362906292717521728572b3b26351826082b362))).map Grid.toRows)
private def box12112_16_gram737_run0 : Option (Grid 12) := box12112_16_gram737_run0Rows.map Grid.ofRows
private theorem box12112_16_gram737_run0_eq : (box12112_16_gram736_left.bind (run row12112Orientation.signs 32 0xb1a4a194a982b1729172a152b43271329271a251432121304210a2b832b6a8b542a57285a19482b372b3b873b2635182b3729172b36243914031917081302130a2b893b632b6a8b572b3b5837083b873b563b263b372b36280626532603243919071b980917093b632b6728572b3b263b063b372b362906292717521728572b3b26351826082b362)) = box12112_16_gram737_run0 := by decide +kernel

private def box12112_16_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram737_run0.bind (run row12112Orientation.signs 32 0xb1a4a194a982b1729172a152b43271329271a251432121304210a2b832b6a8b542a57285a19482b372b3b873b2635182b3729172b36243914031917081302130a2b893b632b6a8b5))).map Grid.toRows)
private def box12112_16_gram737_run32 : Option (Grid 12) := box12112_16_gram737_run32Rows.map Grid.ofRows
private theorem box12112_16_gram737_run32_eq : (box12112_16_gram737_run0.bind (run row12112Orientation.signs 32 0xb1a4a194a982b1729172a152b43271329271a251432121304210a2b832b6a8b542a57285a19482b372b3b873b2635182b3729172b36243914031917081302130a2b893b632b6a8b5)) = box12112_16_gram737_run32 := by decide +kernel

private def box12112_16_gram737_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram737_run32.bind (run row12112Orientation.signs 4 0xb1a4a194a982b172))).map Grid.toRows)
private def box12112_16_gram737_run64 : Option (Grid 12) := box12112_16_gram737_run64Rows.map Grid.ofRows
private theorem box12112_16_gram737_run64_eq : (box12112_16_gram737_run32.bind (run row12112Orientation.signs 4 0xb1a4a194a982b172)) = box12112_16_gram737_run64 := by decide +kernel

private theorem box12112_16_gram737_run : box12112_16_gram736_left.bind (run row12112Orientation.signs 68 0xb1a4a194a982b1729172a152b43271329271a251432121304210a2b832b6a8b542a57285a19482b372b3b873b2635182b3729172b36243914031917081302130a2b893b632b6a8b572b3b5837083b873b563b263b372b36280626532603243919071b980917093b632b6728572b3b263b063b372b362906292717521728572b3b26351826082b362) = box12112_16_gram737_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0xb1a4a194a982b1729172a152b43271329271a251432121304210a2b832b6a8b542a57285a19482b372b3b873b2635182b3729172b36243914031917081302130a2b893b632b6a8b572b3b5837083b873b563b263b372b36280626532603243919071b980917093b632b6728572b3b263b063b372b362906292717521728572b3b26351826082b362 box12112_16_gram737_run0_eq (run_from_eq row12112Orientation.signs 32 4 0xb1a4a194a982b1729172a152b43271329271a251432121304210a2b832b6a8b542a57285a19482b372b3b873b2635182b3729172b36243914031917081302130a2b893b632b6a8b5 box12112_16_gram737_run32_eq (box12112_16_gram737_run64_eq))

def box12112_16_gram737 : Tree 12 := .close 68 0xb1a4a194a982b1729172a152b43271329271a251432121304210a2b832b6a8b542a57285a19482b372b3b873b2635182b3729172b36243914031917081302130a2b893b632b6a8b572b3b5837083b873b563b263b372b36280626532603243919071b980917093b632b6728572b3b263b063b372b362906292717521728572b3b26351826082b362
private theorem box12112_16_gram737_checked : box12112_16_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram736_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram737_run (by decide +kernel)

private def box12112_16_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram736_right.bind (run row12112Orientation.signs 1 0xb832))).map Grid.toRows)
private def box12112_16_gram738_run0 : Option (Grid 12) := box12112_16_gram738_run0Rows.map Grid.ofRows
private theorem box12112_16_gram738_run0_eq : (box12112_16_gram736_right.bind (run row12112Orientation.signs 1 0xb832)) = box12112_16_gram738_run0 := by decide +kernel

private theorem box12112_16_gram738_run : box12112_16_gram736_right.bind (run row12112Orientation.signs 1 0xb832) = box12112_16_gram738_run0 :=
  box12112_16_gram738_run0_eq

def box12112_16_gram738 : Tree 12 := .close 1 0xb832
private theorem box12112_16_gram738_checked : box12112_16_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram736_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram738_run (by decide +kernel)

def box12112_16_gram736 : Tree 12 := .split 31 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b87375637263b3625132518676837083b263706386535162653261326032 2 8 (-91492429629099) box12112_16_gram737 box12112_16_gram738
private theorem box12112_16_gram736_checked : box12112_16_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram735_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram736_run box12112_16_gram736_left_eq box12112_16_gram736_right_eq box12112_16_gram737_checked box12112_16_gram738_checked

private def box12112_16_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram735_right.bind (run row12112Orientation.signs 32 0x87327261823176b08130213032b6728570836082b072b062806261326032823175217280723081302130b38732b6b28651867083b87370638653b36251628062653261326032))).map Grid.toRows)
private def box12112_16_gram739_run0 : Option (Grid 12) := box12112_16_gram739_run0Rows.map Grid.ofRows
private theorem box12112_16_gram739_run0_eq : (box12112_16_gram735_right.bind (run row12112Orientation.signs 32 0x87327261823176b08130213032b6728570836082b072b062806261326032823175217280723081302130b38732b6b28651867083b87370638653b36251628062653261326032)) = box12112_16_gram739_run0 := by decide +kernel

private def box12112_16_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram739_run0.bind (run row12112Orientation.signs 3 0x873272618231))).map Grid.toRows)
private def box12112_16_gram739_run32 : Option (Grid 12) := box12112_16_gram739_run32Rows.map Grid.ofRows
private theorem box12112_16_gram739_run32_eq : (box12112_16_gram739_run0.bind (run row12112Orientation.signs 3 0x873272618231)) = box12112_16_gram739_run32 := by decide +kernel

private theorem box12112_16_gram739_run : box12112_16_gram735_right.bind (run row12112Orientation.signs 35 0x87327261823176b08130213032b6728570836082b072b062806261326032823175217280723081302130b38732b6b28651867083b87370638653b36251628062653261326032) = box12112_16_gram739_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x87327261823176b08130213032b6728570836082b072b062806261326032823175217280723081302130b38732b6b28651867083b87370638653b36251628062653261326032 box12112_16_gram739_run0_eq (box12112_16_gram739_run32_eq)

def box12112_16_gram739 : Tree 12 := .close 35 0x87327261823176b08130213032b6728570836082b072b062806261326032823175217280723081302130b38732b6b28651867083b87370638653b36251628062653261326032
private theorem box12112_16_gram739_checked : box12112_16_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram735_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram739_run (by decide +kernel)

def box12112_16_gram735 : Tree 12 := .split 16 0xb387b263b873b3628130b387b873b173b263b362b26381628062613260322130 3 6 (135303309437561) box12112_16_gram736 box12112_16_gram739
private theorem box12112_16_gram735_checked : box12112_16_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram733_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram735_run box12112_16_gram735_left_eq box12112_16_gram735_right_eq box12112_16_gram736_checked box12112_16_gram739_checked

def box12112_16_gram733 : Tree 12 := .split 1 0x6582 2 3 (54754719359676) box12112_16_gram734 box12112_16_gram735
private theorem box12112_16_gram733_checked : box12112_16_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram732_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram733_run box12112_16_gram733_left_eq box12112_16_gram733_right_eq box12112_16_gram734_checked box12112_16_gram735_checked

private def box12112_16_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram732_right.bind (run row12112Orientation.signs 9 0x20b6b086b283b863b0636082b36280628620))).map Grid.toRows)
private def box12112_16_gram740_run0 : Option (Grid 12) := box12112_16_gram740_run0Rows.map Grid.ofRows
private theorem box12112_16_gram740_run0_eq : (box12112_16_gram732_right.bind (run row12112Orientation.signs 9 0x20b6b086b283b863b0636082b36280628620)) = box12112_16_gram740_run0 := by decide +kernel

private theorem box12112_16_gram740_run : box12112_16_gram732_right.bind (run row12112Orientation.signs 9 0x20b6b086b283b863b0636082b36280628620) = box12112_16_gram740_run0 :=
  box12112_16_gram740_run0_eq

def box12112_16_gram740 : Tree 12 := .close 9 0x20b6b086b283b863b0636082b36280628620
private theorem box12112_16_gram740_checked : box12112_16_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram732_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram740_run (by decide +kernel)

def box12112_16_gram732 : Tree 12 := .split 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130 2 8 (-68405297885430) box12112_16_gram733 box12112_16_gram740
private theorem box12112_16_gram732_checked : box12112_16_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram731_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram732_run box12112_16_gram732_left_eq box12112_16_gram732_right_eq box12112_16_gram733_checked box12112_16_gram740_checked

private def box12112_16_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram731_right.bind (run row12112Orientation.signs 5 0x32b6b387b3868673b863))).map Grid.toRows)
private def box12112_16_gram741_run0 : Option (Grid 12) := box12112_16_gram741_run0Rows.map Grid.ofRows
private theorem box12112_16_gram741_run0_eq : (box12112_16_gram731_right.bind (run row12112Orientation.signs 5 0x32b6b387b3868673b863)) = box12112_16_gram741_run0 := by decide +kernel

private theorem box12112_16_gram741_run : box12112_16_gram731_right.bind (run row12112Orientation.signs 5 0x32b6b387b3868673b863) = box12112_16_gram741_run0 :=
  box12112_16_gram741_run0_eq

def box12112_16_gram741 : Tree 12 := .close 5 0x32b6b387b3868673b863
private theorem box12112_16_gram741_checked : box12112_16_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram731_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram741_run (by decide +kernel)

def box12112_16_gram731 : Tree 12 := .split 1 0x6032 3 6 (159178235740855) box12112_16_gram732 box12112_16_gram741
private theorem box12112_16_gram731_checked : box12112_16_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram730_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram731_run box12112_16_gram731_left_eq box12112_16_gram731_right_eq box12112_16_gram732_checked box12112_16_gram741_checked

private def box12112_16_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram730_right.bind (run row12112Orientation.signs 28 0x8673916281629271762121303210728386738231213032108162763261322130321072838673763221306120321021303210425372302130))).map Grid.toRows)
private def box12112_16_gram742_run0 : Option (Grid 12) := box12112_16_gram742_run0Rows.map Grid.ofRows
private theorem box12112_16_gram742_run0_eq : (box12112_16_gram730_right.bind (run row12112Orientation.signs 28 0x8673916281629271762121303210728386738231213032108162763261322130321072838673763221306120321021303210425372302130)) = box12112_16_gram742_run0 := by decide +kernel

private theorem box12112_16_gram742_run : box12112_16_gram730_right.bind (run row12112Orientation.signs 28 0x8673916281629271762121303210728386738231213032108162763261322130321072838673763221306120321021303210425372302130) = box12112_16_gram742_run0 :=
  box12112_16_gram742_run0_eq

private def box12112_16_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram742_run0 0 0 3 6 (159178235740855) false).map Grid.toRows)
private def box12112_16_gram742_left : Option (Grid 12) := box12112_16_gram742_leftRows.map Grid.ofRows
private theorem box12112_16_gram742_left_eq : splitChild? row12112Orientation.signs box12112_16_gram742_run0 0 0 3 6 (159178235740855) false = box12112_16_gram742_left := by decide +kernel

private def box12112_16_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram742_run0 0 0 3 6 (159178235740855) true).map Grid.toRows)
private def box12112_16_gram742_right : Option (Grid 12) := box12112_16_gram742_rightRows.map Grid.ofRows
private theorem box12112_16_gram742_right_eq : splitChild? row12112Orientation.signs box12112_16_gram742_run0 0 0 3 6 (159178235740855) true = box12112_16_gram742_right := by decide +kernel

private def box12112_16_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram742_left.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b38791629062b1324031762143214210b873b26361826082b36243918231723170314031b120b387a1947183b873b263b06370636082b362936291628162439192717231862176837183b26372639362916281626132603292718231))).map Grid.toRows)
private def box12112_16_gram743_run0 : Option (Grid 12) := box12112_16_gram743_run0Rows.map Grid.ofRows
private theorem box12112_16_gram743_run0_eq : (box12112_16_gram742_left.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b38791629062b1324031762143214210b873b26361826082b36243918231723170314031b120b387a1947183b873b263b06370636082b362936291628162439192717231862176837183b26372639362916281626132603292718231)) = box12112_16_gram743_run0 := by decide +kernel

private def box12112_16_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram743_run0.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b38791629062b1324031762143214210b873b26361826082b3624391))).map Grid.toRows)
private def box12112_16_gram743_run32 : Option (Grid 12) := box12112_16_gram743_run32Rows.map Grid.ofRows
private theorem box12112_16_gram743_run32_eq : (box12112_16_gram743_run0.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b38791629062b1324031762143214210b873b26361826082b3624391)) = box12112_16_gram743_run32 := by decide +kernel

private def box12112_16_gram743_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram743_run32.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296))).map Grid.toRows)
private def box12112_16_gram743_run64 : Option (Grid 12) := box12112_16_gram743_run64Rows.map Grid.ofRows
private theorem box12112_16_gram743_run64_eq : (box12112_16_gram743_run32.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296)) = box12112_16_gram743_run64 := by decide +kernel

private def box12112_16_gram743_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram743_run64.bind (run row12112Orientation.signs 11 0xb271b261723161b771b2b172b142b261b42142304296))).map Grid.toRows)
private def box12112_16_gram743_run96 : Option (Grid 12) := box12112_16_gram743_run96Rows.map Grid.ofRows
private theorem box12112_16_gram743_run96_eq : (box12112_16_gram743_run64.bind (run row12112Orientation.signs 11 0xb271b261723161b771b2b172b142b261b42142304296)) = box12112_16_gram743_run96 := by decide +kernel

private theorem box12112_16_gram743_run : box12112_16_gram742_left.bind (run row12112Orientation.signs 107 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b38791629062b1324031762143214210b873b26361826082b36243918231723170314031b120b387a1947183b873b263b06370636082b362936291628162439192717231862176837183b26372639362916281626132603292718231) = box12112_16_gram743_run96 :=
  run_from_eq row12112Orientation.signs 32 75 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b38791629062b1324031762143214210b873b26361826082b36243918231723170314031b120b387a1947183b873b263b06370636082b362936291628162439192717231862176837183b26372639362916281626132603292718231 box12112_16_gram743_run0_eq (run_from_eq row12112Orientation.signs 32 43 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b38791629062b1324031762143214210b873b26361826082b3624391 box12112_16_gram743_run32_eq (run_from_eq row12112Orientation.signs 32 11 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296 box12112_16_gram743_run64_eq (box12112_16_gram743_run96_eq)))

def box12112_16_gram743 : Tree 12 := .close 107 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b873b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b36290714031432142304210b38791629062b1324031762143214210b873b26361826082b36243918231723170314031b120b387a1947183b873b263b06370636082b362936291628162439192717231862176837183b26372639362916281626132603292718231
private theorem box12112_16_gram743_checked : box12112_16_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram742_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram743_run (by decide +kernel)

private def box12112_16_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram742_right.bind (run row12112Orientation.signs 6 0x862060838673806260328231))).map Grid.toRows)
private def box12112_16_gram744_run0 : Option (Grid 12) := box12112_16_gram744_run0Rows.map Grid.ofRows
private theorem box12112_16_gram744_run0_eq : (box12112_16_gram742_right.bind (run row12112Orientation.signs 6 0x862060838673806260328231)) = box12112_16_gram744_run0 := by decide +kernel

private theorem box12112_16_gram744_run : box12112_16_gram742_right.bind (run row12112Orientation.signs 6 0x862060838673806260328231) = box12112_16_gram744_run0 :=
  box12112_16_gram744_run0_eq

def box12112_16_gram744 : Tree 12 := .close 6 0x862060838673806260328231
private theorem box12112_16_gram744_checked : box12112_16_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram742_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram744_run (by decide +kernel)

def box12112_16_gram742 : Tree 12 := .split 28 0x8673916281629271762121303210728386738231213032108162763261322130321072838673763221306120321021303210425372302130 3 6 (159178235740855) box12112_16_gram743 box12112_16_gram744
private theorem box12112_16_gram742_checked : box12112_16_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram730_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram742_run box12112_16_gram742_left_eq box12112_16_gram742_right_eq box12112_16_gram743_checked box12112_16_gram744_checked

def box12112_16_gram730 : Tree 12 := .split 0 0x0 2 3 (87278404321261) box12112_16_gram731 box12112_16_gram742
private theorem box12112_16_gram730_checked : box12112_16_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram712_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram730_run box12112_16_gram730_left_eq box12112_16_gram730_right_eq box12112_16_gram731_checked box12112_16_gram742_checked

def box12112_16_gram712 : Tree 12 := .split 0 0x0 2 8 (-114579561372767) box12112_16_gram713 box12112_16_gram730
theorem box12112_16_gram712_checked : box12112_16_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram430_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram712_run box12112_16_gram712_left_eq box12112_16_gram712_right_eq box12112_16_gram713_checked box12112_16_gram730_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
