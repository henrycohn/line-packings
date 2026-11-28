module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_12_gram592_run : box12112_12_gram364_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram364_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram364_right

private def box12112_12_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram364_right 0 0 2 8 (-113126662309777) false).map Grid.toRows)
private def box12112_12_gram592_left : Option (Grid 12) := box12112_12_gram592_leftRows.map Grid.ofRows
private theorem box12112_12_gram592_left_eq : splitChild? row12112Orientation.signs box12112_12_gram364_right 0 0 2 8 (-113126662309777) false = box12112_12_gram592_left := by decide +kernel

private def box12112_12_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram364_right 0 0 2 8 (-113126662309777) true).map Grid.toRows)
private def box12112_12_gram592_right : Option (Grid 12) := box12112_12_gram592_rightRows.map Grid.ofRows
private theorem box12112_12_gram592_right_eq : splitChild? row12112Orientation.signs box12112_12_gram364_right 0 0 2 8 (-113126662309777) true = box12112_12_gram592_right := by decide +kernel

private theorem box12112_12_gram593_run : box12112_12_gram592_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram592_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram592_left

private def box12112_12_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram592_left 0 0 2 3 (77665065898573) false).map Grid.toRows)
private def box12112_12_gram593_left : Option (Grid 12) := box12112_12_gram593_leftRows.map Grid.ofRows
private theorem box12112_12_gram593_left_eq : splitChild? row12112Orientation.signs box12112_12_gram592_left 0 0 2 3 (77665065898573) false = box12112_12_gram593_left := by decide +kernel

private def box12112_12_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram592_left 0 0 2 3 (77665065898573) true).map Grid.toRows)
private def box12112_12_gram593_right : Option (Grid 12) := box12112_12_gram593_rightRows.map Grid.ofRows
private theorem box12112_12_gram593_right_eq : splitChild? row12112Orientation.signs box12112_12_gram592_left 0 0 2 3 (77665065898573) true = box12112_12_gram593_right := by decide +kernel

private def box12112_12_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram593_left.bind (run row12112Orientation.signs 1 0xb362))).map Grid.toRows)
private def box12112_12_gram594_run0 : Option (Grid 12) := box12112_12_gram594_run0Rows.map Grid.ofRows
private theorem box12112_12_gram594_run0_eq : (box12112_12_gram593_left.bind (run row12112Orientation.signs 1 0xb362)) = box12112_12_gram594_run0 := by decide +kernel

private theorem box12112_12_gram594_run : box12112_12_gram593_left.bind (run row12112Orientation.signs 1 0xb362) = box12112_12_gram594_run0 :=
  box12112_12_gram594_run0_eq

private def box12112_12_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram594_run0 0 0 3 6 (158213729252115) false).map Grid.toRows)
private def box12112_12_gram594_left : Option (Grid 12) := box12112_12_gram594_leftRows.map Grid.ofRows
private theorem box12112_12_gram594_left_eq : splitChild? row12112Orientation.signs box12112_12_gram594_run0 0 0 3 6 (158213729252115) false = box12112_12_gram594_left := by decide +kernel

private def box12112_12_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram594_run0 0 0 3 6 (158213729252115) true).map Grid.toRows)
private def box12112_12_gram594_right : Option (Grid 12) := box12112_12_gram594_rightRows.map Grid.ofRows
private theorem box12112_12_gram594_right_eq : splitChild? row12112Orientation.signs box12112_12_gram594_run0 0 0 3 6 (158213729252115) true = box12112_12_gram594_right := by decide +kernel

private def box12112_12_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram594_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263))).map Grid.toRows)
private def box12112_12_gram595_run0 : Option (Grid 12) := box12112_12_gram595_run0Rows.map Grid.ofRows
private theorem box12112_12_gram595_run0_eq : (box12112_12_gram594_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263)) = box12112_12_gram595_run0 := by decide +kernel

private def box12112_12_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram595_run0.bind (run row12112Orientation.signs 26 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_12_gram595_run32 : Option (Grid 12) := box12112_12_gram595_run32Rows.map Grid.ofRows
private theorem box12112_12_gram595_run32_eq : (box12112_12_gram595_run0.bind (run row12112Orientation.signs 26 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_12_gram595_run32 := by decide +kernel

private theorem box12112_12_gram595_run : box12112_12_gram594_left.bind (run row12112Orientation.signs 58 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263) = box12112_12_gram595_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263 box12112_12_gram595_run0_eq (box12112_12_gram595_run32_eq)

private def box12112_12_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram595_run32 0 0 2 8 (-159551005110415) false).map Grid.toRows)
private def box12112_12_gram595_left : Option (Grid 12) := box12112_12_gram595_leftRows.map Grid.ofRows
private theorem box12112_12_gram595_left_eq : splitChild? row12112Orientation.signs box12112_12_gram595_run32 0 0 2 8 (-159551005110415) false = box12112_12_gram595_left := by decide +kernel

private def box12112_12_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram595_run32 0 0 2 8 (-159551005110415) true).map Grid.toRows)
private def box12112_12_gram595_right : Option (Grid 12) := box12112_12_gram595_rightRows.map Grid.ofRows
private theorem box12112_12_gram595_right_eq : splitChild? row12112Orientation.signs box12112_12_gram595_run32 0 0 2 8 (-159551005110415) true = box12112_12_gram595_right := by decide +kernel

private def box12112_12_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram595_left.bind (run row12112Orientation.signs 32 0x32b6b387b873b3623285b2635382b3628231213032b6b387b873b263b362813282312130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628132b38732b6b873b263b362b38732b6b873b263b3622130b387b873b263b36232b63285))).map Grid.toRows)
private def box12112_12_gram596_run0 : Option (Grid 12) := box12112_12_gram596_run0Rows.map Grid.ofRows
private theorem box12112_12_gram596_run0_eq : (box12112_12_gram595_left.bind (run row12112Orientation.signs 32 0x32b6b387b873b3623285b2635382b3628231213032b6b387b873b263b362813282312130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628132b38732b6b873b263b362b38732b6b873b263b3622130b387b873b263b36232b63285)) = box12112_12_gram596_run0 := by decide +kernel

private def box12112_12_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram596_run0.bind (run row12112Orientation.signs 19 0x32b6b387b873b3623285b2635382b3628231213032b6b387b873b263b362813282312130b387))).map Grid.toRows)
private def box12112_12_gram596_run32 : Option (Grid 12) := box12112_12_gram596_run32Rows.map Grid.ofRows
private theorem box12112_12_gram596_run32_eq : (box12112_12_gram596_run0.bind (run row12112Orientation.signs 19 0x32b6b387b873b3623285b2635382b3628231213032b6b387b873b263b362813282312130b387)) = box12112_12_gram596_run32 := by decide +kernel

private theorem box12112_12_gram596_run : box12112_12_gram595_left.bind (run row12112Orientation.signs 51 0x32b6b387b873b3623285b2635382b3628231213032b6b387b873b263b362813282312130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628132b38732b6b873b263b362b38732b6b873b263b3622130b387b873b263b36232b63285) = box12112_12_gram596_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x32b6b387b873b3623285b2635382b3628231213032b6b387b873b263b362813282312130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628132b38732b6b873b263b362b38732b6b873b263b3622130b387b873b263b36232b63285 box12112_12_gram596_run0_eq (box12112_12_gram596_run32_eq)

private def box12112_12_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram596_run32 0 0 3 6 (134225985611385) false).map Grid.toRows)
private def box12112_12_gram596_left : Option (Grid 12) := box12112_12_gram596_leftRows.map Grid.ofRows
private theorem box12112_12_gram596_left_eq : splitChild? row12112Orientation.signs box12112_12_gram596_run32 0 0 3 6 (134225985611385) false = box12112_12_gram596_left := by decide +kernel

private def box12112_12_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram596_run32 0 0 3 6 (134225985611385) true).map Grid.toRows)
private def box12112_12_gram596_right : Option (Grid 12) := box12112_12_gram596_rightRows.map Grid.ofRows
private theorem box12112_12_gram596_right_eq : splitChild? row12112Orientation.signs box12112_12_gram596_run32 0 0 3 6 (134225985611385) true = box12112_12_gram596_right := by decide +kernel

private def box12112_12_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram596_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram597_run0 : Option (Grid 12) := box12112_12_gram597_run0Rows.map Grid.ofRows
private theorem box12112_12_gram597_run0_eq : (box12112_12_gram596_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram597_run0 := by decide +kernel

private theorem box12112_12_gram597_run : box12112_12_gram596_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram597_run0 :=
  box12112_12_gram597_run0_eq

def box12112_12_gram597 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram597_checked : box12112_12_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram596_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram597_run (by decide +kernel)

private def box12112_12_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram596_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram598_run0 : Option (Grid 12) := box12112_12_gram598_run0Rows.map Grid.ofRows
private theorem box12112_12_gram598_run0_eq : (box12112_12_gram596_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram598_run0 := by decide +kernel

private theorem box12112_12_gram598_run : box12112_12_gram596_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram598_run0 :=
  box12112_12_gram598_run0_eq

def box12112_12_gram598 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram598_checked : box12112_12_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram596_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram598_run (by decide +kernel)

def box12112_12_gram596 : Tree 12 := .split 51 0x32b6b387b873b3623285b2635382b3628231213032b6b387b873b263b362813282312130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628132b38732b6b873b263b362b38732b6b873b263b3622130b387b873b263b36232b63285 3 6 (134225985611385) box12112_12_gram597 box12112_12_gram598
private theorem box12112_12_gram596_checked : box12112_12_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram595_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram596_run box12112_12_gram596_left_eq box12112_12_gram596_right_eq box12112_12_gram597_checked box12112_12_gram598_checked

private def box12112_12_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram595_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_12_gram599_run0 : Option (Grid 12) := box12112_12_gram599_run0Rows.map Grid.ofRows
private theorem box12112_12_gram599_run0_eq : (box12112_12_gram595_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_12_gram599_run0 := by decide +kernel

private def box12112_12_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram599_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_12_gram599_run32 : Option (Grid 12) := box12112_12_gram599_run32Rows.map Grid.ofRows
private theorem box12112_12_gram599_run32_eq : (box12112_12_gram599_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_12_gram599_run32 := by decide +kernel

private theorem box12112_12_gram599_run : box12112_12_gram595_right.bind (run row12112Orientation.signs 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_12_gram599_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 box12112_12_gram599_run0_eq (box12112_12_gram599_run32_eq)

private def box12112_12_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram599_run32 0 0 3 6 (134225985611385) false).map Grid.toRows)
private def box12112_12_gram599_left : Option (Grid 12) := box12112_12_gram599_leftRows.map Grid.ofRows
private theorem box12112_12_gram599_left_eq : splitChild? row12112Orientation.signs box12112_12_gram599_run32 0 0 3 6 (134225985611385) false = box12112_12_gram599_left := by decide +kernel

private def box12112_12_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram599_run32 0 0 3 6 (134225985611385) true).map Grid.toRows)
private def box12112_12_gram599_right : Option (Grid 12) := box12112_12_gram599_rightRows.map Grid.ofRows
private theorem box12112_12_gram599_right_eq : splitChild? row12112Orientation.signs box12112_12_gram599_run32 0 0 3 6 (134225985611385) true = box12112_12_gram599_right := by decide +kernel

private def box12112_12_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram599_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8a2b832b6a8b57285a19472b3b583b873b5637563b263b3729172b362a15265325132213053b8a2b832b6a8b5728576b372b3b583b873b5637563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362))).map Grid.toRows)
private def box12112_12_gram600_run0 : Option (Grid 12) := box12112_12_gram600_run0Rows.map Grid.ofRows
private theorem box12112_12_gram600_run0_eq : (box12112_12_gram599_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8a2b832b6a8b57285a19472b3b583b873b5637563b263b3729172b362a15265325132213053b8a2b832b6a8b5728576b372b3b583b873b5637563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362)) = box12112_12_gram600_run0 := by decide +kernel

private def box12112_12_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram600_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8a2b832b6a8b57285a19472b3b583b873b5637563b263b3729172b362a15265325132213053b8a2b832b6a8b5728576b372b3b583b873b5637563b263b372b362))).map Grid.toRows)
private def box12112_12_gram600_run32 : Option (Grid 12) := box12112_12_gram600_run32Rows.map Grid.ofRows
private theorem box12112_12_gram600_run32_eq : (box12112_12_gram600_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8a2b832b6a8b57285a19472b3b583b873b5637563b263b3729172b362a15265325132213053b8a2b832b6a8b5728576b372b3b583b873b5637563b263b372b362)) = box12112_12_gram600_run32 := by decide +kernel

private def box12112_12_gram600_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram600_run32.bind (run row12112Orientation.signs 17 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8))).map Grid.toRows)
private def box12112_12_gram600_run64 : Option (Grid 12) := box12112_12_gram600_run64Rows.map Grid.ofRows
private theorem box12112_12_gram600_run64_eq : (box12112_12_gram600_run32.bind (run row12112Orientation.signs 17 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8)) = box12112_12_gram600_run64 := by decide +kernel

private theorem box12112_12_gram600_run : box12112_12_gram599_left.bind (run row12112Orientation.signs 81 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8a2b832b6a8b57285a19472b3b583b873b5637563b263b3729172b362a15265325132213053b8a2b832b6a8b5728576b372b3b583b873b5637563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362) = box12112_12_gram600_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8a2b832b6a8b57285a19472b3b583b873b5637563b263b3729172b362a15265325132213053b8a2b832b6a8b5728576b372b3b583b873b5637563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362 box12112_12_gram600_run0_eq (run_from_eq row12112Orientation.signs 32 17 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8a2b832b6a8b57285a19472b3b583b873b5637563b263b3729172b362a15265325132213053b8a2b832b6a8b5728576b372b3b583b873b5637563b263b372b362 box12112_12_gram600_run32_eq (box12112_12_gram600_run64_eq))

def box12112_12_gram600 : Tree 12 := .close 81 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132a941213053b8a2b832b6a8b57285a19472b3b583b873b5637563b263b3729172b362a15265325132213053b8a2b832b6a8b5728576b372b3b583b873b5637563b263b372b362653232b65186728576b386737563b2638163b372b362763261322130512032b6728576b372b37563b26372635063b36265326032b38732b67683b873b263b362
private theorem box12112_12_gram600_checked : box12112_12_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram599_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram600_run (by decide +kernel)

private def box12112_12_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram599_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_12_gram601_run0 : Option (Grid 12) := box12112_12_gram601_run0Rows.map Grid.ofRows
private theorem box12112_12_gram601_run0_eq : (box12112_12_gram599_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_12_gram601_run0 := by decide +kernel

private theorem box12112_12_gram601_run : box12112_12_gram599_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_12_gram601_run0 :=
  box12112_12_gram601_run0_eq

def box12112_12_gram601 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_12_gram601_checked : box12112_12_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram599_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram601_run (by decide +kernel)

def box12112_12_gram599 : Tree 12 := .split 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 3 6 (134225985611385) box12112_12_gram600 box12112_12_gram601
private theorem box12112_12_gram599_checked : box12112_12_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram599_run box12112_12_gram599_left_eq box12112_12_gram599_right_eq box12112_12_gram600_checked box12112_12_gram601_checked

def box12112_12_gram595 : Tree 12 := .split 58 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b173b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263 2 8 (-159551005110415) box12112_12_gram596 box12112_12_gram599
private theorem box12112_12_gram595_checked : box12112_12_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram594_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram595_run box12112_12_gram595_left_eq box12112_12_gram595_right_eq box12112_12_gram596_checked box12112_12_gram599_checked

private def box12112_12_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram594_right.bind (run row12112Orientation.signs 3 0x806386526583))).map Grid.toRows)
private def box12112_12_gram602_run0 : Option (Grid 12) := box12112_12_gram602_run0Rows.map Grid.ofRows
private theorem box12112_12_gram602_run0_eq : (box12112_12_gram594_right.bind (run row12112Orientation.signs 3 0x806386526583)) = box12112_12_gram602_run0 := by decide +kernel

private theorem box12112_12_gram602_run : box12112_12_gram594_right.bind (run row12112Orientation.signs 3 0x806386526583) = box12112_12_gram602_run0 :=
  box12112_12_gram602_run0_eq

def box12112_12_gram602 : Tree 12 := .close 3 0x806386526583
private theorem box12112_12_gram602_checked : box12112_12_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram594_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram602_run (by decide +kernel)

def box12112_12_gram594 : Tree 12 := .split 1 0xb362 3 6 (158213729252115) box12112_12_gram595 box12112_12_gram602
private theorem box12112_12_gram594_checked : box12112_12_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram593_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram594_run box12112_12_gram594_left_eq box12112_12_gram594_right_eq box12112_12_gram595_checked box12112_12_gram602_checked

private def box12112_12_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram593_right.bind (run row12112Orientation.signs 23 0x3210b062813260328231762121303210728365828132613282312130321086732130321021306120321072302130))).map Grid.toRows)
private def box12112_12_gram603_run0 : Option (Grid 12) := box12112_12_gram603_run0Rows.map Grid.ofRows
private theorem box12112_12_gram603_run0_eq : (box12112_12_gram593_right.bind (run row12112Orientation.signs 23 0x3210b062813260328231762121303210728365828132613282312130321086732130321021306120321072302130)) = box12112_12_gram603_run0 := by decide +kernel

private theorem box12112_12_gram603_run : box12112_12_gram593_right.bind (run row12112Orientation.signs 23 0x3210b062813260328231762121303210728365828132613282312130321086732130321021306120321072302130) = box12112_12_gram603_run0 :=
  box12112_12_gram603_run0_eq

private def box12112_12_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram603_run0 0 0 3 6 (158213729252115) false).map Grid.toRows)
private def box12112_12_gram603_left : Option (Grid 12) := box12112_12_gram603_leftRows.map Grid.ofRows
private theorem box12112_12_gram603_left_eq : splitChild? row12112Orientation.signs box12112_12_gram603_run0 0 0 3 6 (158213729252115) false = box12112_12_gram603_left := by decide +kernel

private def box12112_12_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram603_run0 0 0 3 6 (158213729252115) true).map Grid.toRows)
private def box12112_12_gram603_right : Option (Grid 12) := box12112_12_gram603_rightRows.map Grid.ofRows
private theorem box12112_12_gram603_right_eq : splitChild? row12112Orientation.signs box12112_12_gram603_run0 0 0 3 6 (158213729252115) true = box12112_12_gram603_right := by decide +kernel

private def box12112_12_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram603_left.bind (run row12112Orientation.signs 25 0xb387b873b263b362b387b873b263b362b387b873b263b3877285b8737521b3625132927151868673b173b263516265326132))).map Grid.toRows)
private def box12112_12_gram604_run0 : Option (Grid 12) := box12112_12_gram604_run0Rows.map Grid.ofRows
private theorem box12112_12_gram604_run0_eq : (box12112_12_gram603_left.bind (run row12112Orientation.signs 25 0xb387b873b263b362b387b873b263b362b387b873b263b3877285b8737521b3625132927151868673b173b263516265326132)) = box12112_12_gram604_run0 := by decide +kernel

private theorem box12112_12_gram604_run : box12112_12_gram603_left.bind (run row12112Orientation.signs 25 0xb387b873b263b362b387b873b263b362b387b873b263b3877285b8737521b3625132927151868673b173b263516265326132) = box12112_12_gram604_run0 :=
  box12112_12_gram604_run0_eq

private def box12112_12_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram604_run0 0 0 3 6 (134225985611385) false).map Grid.toRows)
private def box12112_12_gram604_left : Option (Grid 12) := box12112_12_gram604_leftRows.map Grid.ofRows
private theorem box12112_12_gram604_left_eq : splitChild? row12112Orientation.signs box12112_12_gram604_run0 0 0 3 6 (134225985611385) false = box12112_12_gram604_left := by decide +kernel

private def box12112_12_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram604_run0 0 0 3 6 (134225985611385) true).map Grid.toRows)
private def box12112_12_gram604_right : Option (Grid 12) := box12112_12_gram604_rightRows.map Grid.ofRows
private theorem box12112_12_gram604_right_eq : splitChild? row12112Orientation.signs box12112_12_gram604_run0 0 0 3 6 (134225985611385) true = box12112_12_gram604_right := by decide +kernel

private def box12112_12_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram604_left.bind (run row12112Orientation.signs 5 0x92717521726376839162))).map Grid.toRows)
private def box12112_12_gram605_run0 : Option (Grid 12) := box12112_12_gram605_run0Rows.map Grid.ofRows
private theorem box12112_12_gram605_run0_eq : (box12112_12_gram604_left.bind (run row12112Orientation.signs 5 0x92717521726376839162)) = box12112_12_gram605_run0 := by decide +kernel

private theorem box12112_12_gram605_run : box12112_12_gram604_left.bind (run row12112Orientation.signs 5 0x92717521726376839162) = box12112_12_gram605_run0 :=
  box12112_12_gram605_run0_eq

private def box12112_12_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram605_run0 0 0 2 8 (-132978308083090) false).map Grid.toRows)
private def box12112_12_gram605_left : Option (Grid 12) := box12112_12_gram605_leftRows.map Grid.ofRows
private theorem box12112_12_gram605_left_eq : splitChild? row12112Orientation.signs box12112_12_gram605_run0 0 0 2 8 (-132978308083090) false = box12112_12_gram605_left := by decide +kernel

private def box12112_12_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram605_run0 0 0 2 8 (-132978308083090) true).map Grid.toRows)
private def box12112_12_gram605_right : Option (Grid 12) := box12112_12_gram605_rightRows.map Grid.ofRows
private theorem box12112_12_gram605_right_eq : splitChild? row12112Orientation.signs box12112_12_gram605_run0 0 0 2 8 (-132978308083090) true = box12112_12_gram605_right := by decide +kernel

private def box12112_12_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram605_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram606_run0 : Option (Grid 12) := box12112_12_gram606_run0Rows.map Grid.ofRows
private theorem box12112_12_gram606_run0_eq : (box12112_12_gram605_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram606_run0 := by decide +kernel

private theorem box12112_12_gram606_run : box12112_12_gram605_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram606_run0 :=
  box12112_12_gram606_run0_eq

def box12112_12_gram606 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram606_checked : box12112_12_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram605_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram606_run (by decide +kernel)

private def box12112_12_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram605_right.bind (run row12112Orientation.signs 15 0xb873b263b372b362b263b372b362b263b372b362b263b372b3627285b263))).map Grid.toRows)
private def box12112_12_gram607_run0 : Option (Grid 12) := box12112_12_gram607_run0Rows.map Grid.ofRows
private theorem box12112_12_gram607_run0_eq : (box12112_12_gram605_right.bind (run row12112Orientation.signs 15 0xb873b263b372b362b263b372b362b263b372b362b263b372b3627285b263)) = box12112_12_gram607_run0 := by decide +kernel

private theorem box12112_12_gram607_run : box12112_12_gram605_right.bind (run row12112Orientation.signs 15 0xb873b263b372b362b263b372b362b263b372b362b263b372b3627285b263) = box12112_12_gram607_run0 :=
  box12112_12_gram607_run0_eq

private def box12112_12_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram607_run0 0 0 3 6 (122232113791020) false).map Grid.toRows)
private def box12112_12_gram607_left : Option (Grid 12) := box12112_12_gram607_leftRows.map Grid.ofRows
private theorem box12112_12_gram607_left_eq : splitChild? row12112Orientation.signs box12112_12_gram607_run0 0 0 3 6 (122232113791020) false = box12112_12_gram607_left := by decide +kernel

private def box12112_12_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram607_run0 0 0 3 6 (122232113791020) true).map Grid.toRows)
private def box12112_12_gram607_right : Option (Grid 12) := box12112_12_gram607_rightRows.map Grid.ofRows
private theorem box12112_12_gram607_right_eq : splitChild? row12112Orientation.signs box12112_12_gram607_run0 0 0 3 6 (122232113791020) true = box12112_12_gram607_right := by decide +kernel

private def box12112_12_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram607_left.bind (run row12112Orientation.signs 32 0xa042a2b142b1b271b241b4214230421042a5b1a4b172a152b432a2b140314321421042a5b1a472b3b263b372b172b362a1524031b480a2b8a8b572b3b873b563b263b063b372b362b1324391403193b6b2637263b372b362439193b6a1947683b2637263b982b372b36293629162653261326032))).map Grid.toRows)
private def box12112_12_gram608_run0 : Option (Grid 12) := box12112_12_gram608_run0Rows.map Grid.ofRows
private theorem box12112_12_gram608_run0_eq : (box12112_12_gram607_left.bind (run row12112Orientation.signs 32 0xa042a2b142b1b271b241b4214230421042a5b1a4b172a152b432a2b140314321421042a5b1a472b3b263b372b172b362a1524031b480a2b8a8b572b3b873b563b263b063b372b362b1324391403193b6b2637263b372b362439193b6a1947683b2637263b982b372b36293629162653261326032)) = box12112_12_gram608_run0 := by decide +kernel

private def box12112_12_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram608_run0.bind (run row12112Orientation.signs 26 0xa042a2b142b1b271b241b4214230421042a5b1a4b172a152b432a2b140314321421042a5b1a472b3b263b372b172b362a1524031))).map Grid.toRows)
private def box12112_12_gram608_run32 : Option (Grid 12) := box12112_12_gram608_run32Rows.map Grid.ofRows
private theorem box12112_12_gram608_run32_eq : (box12112_12_gram608_run0.bind (run row12112Orientation.signs 26 0xa042a2b142b1b271b241b4214230421042a5b1a4b172a152b432a2b140314321421042a5b1a472b3b263b372b172b362a1524031)) = box12112_12_gram608_run32 := by decide +kernel

private theorem box12112_12_gram608_run : box12112_12_gram607_left.bind (run row12112Orientation.signs 58 0xa042a2b142b1b271b241b4214230421042a5b1a4b172a152b432a2b140314321421042a5b1a472b3b263b372b172b362a1524031b480a2b8a8b572b3b873b563b263b063b372b362b1324391403193b6b2637263b372b362439193b6a1947683b2637263b982b372b36293629162653261326032) = box12112_12_gram608_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xa042a2b142b1b271b241b4214230421042a5b1a4b172a152b432a2b140314321421042a5b1a472b3b263b372b172b362a1524031b480a2b8a8b572b3b873b563b263b063b372b362b1324391403193b6b2637263b372b362439193b6a1947683b2637263b982b372b36293629162653261326032 box12112_12_gram608_run0_eq (box12112_12_gram608_run32_eq)

def box12112_12_gram608 : Tree 12 := .close 58 0xa042a2b142b1b271b241b4214230421042a5b1a4b172a152b432a2b140314321421042a5b1a472b3b263b372b172b362a1524031b480a2b8a8b572b3b873b563b263b063b372b362b1324391403193b6b2637263b372b362439193b6a1947683b2637263b982b372b36293629162653261326032
private theorem box12112_12_gram608_checked : box12112_12_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram607_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram608_run (by decide +kernel)

private def box12112_12_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram607_right.bind (run row12112Orientation.signs 32 0xb1a4a194b453a972b372b172a152b43292714321a2b85496a8b542a572b3b5839583b873b263b372b36243914210a2b893b6a8b5b873b563b2637263b372b362916265326132))).map Grid.toRows)
private def box12112_12_gram609_run0 : Option (Grid 12) := box12112_12_gram609_run0Rows.map Grid.ofRows
private theorem box12112_12_gram609_run0_eq : (box12112_12_gram607_right.bind (run row12112Orientation.signs 32 0xb1a4a194b453a972b372b172a152b43292714321a2b85496a8b542a572b3b5839583b873b263b372b36243914210a2b893b6a8b5b873b563b2637263b372b362916265326132)) = box12112_12_gram609_run0 := by decide +kernel

private def box12112_12_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram609_run0.bind (run row12112Orientation.signs 3 0xb1a4a194b453))).map Grid.toRows)
private def box12112_12_gram609_run32 : Option (Grid 12) := box12112_12_gram609_run32Rows.map Grid.ofRows
private theorem box12112_12_gram609_run32_eq : (box12112_12_gram609_run0.bind (run row12112Orientation.signs 3 0xb1a4a194b453)) = box12112_12_gram609_run32 := by decide +kernel

private theorem box12112_12_gram609_run : box12112_12_gram607_right.bind (run row12112Orientation.signs 35 0xb1a4a194b453a972b372b172a152b43292714321a2b85496a8b542a572b3b5839583b873b263b372b36243914210a2b893b6a8b5b873b563b2637263b372b362916265326132) = box12112_12_gram609_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4a194b453a972b372b172a152b43292714321a2b85496a8b542a572b3b5839583b873b263b372b36243914210a2b893b6a8b5b873b563b2637263b372b362916265326132 box12112_12_gram609_run0_eq (box12112_12_gram609_run32_eq)

def box12112_12_gram609 : Tree 12 := .close 35 0xb1a4a194b453a972b372b172a152b43292714321a2b85496a8b542a572b3b5839583b873b263b372b36243914210a2b893b6a8b5b873b563b2637263b372b362916265326132
private theorem box12112_12_gram609_checked : box12112_12_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram607_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram609_run (by decide +kernel)

def box12112_12_gram607 : Tree 12 := .split 15 0xb873b263b372b362b263b372b362b263b372b362b263b372b3627285b263 3 6 (122232113791020) box12112_12_gram608 box12112_12_gram609
private theorem box12112_12_gram607_checked : box12112_12_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram605_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram607_run box12112_12_gram607_left_eq box12112_12_gram607_right_eq box12112_12_gram608_checked box12112_12_gram609_checked

def box12112_12_gram605 : Tree 12 := .split 5 0x92717521726376839162 2 8 (-132978308083090) box12112_12_gram606 box12112_12_gram607
private theorem box12112_12_gram605_checked : box12112_12_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram604_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram605_run box12112_12_gram605_left_eq box12112_12_gram605_right_eq box12112_12_gram606_checked box12112_12_gram607_checked

private def box12112_12_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram604_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b986b586a8b5728572b35493b58395837583b8738673b2634253b362b132439140317621b38793b6b5865386b2867285b8738673b3624391823176216521b980b387b873b2638163b063b36293629162b062906261326032))).map Grid.toRows)
private def box12112_12_gram610_run0 : Option (Grid 12) := box12112_12_gram610_run0Rows.map Grid.ofRows
private theorem box12112_12_gram610_run0_eq : (box12112_12_gram604_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b986b586a8b5728572b35493b58395837583b8738673b2634253b362b132439140317621b38793b6b5865386b2867285b8738673b3624391823176216521b980b387b873b2638163b063b36293629162b062906261326032)) = box12112_12_gram610_run0 := by decide +kernel

private def box12112_12_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram610_run0.bind (run row12112Orientation.signs 29 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b986b586a8b5728572b35493b58395837583b8738673b263))).map Grid.toRows)
private def box12112_12_gram610_run32 : Option (Grid 12) := box12112_12_gram610_run32Rows.map Grid.ofRows
private theorem box12112_12_gram610_run32_eq : (box12112_12_gram610_run0.bind (run row12112Orientation.signs 29 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b986b586a8b5728572b35493b58395837583b8738673b263)) = box12112_12_gram610_run32 := by decide +kernel

private theorem box12112_12_gram610_run : box12112_12_gram604_right.bind (run row12112Orientation.signs 61 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b986b586a8b5728572b35493b58395837583b8738673b2634253b362b132439140317621b38793b6b5865386b2867285b8738673b3624391823176216521b980b387b873b2638163b063b36293629162b062906261326032) = box12112_12_gram610_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b986b586a8b5728572b35493b58395837583b8738673b2634253b362b132439140317621b38793b6b5865386b2867285b8738673b3624391823176216521b980b387b873b2638163b063b36293629162b062906261326032 box12112_12_gram610_run0_eq (box12112_12_gram610_run32_eq)

def box12112_12_gram610 : Tree 12 := .close 61 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b986b586a8b5728572b35493b58395837583b8738673b2634253b362b132439140317621b38793b6b5865386b2867285b8738673b3624391823176216521b980b387b873b2638163b063b36293629162b062906261326032
private theorem box12112_12_gram610_checked : box12112_12_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram604_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram610_run (by decide +kernel)

def box12112_12_gram604 : Tree 12 := .split 25 0xb387b873b263b362b387b873b263b362b387b873b263b3877285b8737521b3625132927151868673b173b263516265326132 3 6 (134225985611385) box12112_12_gram605 box12112_12_gram610
private theorem box12112_12_gram604_checked : box12112_12_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram603_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram604_run box12112_12_gram604_left_eq box12112_12_gram604_right_eq box12112_12_gram605_checked box12112_12_gram610_checked

private def box12112_12_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram603_right.bind (run row12112Orientation.signs 3 0x865265838673))).map Grid.toRows)
private def box12112_12_gram611_run0 : Option (Grid 12) := box12112_12_gram611_run0Rows.map Grid.ofRows
private theorem box12112_12_gram611_run0_eq : (box12112_12_gram603_right.bind (run row12112Orientation.signs 3 0x865265838673)) = box12112_12_gram611_run0 := by decide +kernel

private theorem box12112_12_gram611_run : box12112_12_gram603_right.bind (run row12112Orientation.signs 3 0x865265838673) = box12112_12_gram611_run0 :=
  box12112_12_gram611_run0_eq

def box12112_12_gram611 : Tree 12 := .close 3 0x865265838673
private theorem box12112_12_gram611_checked : box12112_12_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram603_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram611_run (by decide +kernel)

def box12112_12_gram603 : Tree 12 := .split 23 0x3210b062813260328231762121303210728365828132613282312130321086732130321021306120321072302130 3 6 (158213729252115) box12112_12_gram604 box12112_12_gram611
private theorem box12112_12_gram603_checked : box12112_12_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram593_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram603_run box12112_12_gram603_left_eq box12112_12_gram603_right_eq box12112_12_gram604_checked box12112_12_gram611_checked

def box12112_12_gram593 : Tree 12 := .split 0 0x0 2 3 (77665065898573) box12112_12_gram594 box12112_12_gram603
private theorem box12112_12_gram593_checked : box12112_12_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram592_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram593_run box12112_12_gram593_left_eq box12112_12_gram593_right_eq box12112_12_gram594_checked box12112_12_gram603_checked

private theorem box12112_12_gram612_run : box12112_12_gram592_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram592_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram592_right

private def box12112_12_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram592_right 0 0 2 3 (85651997337152) false).map Grid.toRows)
private def box12112_12_gram612_left : Option (Grid 12) := box12112_12_gram612_leftRows.map Grid.ofRows
private theorem box12112_12_gram612_left_eq : splitChild? row12112Orientation.signs box12112_12_gram592_right 0 0 2 3 (85651997337152) false = box12112_12_gram612_left := by decide +kernel

private def box12112_12_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram592_right 0 0 2 3 (85651997337152) true).map Grid.toRows)
private def box12112_12_gram612_right : Option (Grid 12) := box12112_12_gram612_rightRows.map Grid.ofRows
private theorem box12112_12_gram612_right_eq : splitChild? row12112Orientation.signs box12112_12_gram592_right 0 0 2 3 (85651997337152) true = box12112_12_gram612_right := by decide +kernel

private def box12112_12_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram612_left.bind (run row12112Orientation.signs 3 0xb387b873b362))).map Grid.toRows)
private def box12112_12_gram613_run0 : Option (Grid 12) := box12112_12_gram613_run0Rows.map Grid.ofRows
private theorem box12112_12_gram613_run0_eq : (box12112_12_gram612_left.bind (run row12112Orientation.signs 3 0xb387b873b362)) = box12112_12_gram613_run0 := by decide +kernel

private theorem box12112_12_gram613_run : box12112_12_gram612_left.bind (run row12112Orientation.signs 3 0xb387b873b362) = box12112_12_gram613_run0 :=
  box12112_12_gram613_run0_eq

private def box12112_12_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram613_run0 0 0 3 6 (158213729252115) false).map Grid.toRows)
private def box12112_12_gram613_left : Option (Grid 12) := box12112_12_gram613_leftRows.map Grid.ofRows
private theorem box12112_12_gram613_left_eq : splitChild? row12112Orientation.signs box12112_12_gram613_run0 0 0 3 6 (158213729252115) false = box12112_12_gram613_left := by decide +kernel

private def box12112_12_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram613_run0 0 0 3 6 (158213729252115) true).map Grid.toRows)
private def box12112_12_gram613_right : Option (Grid 12) := box12112_12_gram613_rightRows.map Grid.ofRows
private theorem box12112_12_gram613_right_eq : splitChild? row12112Orientation.signs box12112_12_gram613_run0 0 0 3 6 (158213729252115) true = box12112_12_gram613_right := by decide +kernel

private def box12112_12_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram613_left.bind (run row12112Orientation.signs 12 0x6032b387b873b362b387b873b263b387b873b3628673b263))).map Grid.toRows)
private def box12112_12_gram614_run0 : Option (Grid 12) := box12112_12_gram614_run0Rows.map Grid.ofRows
private theorem box12112_12_gram614_run0_eq : (box12112_12_gram613_left.bind (run row12112Orientation.signs 12 0x6032b387b873b362b387b873b263b387b873b3628673b263)) = box12112_12_gram614_run0 := by decide +kernel

private theorem box12112_12_gram614_run : box12112_12_gram613_left.bind (run row12112Orientation.signs 12 0x6032b387b873b362b387b873b263b387b873b3628673b263) = box12112_12_gram614_run0 :=
  box12112_12_gram614_run0_eq

private def box12112_12_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram614_run0 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram614_left : Option (Grid 12) := box12112_12_gram614_leftRows.map Grid.ofRows
private theorem box12112_12_gram614_left_eq : splitChild? row12112Orientation.signs box12112_12_gram614_run0 0 0 2 8 (-66595385197878) false = box12112_12_gram614_left := by decide +kernel

private def box12112_12_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram614_run0 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram614_right : Option (Grid 12) := box12112_12_gram614_rightRows.map Grid.ofRows
private theorem box12112_12_gram614_right_eq : splitChild? row12112Orientation.signs box12112_12_gram614_run0 0 0 2 8 (-66595385197878) true = box12112_12_gram614_right := by decide +kernel

private def box12112_12_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram614_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_12_gram615_run0 : Option (Grid 12) := box12112_12_gram615_run0Rows.map Grid.ofRows
private theorem box12112_12_gram615_run0_eq : (box12112_12_gram614_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_12_gram615_run0 := by decide +kernel

private theorem box12112_12_gram615_run : box12112_12_gram614_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_12_gram615_run0 :=
  box12112_12_gram615_run0_eq

private def box12112_12_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram615_run0 0 0 2 3 (55046358133675) false).map Grid.toRows)
private def box12112_12_gram615_left : Option (Grid 12) := box12112_12_gram615_leftRows.map Grid.ofRows
private theorem box12112_12_gram615_left_eq : splitChild? row12112Orientation.signs box12112_12_gram615_run0 0 0 2 3 (55046358133675) false = box12112_12_gram615_left := by decide +kernel

private def box12112_12_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram615_run0 0 0 2 3 (55046358133675) true).map Grid.toRows)
private def box12112_12_gram615_right : Option (Grid 12) := box12112_12_gram615_rightRows.map Grid.ofRows
private theorem box12112_12_gram615_right_eq : splitChild? row12112Orientation.signs box12112_12_gram615_run0 0 0 2 3 (55046358133675) true = box12112_12_gram615_right := by decide +kernel

private def box12112_12_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram615_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362))).map Grid.toRows)
private def box12112_12_gram616_run0 : Option (Grid 12) := box12112_12_gram616_run0Rows.map Grid.ofRows
private theorem box12112_12_gram616_run0_eq : (box12112_12_gram615_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362)) = box12112_12_gram616_run0 := by decide +kernel

private theorem box12112_12_gram616_run : box12112_12_gram615_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362) = box12112_12_gram616_run0 :=
  box12112_12_gram616_run0_eq

def box12112_12_gram616 : Tree 12 := .close 4 0x32b6b283b873b362
private theorem box12112_12_gram616_checked : box12112_12_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram615_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram616_run (by decide +kernel)

private def box12112_12_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram615_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2635182b362513281305186b26351628062865361828162865265326132603261302130))).map Grid.toRows)
private def box12112_12_gram617_run0 : Option (Grid 12) := box12112_12_gram617_run0Rows.map Grid.ofRows
private theorem box12112_12_gram617_run0_eq : (box12112_12_gram615_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2635182b362513281305186b26351628062865361828162865265326132603261302130)) = box12112_12_gram617_run0 := by decide +kernel

private def box12112_12_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram617_run0.bind (run row12112Orientation.signs 4 0xb387b873b263b362))).map Grid.toRows)
private def box12112_12_gram617_run32 : Option (Grid 12) := box12112_12_gram617_run32Rows.map Grid.ofRows
private theorem box12112_12_gram617_run32_eq : (box12112_12_gram617_run0.bind (run row12112Orientation.signs 4 0xb387b873b263b362)) = box12112_12_gram617_run32 := by decide +kernel

private theorem box12112_12_gram617_run : box12112_12_gram615_right.bind (run row12112Orientation.signs 36 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2635182b362513281305186b26351628062865361828162865265326132603261302130) = box12112_12_gram617_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2635182b362513281305186b26351628062865361828162865265326132603261302130 box12112_12_gram617_run0_eq (box12112_12_gram617_run32_eq)

private def box12112_12_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram617_run32 0 0 3 6 (134225985611385) false).map Grid.toRows)
private def box12112_12_gram617_left : Option (Grid 12) := box12112_12_gram617_leftRows.map Grid.ofRows
private theorem box12112_12_gram617_left_eq : splitChild? row12112Orientation.signs box12112_12_gram617_run32 0 0 3 6 (134225985611385) false = box12112_12_gram617_left := by decide +kernel

private def box12112_12_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram617_run32 0 0 3 6 (134225985611385) true).map Grid.toRows)
private def box12112_12_gram617_right : Option (Grid 12) := box12112_12_gram617_rightRows.map Grid.ofRows
private theorem box12112_12_gram617_right_eq : splitChild? row12112Orientation.signs box12112_12_gram617_run32 0 0 3 6 (134225985611385) true = box12112_12_gram617_right := by decide +kernel

private def box12112_12_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram617_left.bind (run row12112Orientation.signs 28 0xb283b273b382b37232b8728582b372b3b873b263b372b362728582b372b3b873b263b372b362752172807230728570837563b2637063b362))).map Grid.toRows)
private def box12112_12_gram618_run0 : Option (Grid 12) := box12112_12_gram618_run0Rows.map Grid.ofRows
private theorem box12112_12_gram618_run0_eq : (box12112_12_gram617_left.bind (run row12112Orientation.signs 28 0xb283b273b382b37232b8728582b372b3b873b263b372b362728582b372b3b873b263b372b362752172807230728570837563b2637063b362)) = box12112_12_gram618_run0 := by decide +kernel

private theorem box12112_12_gram618_run : box12112_12_gram617_left.bind (run row12112Orientation.signs 28 0xb283b273b382b37232b8728582b372b3b873b263b372b362728582b372b3b873b263b372b362752172807230728570837563b2637063b362) = box12112_12_gram618_run0 :=
  box12112_12_gram618_run0_eq

def box12112_12_gram618 : Tree 12 := .close 28 0xb283b273b382b37232b8728582b372b3b873b263b372b362728582b372b3b873b263b372b362752172807230728570837563b2637063b362
private theorem box12112_12_gram618_checked : box12112_12_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram617_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram618_run (by decide +kernel)

private def box12112_12_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram617_right.bind (run row12112Orientation.signs 10 0x8732728032808230723032b67083706380626032))).map Grid.toRows)
private def box12112_12_gram619_run0 : Option (Grid 12) := box12112_12_gram619_run0Rows.map Grid.ofRows
private theorem box12112_12_gram619_run0_eq : (box12112_12_gram617_right.bind (run row12112Orientation.signs 10 0x8732728032808230723032b67083706380626032)) = box12112_12_gram619_run0 := by decide +kernel

private theorem box12112_12_gram619_run : box12112_12_gram617_right.bind (run row12112Orientation.signs 10 0x8732728032808230723032b67083706380626032) = box12112_12_gram619_run0 :=
  box12112_12_gram619_run0_eq

def box12112_12_gram619 : Tree 12 := .close 10 0x8732728032808230723032b67083706380626032
private theorem box12112_12_gram619_checked : box12112_12_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram617_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram619_run (by decide +kernel)

def box12112_12_gram617 : Tree 12 := .split 36 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2635182b362513281305186b26351628062865361828162865265326132603261302130 3 6 (134225985611385) box12112_12_gram618 box12112_12_gram619
private theorem box12112_12_gram617_checked : box12112_12_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram615_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram617_run box12112_12_gram617_left_eq box12112_12_gram617_right_eq box12112_12_gram618_checked box12112_12_gram619_checked

def box12112_12_gram615 : Tree 12 := .split 1 0x6582 2 3 (55046358133675) box12112_12_gram616 box12112_12_gram617
private theorem box12112_12_gram615_checked : box12112_12_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram614_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram615_run box12112_12_gram615_left_eq box12112_12_gram615_right_eq box12112_12_gram616_checked box12112_12_gram617_checked

private def box12112_12_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram614_right.bind (run row12112Orientation.signs 4 0xb286b283b8638620))).map Grid.toRows)
private def box12112_12_gram620_run0 : Option (Grid 12) := box12112_12_gram620_run0Rows.map Grid.ofRows
private theorem box12112_12_gram620_run0_eq : (box12112_12_gram614_right.bind (run row12112Orientation.signs 4 0xb286b283b8638620)) = box12112_12_gram620_run0 := by decide +kernel

private theorem box12112_12_gram620_run : box12112_12_gram614_right.bind (run row12112Orientation.signs 4 0xb286b283b8638620) = box12112_12_gram620_run0 :=
  box12112_12_gram620_run0_eq

def box12112_12_gram620 : Tree 12 := .close 4 0xb286b283b8638620
private theorem box12112_12_gram620_checked : box12112_12_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram614_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram620_run (by decide +kernel)

def box12112_12_gram614 : Tree 12 := .split 12 0x6032b387b873b362b387b873b263b387b873b3628673b263 2 8 (-66595385197878) box12112_12_gram615 box12112_12_gram620
private theorem box12112_12_gram614_checked : box12112_12_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram613_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram614_run box12112_12_gram614_left_eq box12112_12_gram614_right_eq box12112_12_gram615_checked box12112_12_gram620_checked

private def box12112_12_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram613_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362))).map Grid.toRows)
private def box12112_12_gram621_run0 : Option (Grid 12) := box12112_12_gram621_run0Rows.map Grid.ofRows
private theorem box12112_12_gram621_run0_eq : (box12112_12_gram613_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362)) = box12112_12_gram621_run0 := by decide +kernel

private theorem box12112_12_gram621_run : box12112_12_gram613_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362) = box12112_12_gram621_run0 :=
  box12112_12_gram621_run0_eq

def box12112_12_gram621 : Tree 12 := .close 6 0x32b6b386b387b8738673b362
private theorem box12112_12_gram621_checked : box12112_12_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram613_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram621_run (by decide +kernel)

def box12112_12_gram613 : Tree 12 := .split 3 0xb387b873b362 3 6 (158213729252115) box12112_12_gram614 box12112_12_gram621
private theorem box12112_12_gram613_checked : box12112_12_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram612_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram613_run box12112_12_gram613_left_eq box12112_12_gram613_right_eq box12112_12_gram614_checked box12112_12_gram621_checked

private def box12112_12_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram612_right.bind (run row12112Orientation.signs 29 0x72836582816282318673816282317621213032107283613282312130321086738162763261322130612032107283867321303210425372302130))).map Grid.toRows)
private def box12112_12_gram622_run0 : Option (Grid 12) := box12112_12_gram622_run0Rows.map Grid.ofRows
private theorem box12112_12_gram622_run0_eq : (box12112_12_gram612_right.bind (run row12112Orientation.signs 29 0x72836582816282318673816282317621213032107283613282312130321086738162763261322130612032107283867321303210425372302130)) = box12112_12_gram622_run0 := by decide +kernel

private theorem box12112_12_gram622_run : box12112_12_gram612_right.bind (run row12112Orientation.signs 29 0x72836582816282318673816282317621213032107283613282312130321086738162763261322130612032107283867321303210425372302130) = box12112_12_gram622_run0 :=
  box12112_12_gram622_run0_eq

private def box12112_12_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram622_run0 0 0 3 6 (158213729252115) false).map Grid.toRows)
private def box12112_12_gram622_left : Option (Grid 12) := box12112_12_gram622_leftRows.map Grid.ofRows
private theorem box12112_12_gram622_left_eq : splitChild? row12112Orientation.signs box12112_12_gram622_run0 0 0 3 6 (158213729252115) false = box12112_12_gram622_left := by decide +kernel

private def box12112_12_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram622_run0 0 0 3 6 (158213729252115) true).map Grid.toRows)
private def box12112_12_gram622_right : Option (Grid 12) := box12112_12_gram622_rightRows.map Grid.ofRows
private theorem box12112_12_gram622_right_eq : splitChild? row12112Orientation.signs box12112_12_gram622_run0 0 0 3 6 (158213729252115) true = box12112_12_gram622_right := by decide +kernel

private def box12112_12_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram622_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296b1a4b172a142b43240314321849064804230b3874296b873b263b36240314321849064804230b2638453403143214230b3879071403143214210b873916290624391403161826082b36293629162439192718231723170318621b120a1947183b2637263b06370636082b3629362916281628062865265326132603292718231))).map Grid.toRows)
private def box12112_12_gram623_run0 : Option (Grid 12) := box12112_12_gram623_run0Rows.map Grid.ofRows
private theorem box12112_12_gram623_run0_eq : (box12112_12_gram622_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296b1a4b172a142b43240314321849064804230b3874296b873b263b36240314321849064804230b2638453403143214230b3879071403143214210b873916290624391403161826082b36293629162439192718231723170318621b120a1947183b2637263b06370636082b3629362916281628062865265326132603292718231)) = box12112_12_gram623_run0 := by decide +kernel

private def box12112_12_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram623_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296b1a4b172a142b43240314321849064804230b3874296b873b263b36240314321849064804230b2638453403143214230b3879071403143214210b87391629062))).map Grid.toRows)
private def box12112_12_gram623_run32 : Option (Grid 12) := box12112_12_gram623_run32Rows.map Grid.ofRows
private theorem box12112_12_gram623_run32_eq : (box12112_12_gram623_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296b1a4b172a142b43240314321849064804230b3874296b873b263b36240314321849064804230b2638453403143214230b3879071403143214210b87391629062)) = box12112_12_gram623_run32 := by decide +kernel

private def box12112_12_gram623_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram623_run32.bind (run row12112Orientation.signs 17 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296))).map Grid.toRows)
private def box12112_12_gram623_run64 : Option (Grid 12) := box12112_12_gram623_run64Rows.map Grid.ofRows
private theorem box12112_12_gram623_run64_eq : (box12112_12_gram623_run32.bind (run row12112Orientation.signs 17 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296)) = box12112_12_gram623_run64 := by decide +kernel

private theorem box12112_12_gram623_run : box12112_12_gram622_left.bind (run row12112Orientation.signs 81 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296b1a4b172a142b43240314321849064804230b3874296b873b263b36240314321849064804230b2638453403143214230b3879071403143214210b873916290624391403161826082b36293629162439192718231723170318621b120a1947183b2637263b06370636082b3629362916281628062865265326132603292718231) = box12112_12_gram623_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296b1a4b172a142b43240314321849064804230b3874296b873b263b36240314321849064804230b2638453403143214230b3879071403143214210b873916290624391403161826082b36293629162439192718231723170318621b120a1947183b2637263b06370636082b3629362916281628062865265326132603292718231 box12112_12_gram623_run0_eq (run_from_eq row12112Orientation.signs 32 17 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296b1a4b172a142b43240314321849064804230b3874296b873b263b36240314321849064804230b2638453403143214230b3879071403143214210b87391629062 box12112_12_gram623_run32_eq (box12112_12_gram623_run64_eq))

def box12112_12_gram623 : Tree 12 := .close 81 0xb172b142b241b42142304296b1a4b172a142b432b261403164214321648042304296b1a4b172a142b43240314321849064804230b3874296b873b263b36240314321849064804230b2638453403143214230b3879071403143214210b873916290624391403161826082b36293629162439192718231723170318621b120a1947183b2637263b06370636082b3629362916281628062865265326132603292718231
private theorem box12112_12_gram623_checked : box12112_12_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram622_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram623_run (by decide +kernel)

private def box12112_12_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram622_right.bind (run row12112Orientation.signs 5 0x86206083867380626032))).map Grid.toRows)
private def box12112_12_gram624_run0 : Option (Grid 12) := box12112_12_gram624_run0Rows.map Grid.ofRows
private theorem box12112_12_gram624_run0_eq : (box12112_12_gram622_right.bind (run row12112Orientation.signs 5 0x86206083867380626032)) = box12112_12_gram624_run0 := by decide +kernel

private theorem box12112_12_gram624_run : box12112_12_gram622_right.bind (run row12112Orientation.signs 5 0x86206083867380626032) = box12112_12_gram624_run0 :=
  box12112_12_gram624_run0_eq

def box12112_12_gram624 : Tree 12 := .close 5 0x86206083867380626032
private theorem box12112_12_gram624_checked : box12112_12_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram622_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram624_run (by decide +kernel)

def box12112_12_gram622 : Tree 12 := .split 29 0x72836582816282318673816282317621213032107283613282312130321086738162763261322130612032107283867321303210425372302130 3 6 (158213729252115) box12112_12_gram623 box12112_12_gram624
private theorem box12112_12_gram622_checked : box12112_12_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram612_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram622_run box12112_12_gram622_left_eq box12112_12_gram622_right_eq box12112_12_gram623_checked box12112_12_gram624_checked

def box12112_12_gram612 : Tree 12 := .split 0 0x0 2 3 (85651997337152) box12112_12_gram613 box12112_12_gram622
private theorem box12112_12_gram612_checked : box12112_12_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram592_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram612_run box12112_12_gram612_left_eq box12112_12_gram612_right_eq box12112_12_gram613_checked box12112_12_gram622_checked

def box12112_12_gram592 : Tree 12 := .split 0 0x0 2 8 (-113126662309777) box12112_12_gram593 box12112_12_gram612
theorem box12112_12_gram592_checked : box12112_12_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram592_run box12112_12_gram592_left_eq box12112_12_gram592_right_eq box12112_12_gram593_checked box12112_12_gram612_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
