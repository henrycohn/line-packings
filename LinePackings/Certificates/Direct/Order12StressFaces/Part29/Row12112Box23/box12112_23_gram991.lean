module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_23_gram991_run : box12112_23_gram990_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram990_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram990_left

private def box12112_23_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram990_left 0 0 2 3 (77789572959643) false).map Grid.toRows)
private def box12112_23_gram991_left : Option (Grid 12) := box12112_23_gram991_leftRows.map Grid.ofRows
private theorem box12112_23_gram991_left_eq : splitChild? row12112Orientation.signs box12112_23_gram990_left 0 0 2 3 (77789572959643) false = box12112_23_gram991_left := by decide +kernel

private def box12112_23_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram990_left 0 0 2 3 (77789572959643) true).map Grid.toRows)
private def box12112_23_gram991_right : Option (Grid 12) := box12112_23_gram991_rightRows.map Grid.ofRows
private theorem box12112_23_gram991_right_eq : splitChild? row12112Orientation.signs box12112_23_gram990_left 0 0 2 3 (77789572959643) true = box12112_23_gram991_right := by decide +kernel

private theorem box12112_23_gram992_run : box12112_23_gram991_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram991_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram991_left

private def box12112_23_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram991_left 0 0 3 6 (160876408654127) false).map Grid.toRows)
private def box12112_23_gram992_left : Option (Grid 12) := box12112_23_gram992_leftRows.map Grid.ofRows
private theorem box12112_23_gram992_left_eq : splitChild? row12112Orientation.signs box12112_23_gram991_left 0 0 3 6 (160876408654127) false = box12112_23_gram992_left := by decide +kernel

private def box12112_23_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram991_left 0 0 3 6 (160876408654127) true).map Grid.toRows)
private def box12112_23_gram992_right : Option (Grid 12) := box12112_23_gram992_rightRows.map Grid.ofRows
private theorem box12112_23_gram992_right_eq : splitChild? row12112Orientation.signs box12112_23_gram991_left 0 0 3 6 (160876408654127) true = box12112_23_gram992_right := by decide +kernel

private def box12112_23_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram992_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263))).map Grid.toRows)
private def box12112_23_gram993_run0 : Option (Grid 12) := box12112_23_gram993_run0Rows.map Grid.ofRows
private theorem box12112_23_gram993_run0_eq : (box12112_23_gram992_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263)) = box12112_23_gram993_run0 := by decide +kernel

private def box12112_23_gram993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram993_run0.bind (run row12112Orientation.signs 13 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_23_gram993_run32 : Option (Grid 12) := box12112_23_gram993_run32Rows.map Grid.ofRows
private theorem box12112_23_gram993_run32_eq : (box12112_23_gram993_run0.bind (run row12112Orientation.signs 13 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873)) = box12112_23_gram993_run32 := by decide +kernel

private theorem box12112_23_gram993_run : box12112_23_gram992_left.bind (run row12112Orientation.signs 45 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263) = box12112_23_gram993_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263 box12112_23_gram993_run0_eq (box12112_23_gram993_run32_eq)

private def box12112_23_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram993_run32 0 0 2 8 (-162676291391896) false).map Grid.toRows)
private def box12112_23_gram993_left : Option (Grid 12) := box12112_23_gram993_leftRows.map Grid.ofRows
private theorem box12112_23_gram993_left_eq : splitChild? row12112Orientation.signs box12112_23_gram993_run32 0 0 2 8 (-162676291391896) false = box12112_23_gram993_left := by decide +kernel

private def box12112_23_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram993_run32 0 0 2 8 (-162676291391896) true).map Grid.toRows)
private def box12112_23_gram993_right : Option (Grid 12) := box12112_23_gram993_rightRows.map Grid.ofRows
private theorem box12112_23_gram993_right_eq : splitChild? row12112Orientation.signs box12112_23_gram993_run32 0 0 2 8 (-162676291391896) true = box12112_23_gram993_right := by decide +kernel

private def box12112_23_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram993_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280))).map Grid.toRows)
private def box12112_23_gram994_run0 : Option (Grid 12) := box12112_23_gram994_run0Rows.map Grid.ofRows
private theorem box12112_23_gram994_run0_eq : (box12112_23_gram993_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280)) = box12112_23_gram994_run0 := by decide +kernel

private theorem box12112_23_gram994_run : box12112_23_gram993_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280) = box12112_23_gram994_run0 :=
  box12112_23_gram994_run0_eq

def box12112_23_gram994 : Tree 12 := .close 6 0x803232b6b387b873b3623280
private theorem box12112_23_gram994_checked : box12112_23_gram994.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram993_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram994_run (by decide +kernel)

private def box12112_23_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram993_right.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_23_gram995_run0 : Option (Grid 12) := box12112_23_gram995_run0Rows.map Grid.ofRows
private theorem box12112_23_gram995_run0_eq : (box12112_23_gram993_right.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_23_gram995_run0 := by decide +kernel

private theorem box12112_23_gram995_run : box12112_23_gram993_right.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_23_gram995_run0 :=
  box12112_23_gram995_run0_eq

private def box12112_23_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram995_run0 0 0 3 6 (137204055970337) false).map Grid.toRows)
private def box12112_23_gram995_left : Option (Grid 12) := box12112_23_gram995_leftRows.map Grid.ofRows
private theorem box12112_23_gram995_left_eq : splitChild? row12112Orientation.signs box12112_23_gram995_run0 0 0 3 6 (137204055970337) false = box12112_23_gram995_left := by decide +kernel

private def box12112_23_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram995_run0 0 0 3 6 (137204055970337) true).map Grid.toRows)
private def box12112_23_gram995_right : Option (Grid 12) := box12112_23_gram995_rightRows.map Grid.ofRows
private theorem box12112_23_gram995_right_eq : splitChild? row12112Orientation.signs box12112_23_gram995_run0 0 0 3 6 (137204055970337) true = box12112_23_gram995_right := by decide +kernel

private def box12112_23_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram995_left.bind (run row12112Orientation.signs 32 0x53b8b38732b676b3b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b3875186b8738673b2638163b063b36251627632653261322130b38732b67285b8737563b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130))).map Grid.toRows)
private def box12112_23_gram996_run0 : Option (Grid 12) := box12112_23_gram996_run0Rows.map Grid.ofRows
private theorem box12112_23_gram996_run0_eq : (box12112_23_gram995_left.bind (run row12112Orientation.signs 32 0x53b8b38732b676b3b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b3875186b8738673b2638163b063b36251627632653261322130b38732b67285b8737563b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130)) = box12112_23_gram996_run0 := by decide +kernel

private def box12112_23_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram996_run0.bind (run row12112Orientation.signs 32 0x53b8b38732b676b3b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b3875186b8738673b2638163b063))).map Grid.toRows)
private def box12112_23_gram996_run32 : Option (Grid 12) := box12112_23_gram996_run32Rows.map Grid.ofRows
private theorem box12112_23_gram996_run32_eq : (box12112_23_gram996_run0.bind (run row12112Orientation.signs 32 0x53b8b38732b676b3b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b3875186b8738673b2638163b063)) = box12112_23_gram996_run32 := by decide +kernel

private def box12112_23_gram996_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram996_run32.bind (run row12112Orientation.signs 10 0x53b8b38732b676b3b873b263b362b532b38732b6))).map Grid.toRows)
private def box12112_23_gram996_run64 : Option (Grid 12) := box12112_23_gram996_run64Rows.map Grid.ofRows
private theorem box12112_23_gram996_run64_eq : (box12112_23_gram996_run32.bind (run row12112Orientation.signs 10 0x53b8b38732b676b3b873b263b362b532b38732b6)) = box12112_23_gram996_run64 := by decide +kernel

private theorem box12112_23_gram996_run : box12112_23_gram995_left.bind (run row12112Orientation.signs 74 0x53b8b38732b676b3b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b3875186b8738673b2638163b063b36251627632653261322130b38732b67285b8737563b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130) = box12112_23_gram996_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x53b8b38732b676b3b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b3875186b8738673b2638163b063b36251627632653261322130b38732b67285b8737563b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130 box12112_23_gram996_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x53b8b38732b676b3b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b3875186b8738673b2638163b063 box12112_23_gram996_run32_eq (box12112_23_gram996_run64_eq))

private def box12112_23_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram996_run64 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram996_left : Option (Grid 12) := box12112_23_gram996_leftRows.map Grid.ofRows
private theorem box12112_23_gram996_left_eq : splitChild? row12112Orientation.signs box12112_23_gram996_run64 0 0 2 8 (-139903880076991) false = box12112_23_gram996_left := by decide +kernel

private def box12112_23_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram996_run64 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram996_right : Option (Grid 12) := box12112_23_gram996_rightRows.map Grid.ofRows
private theorem box12112_23_gram996_right_eq : splitChild? row12112Orientation.signs box12112_23_gram996_run64 0 0 2 8 (-139903880076991) true = box12112_23_gram996_right := by decide +kernel

private def box12112_23_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram996_left.bind (run row12112Orientation.signs 32 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b873b263b3729172b3628152b53251327521b980213053b832b6728572b37183b8737563b263b372b362b06290628152b532653281325132b0326032213053b832b69286728576b3b87386737563b263b372b3627632b532653253b832b6728576b3b8737563b263b362b5326532))).map Grid.toRows)
private def box12112_23_gram997_run0 : Option (Grid 12) := box12112_23_gram997_run0Rows.map Grid.ofRows
private theorem box12112_23_gram997_run0_eq : (box12112_23_gram996_left.bind (run row12112Orientation.signs 32 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b873b263b3729172b3628152b53251327521b980213053b832b6728572b37183b8737563b263b372b362b06290628152b532653281325132b0326032213053b832b69286728576b3b87386737563b263b372b3627632b532653253b832b6728576b3b8737563b263b362b5326532)) = box12112_23_gram997_run0 := by decide +kernel

private def box12112_23_gram997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram997_run0.bind (run row12112Orientation.signs 32 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b873b263b3729172b3628152b53251327521b980213053b832b6728572b37183b8737563b263b372b362b0629062))).map Grid.toRows)
private def box12112_23_gram997_run32 : Option (Grid 12) := box12112_23_gram997_run32Rows.map Grid.ofRows
private theorem box12112_23_gram997_run32_eq : (box12112_23_gram997_run0.bind (run row12112Orientation.signs 32 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b873b263b3729172b3628152b53251327521b980213053b832b6728572b37183b8737563b263b372b362b0629062)) = box12112_23_gram997_run32 := by decide +kernel

private def box12112_23_gram997_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram997_run32.bind (run row12112Orientation.signs 32 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b5325132))).map Grid.toRows)
private def box12112_23_gram997_run64 : Option (Grid 12) := box12112_23_gram997_run64Rows.map Grid.ofRows
private theorem box12112_23_gram997_run64_eq : (box12112_23_gram997_run32.bind (run row12112Orientation.signs 32 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b5325132)) = box12112_23_gram997_run64 := by decide +kernel

private def box12112_23_gram997_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram997_run64.bind (run row12112Orientation.signs 20 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b432513282317521432121304210))).map Grid.toRows)
private def box12112_23_gram997_run96 : Option (Grid 12) := box12112_23_gram997_run96Rows.map Grid.ofRows
private theorem box12112_23_gram997_run96_eq : (box12112_23_gram997_run64.bind (run row12112Orientation.signs 20 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b432513282317521432121304210)) = box12112_23_gram997_run96 := by decide +kernel

private theorem box12112_23_gram997_run : box12112_23_gram996_left.bind (run row12112Orientation.signs 116 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b873b263b3729172b3628152b53251327521b980213053b832b6728572b37183b8737563b263b372b362b06290628152b532653281325132b0326032213053b832b69286728576b3b87386737563b263b372b3627632b532653253b832b6728576b3b8737563b263b362b5326532) = box12112_23_gram997_run96 :=
  run_from_eq row12112Orientation.signs 32 84 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b873b263b3729172b3628152b53251327521b980213053b832b6728572b37183b8737563b263b372b362b06290628152b532653281325132b0326032213053b832b69286728576b3b87386737563b263b372b3627632b532653253b832b6728576b3b8737563b263b362b5326532 box12112_23_gram997_run0_eq (run_from_eq row12112Orientation.signs 32 52 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b873b263b3729172b3628152b53251327521b980213053b832b6728572b37183b8737563b263b372b362b0629062 box12112_23_gram997_run32_eq (run_from_eq row12112Orientation.signs 32 20 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b5325132 box12112_23_gram997_run64_eq (box12112_23_gram997_run96_eq)))

def box12112_23_gram997 : Tree 12 := .close 116 0xb362b271213032b67285b1a4a1947183b263b3729172a1528152b43251328231752143212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532813240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b873b263b3729172b3628152b53251327521b980213053b832b6728572b37183b8737563b263b372b362b06290628152b532653281325132b0326032213053b832b69286728576b3b87386737563b263b372b3627632b532653253b832b6728576b3b8737563b263b362b5326532
private theorem box12112_23_gram997_checked : box12112_23_gram997.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram996_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram997_run (by decide +kernel)

private def box12112_23_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram996_right.bind (run row12112Orientation.signs 9 0x32b6b273b372b36232b6b263b372728572b3))).map Grid.toRows)
private def box12112_23_gram998_run0 : Option (Grid 12) := box12112_23_gram998_run0Rows.map Grid.ofRows
private theorem box12112_23_gram998_run0_eq : (box12112_23_gram996_right.bind (run row12112Orientation.signs 9 0x32b6b273b372b36232b6b263b372728572b3)) = box12112_23_gram998_run0 := by decide +kernel

private theorem box12112_23_gram998_run : box12112_23_gram996_right.bind (run row12112Orientation.signs 9 0x32b6b273b372b36232b6b263b372728572b3) = box12112_23_gram998_run0 :=
  box12112_23_gram998_run0_eq

def box12112_23_gram998 : Tree 12 := .close 9 0x32b6b273b372b36232b6b263b372728572b3
private theorem box12112_23_gram998_checked : box12112_23_gram998.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram996_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram998_run (by decide +kernel)

def box12112_23_gram996 : Tree 12 := .split 74 0x53b8b38732b676b3b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b3875186b8738673b2638163b063b36251627632653261322130b38732b67285b8737563b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130 2 8 (-139903880076991) box12112_23_gram997 box12112_23_gram998
private theorem box12112_23_gram996_checked : box12112_23_gram996.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram995_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram996_run box12112_23_gram996_left_eq box12112_23_gram996_right_eq box12112_23_gram997_checked box12112_23_gram998_checked

private def box12112_23_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram995_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_23_gram999_run0 : Option (Grid 12) := box12112_23_gram999_run0Rows.map Grid.ofRows
private theorem box12112_23_gram999_run0_eq : (box12112_23_gram995_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_23_gram999_run0 := by decide +kernel

private theorem box12112_23_gram999_run : box12112_23_gram995_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_23_gram999_run0 :=
  box12112_23_gram999_run0_eq

def box12112_23_gram999 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_23_gram999_checked : box12112_23_gram999.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram995_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram999_run (by decide +kernel)

def box12112_23_gram995 : Tree 12 := .split 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b38732b6b873b2636582b362 3 6 (137204055970337) box12112_23_gram996 box12112_23_gram999
private theorem box12112_23_gram995_checked : box12112_23_gram995.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram993_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram995_run box12112_23_gram995_left_eq box12112_23_gram995_right_eq box12112_23_gram996_checked box12112_23_gram999_checked

def box12112_23_gram993 : Tree 12 := .split 45 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263 2 8 (-162676291391896) box12112_23_gram994 box12112_23_gram995
private theorem box12112_23_gram993_checked : box12112_23_gram993.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram992_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram993_run box12112_23_gram993_left_eq box12112_23_gram993_right_eq box12112_23_gram994_checked box12112_23_gram995_checked

private def box12112_23_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram992_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_23_gram1000_run0 : Option (Grid 12) := box12112_23_gram1000_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1000_run0_eq : (box12112_23_gram992_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_23_gram1000_run0 := by decide +kernel

private theorem box12112_23_gram1000_run : box12112_23_gram992_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_23_gram1000_run0 :=
  box12112_23_gram1000_run0_eq

def box12112_23_gram1000 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_23_gram1000_checked : box12112_23_gram1000.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram992_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1000_run (by decide +kernel)

def box12112_23_gram992 : Tree 12 := .split 0 0x0 3 6 (160876408654127) box12112_23_gram993 box12112_23_gram1000
private theorem box12112_23_gram992_checked : box12112_23_gram992.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram991_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram992_run box12112_23_gram992_left_eq box12112_23_gram992_right_eq box12112_23_gram993_checked box12112_23_gram1000_checked

private def box12112_23_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram991_right.bind (run row12112Orientation.signs 18 0x728332106582863221303210823121303210813221306120321021303210425372302130))).map Grid.toRows)
private def box12112_23_gram1001_run0 : Option (Grid 12) := box12112_23_gram1001_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1001_run0_eq : (box12112_23_gram991_right.bind (run row12112Orientation.signs 18 0x728332106582863221303210823121303210813221306120321021303210425372302130)) = box12112_23_gram1001_run0 := by decide +kernel

private theorem box12112_23_gram1001_run : box12112_23_gram991_right.bind (run row12112Orientation.signs 18 0x728332106582863221303210823121303210813221306120321021303210425372302130) = box12112_23_gram1001_run0 :=
  box12112_23_gram1001_run0_eq

private def box12112_23_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1001_run0 0 0 3 6 (160876408654127) false).map Grid.toRows)
private def box12112_23_gram1001_left : Option (Grid 12) := box12112_23_gram1001_leftRows.map Grid.ofRows
private theorem box12112_23_gram1001_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1001_run0 0 0 3 6 (160876408654127) false = box12112_23_gram1001_left := by decide +kernel

private def box12112_23_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1001_run0 0 0 3 6 (160876408654127) true).map Grid.toRows)
private def box12112_23_gram1001_right : Option (Grid 12) := box12112_23_gram1001_rightRows.map Grid.ofRows
private theorem box12112_23_gram1001_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1001_run0 0 0 3 6 (160876408654127) true = box12112_23_gram1001_right := by decide +kernel

private def box12112_23_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1001_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b38795829271b873b36291629271b2636132))).map Grid.toRows)
private def box12112_23_gram1002_run0 : Option (Grid 12) := box12112_23_gram1002_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1002_run0_eq : (box12112_23_gram1001_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b38795829271b873b36291629271b2636132)) = box12112_23_gram1002_run0 := by decide +kernel

private def box12112_23_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1002_run0.bind (run row12112Orientation.signs 8 0xb387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_23_gram1002_run32 : Option (Grid 12) := box12112_23_gram1002_run32Rows.map Grid.ofRows
private theorem box12112_23_gram1002_run32_eq : (box12112_23_gram1002_run0.bind (run row12112Orientation.signs 8 0xb387b873b263b362b387b873b263b362)) = box12112_23_gram1002_run32 := by decide +kernel

private theorem box12112_23_gram1002_run : box12112_23_gram1001_left.bind (run row12112Orientation.signs 40 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b38795829271b873b36291629271b2636132) = box12112_23_gram1002_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b38795829271b873b36291629271b2636132 box12112_23_gram1002_run0_eq (box12112_23_gram1002_run32_eq)

private def box12112_23_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1002_run32 0 0 3 6 (137204055970337) false).map Grid.toRows)
private def box12112_23_gram1002_left : Option (Grid 12) := box12112_23_gram1002_leftRows.map Grid.ofRows
private theorem box12112_23_gram1002_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1002_run32 0 0 3 6 (137204055970337) false = box12112_23_gram1002_left := by decide +kernel

private def box12112_23_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1002_run32 0 0 3 6 (137204055970337) true).map Grid.toRows)
private def box12112_23_gram1002_right : Option (Grid 12) := box12112_23_gram1002_rightRows.map Grid.ofRows
private theorem box12112_23_gram1002_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1002_run32 0 0 3 6 (137204055970337) true = box12112_23_gram1002_right := by decide +kernel

private def box12112_23_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1002_left.bind (run row12112Orientation.signs 11 0x8673762172857563b1207683b0639162516265326132))).map Grid.toRows)
private def box12112_23_gram1003_run0 : Option (Grid 12) := box12112_23_gram1003_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1003_run0_eq : (box12112_23_gram1002_left.bind (run row12112Orientation.signs 11 0x8673762172857563b1207683b0639162516265326132)) = box12112_23_gram1003_run0 := by decide +kernel

private theorem box12112_23_gram1003_run : box12112_23_gram1002_left.bind (run row12112Orientation.signs 11 0x8673762172857563b1207683b0639162516265326132) = box12112_23_gram1003_run0 :=
  box12112_23_gram1003_run0_eq

private def box12112_23_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1003_run0 0 0 2 8 (-134157996564407) false).map Grid.toRows)
private def box12112_23_gram1003_left : Option (Grid 12) := box12112_23_gram1003_leftRows.map Grid.ofRows
private theorem box12112_23_gram1003_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1003_run0 0 0 2 8 (-134157996564407) false = box12112_23_gram1003_left := by decide +kernel

private def box12112_23_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1003_run0 0 0 2 8 (-134157996564407) true).map Grid.toRows)
private def box12112_23_gram1003_right : Option (Grid 12) := box12112_23_gram1003_rightRows.map Grid.ofRows
private theorem box12112_23_gram1003_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1003_run0 0 0 2 8 (-134157996564407) true = box12112_23_gram1003_right := by decide +kernel

private def box12112_23_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1003_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram1004_run0 : Option (Grid 12) := box12112_23_gram1004_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1004_run0_eq : (box12112_23_gram1003_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram1004_run0 := by decide +kernel

private theorem box12112_23_gram1004_run : box12112_23_gram1003_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram1004_run0 :=
  box12112_23_gram1004_run0_eq

def box12112_23_gram1004 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram1004_checked : box12112_23_gram1004.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1003_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1004_run (by decide +kernel)

private def box12112_23_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1003_right.bind (run row12112Orientation.signs 14 0xb2634031b387728543917521b873b362936251325186b26365828132))).map Grid.toRows)
private def box12112_23_gram1005_run0 : Option (Grid 12) := box12112_23_gram1005_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1005_run0_eq : (box12112_23_gram1003_right.bind (run row12112Orientation.signs 14 0xb2634031b387728543917521b873b362936251325186b26365828132)) = box12112_23_gram1005_run0 := by decide +kernel

private theorem box12112_23_gram1005_run : box12112_23_gram1003_right.bind (run row12112Orientation.signs 14 0xb2634031b387728543917521b873b362936251325186b26365828132) = box12112_23_gram1005_run0 :=
  box12112_23_gram1005_run0_eq

private def box12112_23_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1005_run0 0 0 2 3 (92290985727314) false).map Grid.toRows)
private def box12112_23_gram1005_left : Option (Grid 12) := box12112_23_gram1005_leftRows.map Grid.ofRows
private theorem box12112_23_gram1005_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1005_run0 0 0 2 3 (92290985727314) false = box12112_23_gram1005_left := by decide +kernel

private def box12112_23_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1005_run0 0 0 2 3 (92290985727314) true).map Grid.toRows)
private def box12112_23_gram1005_right : Option (Grid 12) := box12112_23_gram1005_rightRows.map Grid.ofRows
private theorem box12112_23_gram1005_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1005_run0 0 0 2 3 (92290985727314) true = box12112_23_gram1005_right := by decide +kernel

private def box12112_23_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1005_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b1726451423054bab263b582b372b362b432b13243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b36293629162613251322130))).map Grid.toRows)
private def box12112_23_gram1006_run0 : Option (Grid 12) := box12112_23_gram1006_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1006_run0_eq : (box12112_23_gram1005_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b1726451423054bab263b582b372b362b432b13243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b36293629162613251322130)) = box12112_23_gram1006_run0 := by decide +kernel

private def box12112_23_gram1006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1006_run0.bind (run row12112Orientation.signs 9 0xb172b14242b1b241b4214296b17264514230))).map Grid.toRows)
private def box12112_23_gram1006_run32 : Option (Grid 12) := box12112_23_gram1006_run32Rows.map Grid.ofRows
private theorem box12112_23_gram1006_run32_eq : (box12112_23_gram1006_run0.bind (run row12112Orientation.signs 9 0xb172b14242b1b241b4214296b17264514230)) = box12112_23_gram1006_run32 := by decide +kernel

private theorem box12112_23_gram1006_run : box12112_23_gram1005_left.bind (run row12112Orientation.signs 41 0xb172b14242b1b241b4214296b1726451423054bab263b582b372b362b432b13243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b36293629162613251322130) = box12112_23_gram1006_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb172b14242b1b241b4214296b1726451423054bab263b582b372b362b432b13243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b36293629162613251322130 box12112_23_gram1006_run0_eq (box12112_23_gram1006_run32_eq)

def box12112_23_gram1006 : Tree 12 := .close 41 0xb172b14242b1b241b4214296b1726451423054bab263b582b372b362b432b13243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b36293629162613251322130
private theorem box12112_23_gram1006_checked : box12112_23_gram1006.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1005_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1006_run (by decide +kernel)

private def box12112_23_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1005_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram1007_run0 : Option (Grid 12) := box12112_23_gram1007_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1007_run0_eq : (box12112_23_gram1005_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram1007_run0 := by decide +kernel

private theorem box12112_23_gram1007_run : box12112_23_gram1005_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram1007_run0 :=
  box12112_23_gram1007_run0_eq

def box12112_23_gram1007 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram1007_checked : box12112_23_gram1007.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1005_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1007_run (by decide +kernel)

def box12112_23_gram1005 : Tree 12 := .split 14 0xb2634031b387728543917521b873b362936251325186b26365828132 2 3 (92290985727314) box12112_23_gram1006 box12112_23_gram1007
private theorem box12112_23_gram1005_checked : box12112_23_gram1005.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1003_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1005_run box12112_23_gram1005_left_eq box12112_23_gram1005_right_eq box12112_23_gram1006_checked box12112_23_gram1007_checked

def box12112_23_gram1003 : Tree 12 := .split 11 0x8673762172857563b1207683b0639162516265326132 2 8 (-134157996564407) box12112_23_gram1004 box12112_23_gram1005
private theorem box12112_23_gram1003_checked : box12112_23_gram1003.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1002_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1003_run box12112_23_gram1003_left_eq box12112_23_gram1003_right_eq box12112_23_gram1004_checked box12112_23_gram1005_checked

private def box12112_23_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1002_right.bind (run row12112Orientation.signs 22 0x628332b6b387b873b362b387b286b8738673b36282317621b387728575939583b873b2638163b36293626132))).map Grid.toRows)
private def box12112_23_gram1008_run0 : Option (Grid 12) := box12112_23_gram1008_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1008_run0_eq : (box12112_23_gram1002_right.bind (run row12112Orientation.signs 22 0x628332b6b387b873b362b387b286b8738673b36282317621b387728575939583b873b2638163b36293626132)) = box12112_23_gram1008_run0 := by decide +kernel

private theorem box12112_23_gram1008_run : box12112_23_gram1002_right.bind (run row12112Orientation.signs 22 0x628332b6b387b873b362b387b286b8738673b36282317621b387728575939583b873b2638163b36293626132) = box12112_23_gram1008_run0 :=
  box12112_23_gram1008_run0_eq

def box12112_23_gram1008 : Tree 12 := .close 22 0x628332b6b387b873b362b387b286b8738673b36282317621b387728575939583b873b2638163b36293626132
private theorem box12112_23_gram1008_checked : box12112_23_gram1008.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1002_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1008_run (by decide +kernel)

def box12112_23_gram1002 : Tree 12 := .split 40 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b38795829271b873b36291629271b2636132 3 6 (137204055970337) box12112_23_gram1003 box12112_23_gram1008
private theorem box12112_23_gram1002_checked : box12112_23_gram1002.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1001_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1002_run box12112_23_gram1002_left_eq box12112_23_gram1002_right_eq box12112_23_gram1003_checked box12112_23_gram1008_checked

private def box12112_23_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1001_right.bind (run row12112Orientation.signs 1 0x6283))).map Grid.toRows)
private def box12112_23_gram1009_run0 : Option (Grid 12) := box12112_23_gram1009_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1009_run0_eq : (box12112_23_gram1001_right.bind (run row12112Orientation.signs 1 0x6283)) = box12112_23_gram1009_run0 := by decide +kernel

private theorem box12112_23_gram1009_run : box12112_23_gram1001_right.bind (run row12112Orientation.signs 1 0x6283) = box12112_23_gram1009_run0 :=
  box12112_23_gram1009_run0_eq

def box12112_23_gram1009 : Tree 12 := .close 1 0x6283
private theorem box12112_23_gram1009_checked : box12112_23_gram1009.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1001_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1009_run (by decide +kernel)

def box12112_23_gram1001 : Tree 12 := .split 18 0x728332106582863221303210823121303210813221306120321021303210425372302130 3 6 (160876408654127) box12112_23_gram1002 box12112_23_gram1009
private theorem box12112_23_gram1001_checked : box12112_23_gram1001.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram991_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1001_run box12112_23_gram1001_left_eq box12112_23_gram1001_right_eq box12112_23_gram1002_checked box12112_23_gram1009_checked

def box12112_23_gram991 : Tree 12 := .split 0 0x0 2 3 (77789572959643) box12112_23_gram992 box12112_23_gram1001
theorem box12112_23_gram991_checked : box12112_23_gram991.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram990_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram991_run box12112_23_gram991_left_eq box12112_23_gram991_right_eq box12112_23_gram992_checked box12112_23_gram1001_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
