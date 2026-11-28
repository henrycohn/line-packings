module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_21_gram911_run : box12112_21_gram910_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram910_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram910_left

private def box12112_21_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram910_left 0 0 2 3 (77789176948210) false).map Grid.toRows)
private def box12112_21_gram911_left : Option (Grid 12) := box12112_21_gram911_leftRows.map Grid.ofRows
private theorem box12112_21_gram911_left_eq : splitChild? row12112Orientation.signs box12112_21_gram910_left 0 0 2 3 (77789176948210) false = box12112_21_gram911_left := by decide +kernel

private def box12112_21_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram910_left 0 0 2 3 (77789176948210) true).map Grid.toRows)
private def box12112_21_gram911_right : Option (Grid 12) := box12112_21_gram911_rightRows.map Grid.ofRows
private theorem box12112_21_gram911_right_eq : splitChild? row12112Orientation.signs box12112_21_gram910_left 0 0 2 3 (77789176948210) true = box12112_21_gram911_right := by decide +kernel

private theorem box12112_21_gram912_run : box12112_21_gram911_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram911_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram911_left

private def box12112_21_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram911_left 0 0 3 6 (160389876897558) false).map Grid.toRows)
private def box12112_21_gram912_left : Option (Grid 12) := box12112_21_gram912_leftRows.map Grid.ofRows
private theorem box12112_21_gram912_left_eq : splitChild? row12112Orientation.signs box12112_21_gram911_left 0 0 3 6 (160389876897558) false = box12112_21_gram912_left := by decide +kernel

private def box12112_21_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram911_left 0 0 3 6 (160389876897558) true).map Grid.toRows)
private def box12112_21_gram912_right : Option (Grid 12) := box12112_21_gram912_rightRows.map Grid.ofRows
private theorem box12112_21_gram912_right_eq : splitChild? row12112Orientation.signs box12112_21_gram911_left 0 0 3 6 (160389876897558) true = box12112_21_gram912_right := by decide +kernel

private def box12112_21_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram912_left.bind (run row12112Orientation.signs 30 0xb263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263))).map Grid.toRows)
private def box12112_21_gram913_run0 : Option (Grid 12) := box12112_21_gram913_run0Rows.map Grid.ofRows
private theorem box12112_21_gram913_run0_eq : (box12112_21_gram912_left.bind (run row12112Orientation.signs 30 0xb263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263)) = box12112_21_gram913_run0 := by decide +kernel

private theorem box12112_21_gram913_run : box12112_21_gram912_left.bind (run row12112Orientation.signs 30 0xb263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263) = box12112_21_gram913_run0 :=
  box12112_21_gram913_run0_eq

private def box12112_21_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram913_run0 0 0 2 8 (-162126409134171) false).map Grid.toRows)
private def box12112_21_gram913_left : Option (Grid 12) := box12112_21_gram913_leftRows.map Grid.ofRows
private theorem box12112_21_gram913_left_eq : splitChild? row12112Orientation.signs box12112_21_gram913_run0 0 0 2 8 (-162126409134171) false = box12112_21_gram913_left := by decide +kernel

private def box12112_21_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram913_run0 0 0 2 8 (-162126409134171) true).map Grid.toRows)
private def box12112_21_gram913_right : Option (Grid 12) := box12112_21_gram913_rightRows.map Grid.ofRows
private theorem box12112_21_gram913_right_eq : splitChild? row12112Orientation.signs box12112_21_gram913_run0 0 0 2 8 (-162126409134171) true = box12112_21_gram913_right := by decide +kernel

private def box12112_21_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram913_left.bind (run row12112Orientation.signs 11 0x803232b6b387b873b362b3873285b873b263b3623280))).map Grid.toRows)
private def box12112_21_gram914_run0 : Option (Grid 12) := box12112_21_gram914_run0Rows.map Grid.ofRows
private theorem box12112_21_gram914_run0_eq : (box12112_21_gram913_left.bind (run row12112Orientation.signs 11 0x803232b6b387b873b362b3873285b873b263b3623280)) = box12112_21_gram914_run0 := by decide +kernel

private theorem box12112_21_gram914_run : box12112_21_gram913_left.bind (run row12112Orientation.signs 11 0x803232b6b387b873b362b3873285b873b263b3623280) = box12112_21_gram914_run0 :=
  box12112_21_gram914_run0_eq

def box12112_21_gram914 : Tree 12 := .close 11 0x803232b6b387b873b362b3873285b873b263b3623280
private theorem box12112_21_gram914_checked : box12112_21_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram913_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram914_run (by decide +kernel)

private def box12112_21_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram913_right.bind (run row12112Orientation.signs 17 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362b387b8736582))).map Grid.toRows)
private def box12112_21_gram915_run0 : Option (Grid 12) := box12112_21_gram915_run0Rows.map Grid.ofRows
private theorem box12112_21_gram915_run0_eq : (box12112_21_gram913_right.bind (run row12112Orientation.signs 17 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362b387b8736582)) = box12112_21_gram915_run0 := by decide +kernel

private theorem box12112_21_gram915_run : box12112_21_gram913_right.bind (run row12112Orientation.signs 17 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362b387b8736582) = box12112_21_gram915_run0 :=
  box12112_21_gram915_run0_eq

private def box12112_21_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram915_run0 0 0 3 6 (136658976288950) false).map Grid.toRows)
private def box12112_21_gram915_left : Option (Grid 12) := box12112_21_gram915_leftRows.map Grid.ofRows
private theorem box12112_21_gram915_left_eq : splitChild? row12112Orientation.signs box12112_21_gram915_run0 0 0 3 6 (136658976288950) false = box12112_21_gram915_left := by decide +kernel

private def box12112_21_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram915_run0 0 0 3 6 (136658976288950) true).map Grid.toRows)
private def box12112_21_gram915_right : Option (Grid 12) := box12112_21_gram915_rightRows.map Grid.ofRows
private theorem box12112_21_gram915_right_eq : splitChild? row12112Orientation.signs box12112_21_gram915_run0 0 0 3 6 (136658976288950) true = box12112_21_gram915_right := by decide +kernel

private def box12112_21_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram915_left.bind (run row12112Orientation.signs 32 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b36276326532613221305120b38732b6728572b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b67683b873b263b3626130))).map Grid.toRows)
private def box12112_21_gram916_run0 : Option (Grid 12) := box12112_21_gram916_run0Rows.map Grid.ofRows
private theorem box12112_21_gram916_run0_eq : (box12112_21_gram915_left.bind (run row12112Orientation.signs 32 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b36276326532613221305120b38732b6728572b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b67683b873b263b3626130)) = box12112_21_gram916_run0 := by decide +kernel

private def box12112_21_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram916_run0.bind (run row12112Orientation.signs 32 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b36276326532))).map Grid.toRows)
private def box12112_21_gram916_run32 : Option (Grid 12) := box12112_21_gram916_run32Rows.map Grid.ofRows
private theorem box12112_21_gram916_run32_eq : (box12112_21_gram916_run0.bind (run row12112Orientation.signs 32 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b36276326532)) = box12112_21_gram916_run32 := by decide +kernel

private theorem box12112_21_gram916_run : box12112_21_gram915_left.bind (run row12112Orientation.signs 64 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b36276326532613221305120b38732b6728572b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b67683b873b263b3626130) = box12112_21_gram916_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b36276326532613221305120b38732b6728572b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b67683b873b263b3626130 box12112_21_gram916_run0_eq (box12112_21_gram916_run32_eq)

private def box12112_21_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram916_run32 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram916_left : Option (Grid 12) := box12112_21_gram916_leftRows.map Grid.ofRows
private theorem box12112_21_gram916_left_eq : splitChild? row12112Orientation.signs box12112_21_gram916_run32 0 0 2 8 (-139263774643869) false = box12112_21_gram916_left := by decide +kernel

private def box12112_21_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram916_run32 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram916_right : Option (Grid 12) := box12112_21_gram916_rightRows.map Grid.ofRows
private theorem box12112_21_gram916_right_eq : splitChild? row12112Orientation.signs box12112_21_gram916_run32 0 0 2 8 (-139263774643869) true = box12112_21_gram916_right := by decide +kernel

private def box12112_21_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram916_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532439140317521213053b8a2b832b6a8b5728572b3b5837183b8737563b263b3729172b3628152b5326532813251324391213053b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b8737563b263b362b0629062b5326532b032603292712130))).map Grid.toRows)
private def box12112_21_gram917_run0 : Option (Grid 12) := box12112_21_gram917_run0Rows.map Grid.ofRows
private theorem box12112_21_gram917_run0_eq : (box12112_21_gram916_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532439140317521213053b8a2b832b6a8b5728572b3b5837183b8737563b263b3729172b3628152b5326532813251324391213053b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b8737563b263b362b0629062b5326532b032603292712130)) = box12112_21_gram917_run0 := by decide +kernel

private def box12112_21_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram917_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532439140317521213053b8a2b832b6a8b5728572b3b5837183b8737563b263b3729172b3628152b53265328132513243912130))).map Grid.toRows)
private def box12112_21_gram917_run32 : Option (Grid 12) := box12112_21_gram917_run32Rows.map Grid.ofRows
private theorem box12112_21_gram917_run32_eq : (box12112_21_gram917_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532439140317521213053b8a2b832b6a8b5728572b3b5837183b8737563b263b3729172b3628152b53265328132513243912130)) = box12112_21_gram917_run32 := by decide +kernel

private def box12112_21_gram917_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram917_run32.bind (run row12112Orientation.signs 19 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b583))).map Grid.toRows)
private def box12112_21_gram917_run64 : Option (Grid 12) := box12112_21_gram917_run64Rows.map Grid.ofRows
private theorem box12112_21_gram917_run64_eq : (box12112_21_gram917_run32.bind (run row12112Orientation.signs 19 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b583)) = box12112_21_gram917_run64 := by decide +kernel

private theorem box12112_21_gram917_run : box12112_21_gram916_left.bind (run row12112Orientation.signs 83 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532439140317521213053b8a2b832b6a8b5728572b3b5837183b8737563b263b3729172b3628152b5326532813251324391213053b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b8737563b263b362b0629062b5326532b032603292712130) = box12112_21_gram917_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532439140317521213053b8a2b832b6a8b5728572b3b5837183b8737563b263b3729172b3628152b5326532813251324391213053b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b8737563b263b362b0629062b5326532b032603292712130 box12112_21_gram917_run0_eq (run_from_eq row12112Orientation.signs 32 19 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532439140317521213053b8a2b832b6a8b5728572b3b5837183b8737563b263b3729172b3628152b53265328132513243912130 box12112_21_gram917_run32_eq (box12112_21_gram917_run64_eq))

def box12112_21_gram917 : Tree 12 := .close 83 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b532439140317521213053b8a2b832b6a8b5728572b3b5837183b8737563b263b3729172b3628152b5326532813251324391213053b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b8737563b263b362b0629062b5326532b032603292712130
private theorem box12112_21_gram917_checked : box12112_21_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram916_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram917_run (by decide +kernel)

private def box12112_21_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram916_right.bind (run row12112Orientation.signs 7 0x32b6b273b36232b6b263b3727285))).map Grid.toRows)
private def box12112_21_gram918_run0 : Option (Grid 12) := box12112_21_gram918_run0Rows.map Grid.ofRows
private theorem box12112_21_gram918_run0_eq : (box12112_21_gram916_right.bind (run row12112Orientation.signs 7 0x32b6b273b36232b6b263b3727285)) = box12112_21_gram918_run0 := by decide +kernel

private theorem box12112_21_gram918_run : box12112_21_gram916_right.bind (run row12112Orientation.signs 7 0x32b6b273b36232b6b263b3727285) = box12112_21_gram918_run0 :=
  box12112_21_gram918_run0_eq

def box12112_21_gram918 : Tree 12 := .close 7 0x32b6b273b36232b6b263b3727285
private theorem box12112_21_gram918_checked : box12112_21_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram916_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram918_run (by decide +kernel)

def box12112_21_gram916 : Tree 12 := .split 64 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b36276326532613221305120b38732b6728572b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b67683b873b263b3626130 2 8 (-139263774643869) box12112_21_gram917 box12112_21_gram918
private theorem box12112_21_gram916_checked : box12112_21_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram915_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram916_run box12112_21_gram916_left_eq box12112_21_gram916_right_eq box12112_21_gram917_checked box12112_21_gram918_checked

private def box12112_21_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram915_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_21_gram919_run0 : Option (Grid 12) := box12112_21_gram919_run0Rows.map Grid.ofRows
private theorem box12112_21_gram919_run0_eq : (box12112_21_gram915_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_21_gram919_run0 := by decide +kernel

private theorem box12112_21_gram919_run : box12112_21_gram915_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_21_gram919_run0 :=
  box12112_21_gram919_run0_eq

def box12112_21_gram919 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_21_gram919_checked : box12112_21_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram915_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram919_run (by decide +kernel)

def box12112_21_gram915 : Tree 12 := .split 17 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362b387b8736582 3 6 (136658976288950) box12112_21_gram916 box12112_21_gram919
private theorem box12112_21_gram915_checked : box12112_21_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram913_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram915_run box12112_21_gram915_left_eq box12112_21_gram915_right_eq box12112_21_gram916_checked box12112_21_gram919_checked

def box12112_21_gram913 : Tree 12 := .split 30 0xb263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263 2 8 (-162126409134171) box12112_21_gram914 box12112_21_gram915
private theorem box12112_21_gram913_checked : box12112_21_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram912_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram913_run box12112_21_gram913_left_eq box12112_21_gram913_right_eq box12112_21_gram914_checked box12112_21_gram915_checked

private def box12112_21_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram912_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_21_gram920_run0 : Option (Grid 12) := box12112_21_gram920_run0Rows.map Grid.ofRows
private theorem box12112_21_gram920_run0_eq : (box12112_21_gram912_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_21_gram920_run0 := by decide +kernel

private theorem box12112_21_gram920_run : box12112_21_gram912_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_21_gram920_run0 :=
  box12112_21_gram920_run0_eq

def box12112_21_gram920 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_21_gram920_checked : box12112_21_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram912_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram920_run (by decide +kernel)

def box12112_21_gram912 : Tree 12 := .split 0 0x0 3 6 (160389876897558) box12112_21_gram913 box12112_21_gram920
private theorem box12112_21_gram912_checked : box12112_21_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram911_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram912_run box12112_21_gram912_left_eq box12112_21_gram912_right_eq box12112_21_gram913_checked box12112_21_gram920_checked

private def box12112_21_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram911_right.bind (run row12112Orientation.signs 15 0x823121303210728365828632813282312130321021306120321042532130))).map Grid.toRows)
private def box12112_21_gram921_run0 : Option (Grid 12) := box12112_21_gram921_run0Rows.map Grid.ofRows
private theorem box12112_21_gram921_run0_eq : (box12112_21_gram911_right.bind (run row12112Orientation.signs 15 0x823121303210728365828632813282312130321021306120321042532130)) = box12112_21_gram921_run0 := by decide +kernel

private theorem box12112_21_gram921_run : box12112_21_gram911_right.bind (run row12112Orientation.signs 15 0x823121303210728365828632813282312130321021306120321042532130) = box12112_21_gram921_run0 :=
  box12112_21_gram921_run0_eq

private def box12112_21_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram921_run0 0 0 3 6 (160389876897558) false).map Grid.toRows)
private def box12112_21_gram921_left : Option (Grid 12) := box12112_21_gram921_leftRows.map Grid.ofRows
private theorem box12112_21_gram921_left_eq : splitChild? row12112Orientation.signs box12112_21_gram921_run0 0 0 3 6 (160389876897558) false = box12112_21_gram921_left := by decide +kernel

private def box12112_21_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram921_run0 0 0 3 6 (160389876897558) true).map Grid.toRows)
private def box12112_21_gram921_right : Option (Grid 12) := box12112_21_gram921_rightRows.map Grid.ofRows
private theorem box12112_21_gram921_right_eq : splitChild? row12112Orientation.signs box12112_21_gram921_run0 0 0 3 6 (160389876897558) true = box12112_21_gram921_right := by decide +kernel

private def box12112_21_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram921_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2639271))).map Grid.toRows)
private def box12112_21_gram922_run0 : Option (Grid 12) := box12112_21_gram922_run0Rows.map Grid.ofRows
private theorem box12112_21_gram922_run0_eq : (box12112_21_gram921_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2639271)) = box12112_21_gram922_run0 := by decide +kernel

private theorem box12112_21_gram922_run : box12112_21_gram921_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2639271) = box12112_21_gram922_run0 :=
  box12112_21_gram922_run0_eq

private def box12112_21_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram922_run0 0 0 3 6 (136658976288950) false).map Grid.toRows)
private def box12112_21_gram922_left : Option (Grid 12) := box12112_21_gram922_leftRows.map Grid.ofRows
private theorem box12112_21_gram922_left_eq : splitChild? row12112Orientation.signs box12112_21_gram922_run0 0 0 3 6 (136658976288950) false = box12112_21_gram922_left := by decide +kernel

private def box12112_21_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram922_run0 0 0 3 6 (136658976288950) true).map Grid.toRows)
private def box12112_21_gram922_right : Option (Grid 12) := box12112_21_gram922_rightRows.map Grid.ofRows
private theorem box12112_21_gram922_right_eq : splitChild? row12112Orientation.signs box12112_21_gram922_run0 0 0 3 6 (136658976288950) true = box12112_21_gram922_right := by decide +kernel

private def box12112_21_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram922_left.bind (run row12112Orientation.signs 18 0x7521403151324391518686739362762172857563b1207683b06391625162653261326032))).map Grid.toRows)
private def box12112_21_gram923_run0 : Option (Grid 12) := box12112_21_gram923_run0Rows.map Grid.ofRows
private theorem box12112_21_gram923_run0_eq : (box12112_21_gram922_left.bind (run row12112Orientation.signs 18 0x7521403151324391518686739362762172857563b1207683b06391625162653261326032)) = box12112_21_gram923_run0 := by decide +kernel

private theorem box12112_21_gram923_run : box12112_21_gram922_left.bind (run row12112Orientation.signs 18 0x7521403151324391518686739362762172857563b1207683b06391625162653261326032) = box12112_21_gram923_run0 :=
  box12112_21_gram923_run0_eq

private def box12112_21_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram923_run0 0 0 2 8 (-133964077045806) false).map Grid.toRows)
private def box12112_21_gram923_left : Option (Grid 12) := box12112_21_gram923_leftRows.map Grid.ofRows
private theorem box12112_21_gram923_left_eq : splitChild? row12112Orientation.signs box12112_21_gram923_run0 0 0 2 8 (-133964077045806) false = box12112_21_gram923_left := by decide +kernel

private def box12112_21_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram923_run0 0 0 2 8 (-133964077045806) true).map Grid.toRows)
private def box12112_21_gram923_right : Option (Grid 12) := box12112_21_gram923_rightRows.map Grid.ofRows
private theorem box12112_21_gram923_right_eq : splitChild? row12112Orientation.signs box12112_21_gram923_run0 0 0 2 8 (-133964077045806) true = box12112_21_gram923_right := by decide +kernel

private def box12112_21_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram923_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram924_run0 : Option (Grid 12) := box12112_21_gram924_run0Rows.map Grid.ofRows
private theorem box12112_21_gram924_run0_eq : (box12112_21_gram923_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram924_run0 := by decide +kernel

private theorem box12112_21_gram924_run : box12112_21_gram923_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram924_run0 :=
  box12112_21_gram924_run0_eq

def box12112_21_gram924 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram924_checked : box12112_21_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram923_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram924_run (by decide +kernel)

private def box12112_21_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram923_right.bind (run row12112Orientation.signs 16 0xb263b362b387b873b263b387b873b362b387b873b263b362b3877285b873b263))).map Grid.toRows)
private def box12112_21_gram925_run0 : Option (Grid 12) := box12112_21_gram925_run0Rows.map Grid.ofRows
private theorem box12112_21_gram925_run0_eq : (box12112_21_gram923_right.bind (run row12112Orientation.signs 16 0xb263b362b387b873b263b387b873b362b387b873b263b362b3877285b873b263)) = box12112_21_gram925_run0 := by decide +kernel

private theorem box12112_21_gram925_run : box12112_21_gram923_right.bind (run row12112Orientation.signs 16 0xb263b362b387b873b263b387b873b362b387b873b263b362b3877285b873b263) = box12112_21_gram925_run0 :=
  box12112_21_gram925_run0_eq

private def box12112_21_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram925_run0 0 0 2 3 (91794181762211) false).map Grid.toRows)
private def box12112_21_gram925_left : Option (Grid 12) := box12112_21_gram925_leftRows.map Grid.ofRows
private theorem box12112_21_gram925_left_eq : splitChild? row12112Orientation.signs box12112_21_gram925_run0 0 0 2 3 (91794181762211) false = box12112_21_gram925_left := by decide +kernel

private def box12112_21_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram925_run0 0 0 2 3 (91794181762211) true).map Grid.toRows)
private def box12112_21_gram925_right : Option (Grid 12) := box12112_21_gram925_rightRows.map Grid.ofRows
private theorem box12112_21_gram925_right_eq : splitChild? row12112Orientation.signs box12112_21_gram925_run0 0 0 2 3 (91794181762211) true = box12112_21_gram925_right := by decide +kernel

private def box12112_21_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram925_left.bind (run row12112Orientation.signs 32 0xb1a4a194a9549583b172a14242b1b421b480423054baa2b893b6a8b5b873b2638453b582b372b172b362b432b132b0324031432184b04230421072b3b873b263b063b372b3624031432172b3b263b372b36243914210b2637263b372b36293629162b062613260322130))).map Grid.toRows)
private def box12112_21_gram926_run0 : Option (Grid 12) := box12112_21_gram926_run0Rows.map Grid.ofRows
private theorem box12112_21_gram926_run0_eq : (box12112_21_gram925_left.bind (run row12112Orientation.signs 32 0xb1a4a194a9549583b172a14242b1b421b480423054baa2b893b6a8b5b873b2638453b582b372b172b362b432b132b0324031432184b04230421072b3b873b263b063b372b3624031432172b3b263b372b36243914210b2637263b372b36293629162b062613260322130)) = box12112_21_gram926_run0 := by decide +kernel

private def box12112_21_gram926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram926_run0.bind (run row12112Orientation.signs 21 0xb1a4a194a9549583b172a14242b1b421b480423054baa2b893b6a8b5b873b2638453b582b372b172b362))).map Grid.toRows)
private def box12112_21_gram926_run32 : Option (Grid 12) := box12112_21_gram926_run32Rows.map Grid.ofRows
private theorem box12112_21_gram926_run32_eq : (box12112_21_gram926_run0.bind (run row12112Orientation.signs 21 0xb1a4a194a9549583b172a14242b1b421b480423054baa2b893b6a8b5b873b2638453b582b372b172b362)) = box12112_21_gram926_run32 := by decide +kernel

private theorem box12112_21_gram926_run : box12112_21_gram925_left.bind (run row12112Orientation.signs 53 0xb1a4a194a9549583b172a14242b1b421b480423054baa2b893b6a8b5b873b2638453b582b372b172b362b432b132b0324031432184b04230421072b3b873b263b063b372b3624031432172b3b263b372b36243914210b2637263b372b36293629162b062613260322130) = box12112_21_gram926_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a4a194a9549583b172a14242b1b421b480423054baa2b893b6a8b5b873b2638453b582b372b172b362b432b132b0324031432184b04230421072b3b873b263b063b372b3624031432172b3b263b372b36243914210b2637263b372b36293629162b062613260322130 box12112_21_gram926_run0_eq (box12112_21_gram926_run32_eq)

def box12112_21_gram926 : Tree 12 := .close 53 0xb1a4a194a9549583b172a14242b1b421b480423054baa2b893b6a8b5b873b2638453b582b372b172b362b432b132b0324031432184b04230421072b3b873b263b063b372b3624031432172b3b263b372b36243914210b2637263b372b36293629162b062613260322130
private theorem box12112_21_gram926_checked : box12112_21_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram925_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram926_run (by decide +kernel)

private def box12112_21_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram925_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram927_run0 : Option (Grid 12) := box12112_21_gram927_run0Rows.map Grid.ofRows
private theorem box12112_21_gram927_run0_eq : (box12112_21_gram925_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram927_run0 := by decide +kernel

private theorem box12112_21_gram927_run : box12112_21_gram925_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram927_run0 :=
  box12112_21_gram927_run0_eq

def box12112_21_gram927 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram927_checked : box12112_21_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram925_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram927_run (by decide +kernel)

def box12112_21_gram925 : Tree 12 := .split 16 0xb263b362b387b873b263b387b873b362b387b873b263b362b3877285b873b263 2 3 (91794181762211) box12112_21_gram926 box12112_21_gram927
private theorem box12112_21_gram925_checked : box12112_21_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram923_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram925_run box12112_21_gram925_left_eq box12112_21_gram925_right_eq box12112_21_gram926_checked box12112_21_gram927_checked

def box12112_21_gram923 : Tree 12 := .split 18 0x7521403151324391518686739362762172857563b1207683b06391625162653261326032 2 8 (-133964077045806) box12112_21_gram924 box12112_21_gram925
private theorem box12112_21_gram923_checked : box12112_21_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram922_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram923_run box12112_21_gram923_left_eq box12112_21_gram923_right_eq box12112_21_gram924_checked box12112_21_gram925_checked

private def box12112_21_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram922_right.bind (run row12112Orientation.signs 29 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b3627621b387728575937683b873b263b362936265326132))).map Grid.toRows)
private def box12112_21_gram928_run0 : Option (Grid 12) := box12112_21_gram928_run0Rows.map Grid.ofRows
private theorem box12112_21_gram928_run0_eq : (box12112_21_gram922_right.bind (run row12112Orientation.signs 29 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b3627621b387728575937683b873b263b362936265326132)) = box12112_21_gram928_run0 := by decide +kernel

private theorem box12112_21_gram928_run : box12112_21_gram922_right.bind (run row12112Orientation.signs 29 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b3627621b387728575937683b873b263b362936265326132) = box12112_21_gram928_run0 :=
  box12112_21_gram928_run0_eq

def box12112_21_gram928 : Tree 12 := .close 29 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b3627621b387728575937683b873b263b362936265326132
private theorem box12112_21_gram928_checked : box12112_21_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram922_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram928_run (by decide +kernel)

def box12112_21_gram922 : Tree 12 := .split 5 0xb387b873b362b2639271 3 6 (136658976288950) box12112_21_gram923 box12112_21_gram928
private theorem box12112_21_gram922_checked : box12112_21_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram921_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram922_run box12112_21_gram922_left_eq box12112_21_gram922_right_eq box12112_21_gram923_checked box12112_21_gram928_checked

private def box12112_21_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram921_right.bind (run row12112Orientation.signs 1 0x6283))).map Grid.toRows)
private def box12112_21_gram929_run0 : Option (Grid 12) := box12112_21_gram929_run0Rows.map Grid.ofRows
private theorem box12112_21_gram929_run0_eq : (box12112_21_gram921_right.bind (run row12112Orientation.signs 1 0x6283)) = box12112_21_gram929_run0 := by decide +kernel

private theorem box12112_21_gram929_run : box12112_21_gram921_right.bind (run row12112Orientation.signs 1 0x6283) = box12112_21_gram929_run0 :=
  box12112_21_gram929_run0_eq

def box12112_21_gram929 : Tree 12 := .close 1 0x6283
private theorem box12112_21_gram929_checked : box12112_21_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram921_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram929_run (by decide +kernel)

def box12112_21_gram921 : Tree 12 := .split 15 0x823121303210728365828632813282312130321021306120321042532130 3 6 (160389876897558) box12112_21_gram922 box12112_21_gram929
private theorem box12112_21_gram921_checked : box12112_21_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram911_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram921_run box12112_21_gram921_left_eq box12112_21_gram921_right_eq box12112_21_gram922_checked box12112_21_gram929_checked

def box12112_21_gram911 : Tree 12 := .split 0 0x0 2 3 (77789176948210) box12112_21_gram912 box12112_21_gram921
theorem box12112_21_gram911_checked : box12112_21_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram910_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram911_run box12112_21_gram911_left_eq box12112_21_gram911_right_eq box12112_21_gram912_checked box12112_21_gram921_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
