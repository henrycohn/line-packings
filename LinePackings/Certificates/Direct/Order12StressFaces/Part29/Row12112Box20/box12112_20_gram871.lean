module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_20_gram871_run : box12112_20_gram870_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram870_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram870_left

private def box12112_20_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram870_left 0 0 2 3 (77784968516956) false).map Grid.toRows)
private def box12112_20_gram871_left : Option (Grid 12) := box12112_20_gram871_leftRows.map Grid.ofRows
private theorem box12112_20_gram871_left_eq : splitChild? row12112Orientation.signs box12112_20_gram870_left 0 0 2 3 (77784968516956) false = box12112_20_gram871_left := by decide +kernel

private def box12112_20_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram870_left 0 0 2 3 (77784968516956) true).map Grid.toRows)
private def box12112_20_gram871_right : Option (Grid 12) := box12112_20_gram871_rightRows.map Grid.ofRows
private theorem box12112_20_gram871_right_eq : splitChild? row12112Orientation.signs box12112_20_gram870_left 0 0 2 3 (77784968516956) true = box12112_20_gram871_right := by decide +kernel

private theorem box12112_20_gram872_run : box12112_20_gram871_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram871_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram871_left

private def box12112_20_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram871_left 0 0 3 6 (160147013345163) false).map Grid.toRows)
private def box12112_20_gram872_left : Option (Grid 12) := box12112_20_gram872_leftRows.map Grid.ofRows
private theorem box12112_20_gram872_left_eq : splitChild? row12112Orientation.signs box12112_20_gram871_left 0 0 3 6 (160147013345163) false = box12112_20_gram872_left := by decide +kernel

private def box12112_20_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram871_left 0 0 3 6 (160147013345163) true).map Grid.toRows)
private def box12112_20_gram872_right : Option (Grid 12) := box12112_20_gram872_rightRows.map Grid.ofRows
private theorem box12112_20_gram872_right_eq : splitChild? row12112Orientation.signs box12112_20_gram871_left 0 0 3 6 (160147013345163) true = box12112_20_gram872_right := by decide +kernel

private def box12112_20_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram872_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b38732b6b873b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b2636130))).map Grid.toRows)
private def box12112_20_gram873_run0 : Option (Grid 12) := box12112_20_gram873_run0Rows.map Grid.ofRows
private theorem box12112_20_gram873_run0_eq : (box12112_20_gram872_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b38732b6b873b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b2636130)) = box12112_20_gram873_run0 := by decide +kernel

private def box12112_20_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram873_run0.bind (run row12112Orientation.signs 5 0xb38732b6b873b263b387))).map Grid.toRows)
private def box12112_20_gram873_run32 : Option (Grid 12) := box12112_20_gram873_run32Rows.map Grid.ofRows
private theorem box12112_20_gram873_run32_eq : (box12112_20_gram873_run0.bind (run row12112Orientation.signs 5 0xb38732b6b873b263b387)) = box12112_20_gram873_run32 := by decide +kernel

private theorem box12112_20_gram873_run : box12112_20_gram872_left.bind (run row12112Orientation.signs 37 0xb38732b6b873b263b38732b6b873b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b2636130) = box12112_20_gram873_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb38732b6b873b263b38732b6b873b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b2636130 box12112_20_gram873_run0_eq (box12112_20_gram873_run32_eq)

private def box12112_20_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram873_run32 0 0 2 8 (-161851649837043) false).map Grid.toRows)
private def box12112_20_gram873_left : Option (Grid 12) := box12112_20_gram873_leftRows.map Grid.ofRows
private theorem box12112_20_gram873_left_eq : splitChild? row12112Orientation.signs box12112_20_gram873_run32 0 0 2 8 (-161851649837043) false = box12112_20_gram873_left := by decide +kernel

private def box12112_20_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram873_run32 0 0 2 8 (-161851649837043) true).map Grid.toRows)
private def box12112_20_gram873_right : Option (Grid 12) := box12112_20_gram873_rightRows.map Grid.ofRows
private theorem box12112_20_gram873_right_eq : splitChild? row12112Orientation.signs box12112_20_gram873_run32 0 0 2 8 (-161851649837043) true = box12112_20_gram873_right := by decide +kernel

private def box12112_20_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram873_left.bind (run row12112Orientation.signs 12 0x803232b6b387b873b362b38732b63285b873b263b3623280))).map Grid.toRows)
private def box12112_20_gram874_run0 : Option (Grid 12) := box12112_20_gram874_run0Rows.map Grid.ofRows
private theorem box12112_20_gram874_run0_eq : (box12112_20_gram873_left.bind (run row12112Orientation.signs 12 0x803232b6b387b873b362b38732b63285b873b263b3623280)) = box12112_20_gram874_run0 := by decide +kernel

private theorem box12112_20_gram874_run : box12112_20_gram873_left.bind (run row12112Orientation.signs 12 0x803232b6b387b873b362b38732b63285b873b263b3623280) = box12112_20_gram874_run0 :=
  box12112_20_gram874_run0_eq

def box12112_20_gram874 : Tree 12 := .close 12 0x803232b6b387b873b362b38732b63285b873b263b3623280
private theorem box12112_20_gram874_checked : box12112_20_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram873_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram874_run (by decide +kernel)

private def box12112_20_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram873_right.bind (run row12112Orientation.signs 8 0xb387b873b263b36232b6b2636582b362))).map Grid.toRows)
private def box12112_20_gram875_run0 : Option (Grid 12) := box12112_20_gram875_run0Rows.map Grid.ofRows
private theorem box12112_20_gram875_run0_eq : (box12112_20_gram873_right.bind (run row12112Orientation.signs 8 0xb387b873b263b36232b6b2636582b362)) = box12112_20_gram875_run0 := by decide +kernel

private theorem box12112_20_gram875_run : box12112_20_gram873_right.bind (run row12112Orientation.signs 8 0xb387b873b263b36232b6b2636582b362) = box12112_20_gram875_run0 :=
  box12112_20_gram875_run0_eq

private def box12112_20_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram875_run0 0 0 3 6 (136387039937091) false).map Grid.toRows)
private def box12112_20_gram875_left : Option (Grid 12) := box12112_20_gram875_leftRows.map Grid.ofRows
private theorem box12112_20_gram875_left_eq : splitChild? row12112Orientation.signs box12112_20_gram875_run0 0 0 3 6 (136387039937091) false = box12112_20_gram875_left := by decide +kernel

private def box12112_20_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram875_run0 0 0 3 6 (136387039937091) true).map Grid.toRows)
private def box12112_20_gram875_right : Option (Grid 12) := box12112_20_gram875_rightRows.map Grid.ofRows
private theorem box12112_20_gram875_right_eq : splitChild? row12112Orientation.signs box12112_20_gram875_run0 0 0 3 6 (136387039937091) true = box12112_20_gram875_right := by decide +kernel

private def box12112_20_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram875_left.bind (run row12112Orientation.signs 32 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b372b3b873b563b263b362653253b8b38732b6b873b563b263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b3627632613221305120b38732b67285b8737563b2635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b692867683b873b263b362))).map Grid.toRows)
private def box12112_20_gram876_run0 : Option (Grid 12) := box12112_20_gram876_run0Rows.map Grid.ofRows
private theorem box12112_20_gram876_run0_eq : (box12112_20_gram875_left.bind (run row12112Orientation.signs 32 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b372b3b873b563b263b362653253b8b38732b6b873b563b263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b3627632613221305120b38732b67285b8737563b2635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b692867683b873b263b362)) = box12112_20_gram876_run0 := by decide +kernel

private def box12112_20_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram876_run0.bind (run row12112Orientation.signs 32 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b372b3b873b563b263b362653253b8b38732b6b873b563b263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063))).map Grid.toRows)
private def box12112_20_gram876_run32 : Option (Grid 12) := box12112_20_gram876_run32Rows.map Grid.ofRows
private theorem box12112_20_gram876_run32_eq : (box12112_20_gram876_run0.bind (run row12112Orientation.signs 32 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b372b3b873b563b263b362653253b8b38732b6b873b563b263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063)) = box12112_20_gram876_run32 := by decide +kernel

private def box12112_20_gram876_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram876_run32.bind (run row12112Orientation.signs 32 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b3))).map Grid.toRows)
private def box12112_20_gram876_run64 : Option (Grid 12) := box12112_20_gram876_run64Rows.map Grid.ofRows
private theorem box12112_20_gram876_run64_eq : (box12112_20_gram876_run32.bind (run row12112Orientation.signs 32 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b3)) = box12112_20_gram876_run64 := by decide +kernel

private def box12112_20_gram876_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram876_run64.bind (run row12112Orientation.signs 23 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b563))).map Grid.toRows)
private def box12112_20_gram876_run96 : Option (Grid 12) := box12112_20_gram876_run96Rows.map Grid.ofRows
private theorem box12112_20_gram876_run96_eq : (box12112_20_gram876_run64.bind (run row12112Orientation.signs 23 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b563)) = box12112_20_gram876_run96 := by decide +kernel

private theorem box12112_20_gram876_run : box12112_20_gram875_left.bind (run row12112Orientation.signs 119 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b372b3b873b563b263b362653253b8b38732b6b873b563b263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b3627632613221305120b38732b67285b8737563b2635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b692867683b873b263b362) = box12112_20_gram876_run96 :=
  run_from_eq row12112Orientation.signs 32 87 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b372b3b873b563b263b362653253b8b38732b6b873b563b263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b3627632613221305120b38732b67285b8737563b2635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b692867683b873b263b362 box12112_20_gram876_run0_eq (run_from_eq row12112Orientation.signs 32 55 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b372b3b873b563b263b362653253b8b38732b6b873b563b263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063 box12112_20_gram876_run32_eq (run_from_eq row12112Orientation.signs 32 23 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b3 box12112_20_gram876_run64_eq (box12112_20_gram876_run96_eq)))

private def box12112_20_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram876_run96 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram876_left : Option (Grid 12) := box12112_20_gram876_leftRows.map Grid.ofRows
private theorem box12112_20_gram876_left_eq : splitChild? row12112Orientation.signs box12112_20_gram876_run96 0 0 2 8 (-138943994674911) false = box12112_20_gram876_left := by decide +kernel

private def box12112_20_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram876_run96 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram876_right : Option (Grid 12) := box12112_20_gram876_rightRows.map Grid.ofRows
private theorem box12112_20_gram876_right_eq : splitChild? row12112Orientation.signs box12112_20_gram876_run96 0 0 2 8 (-138943994674911) true = box12112_20_gram876_right := by decide +kernel

private def box12112_20_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram876_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b1325132a94143212130421053b8a2b832b6a8b542a57285a19472b3b5837183b8737563b26376b2b372b362a1528152b5326532813251324391213053b8a2b893b632b6a8b5728572b3b583b8737563b263b372b362b5326532728576b37563b263b372))).map Grid.toRows)
private def box12112_20_gram877_run0 : Option (Grid 12) := box12112_20_gram877_run0Rows.map Grid.ofRows
private theorem box12112_20_gram877_run0_eq : (box12112_20_gram876_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b1325132a94143212130421053b8a2b832b6a8b542a57285a19472b3b5837183b8737563b26376b2b372b362a1528152b5326532813251324391213053b8a2b893b632b6a8b5728572b3b583b8737563b263b372b362b5326532728576b37563b263b372)) = box12112_20_gram877_run0 := by decide +kernel

private def box12112_20_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram877_run0.bind (run row12112Orientation.signs 24 0xb1a4a194b1729172a152b432b1325132a94143212130421053b8a2b832b6a8b542a57285a19472b3b5837183b8737563))).map Grid.toRows)
private def box12112_20_gram877_run32 : Option (Grid 12) := box12112_20_gram877_run32Rows.map Grid.ofRows
private theorem box12112_20_gram877_run32_eq : (box12112_20_gram877_run0.bind (run row12112Orientation.signs 24 0xb1a4a194b1729172a152b432b1325132a94143212130421053b8a2b832b6a8b542a57285a19472b3b5837183b8737563)) = box12112_20_gram877_run32 := by decide +kernel

private theorem box12112_20_gram877_run : box12112_20_gram876_left.bind (run row12112Orientation.signs 56 0xb1a4a194b1729172a152b432b1325132a94143212130421053b8a2b832b6a8b542a57285a19472b3b5837183b8737563b26376b2b372b362a1528152b5326532813251324391213053b8a2b893b632b6a8b5728572b3b583b8737563b263b372b362b5326532728576b37563b263b372) = box12112_20_gram877_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb1a4a194b1729172a152b432b1325132a94143212130421053b8a2b832b6a8b542a57285a19472b3b5837183b8737563b26376b2b372b362a1528152b5326532813251324391213053b8a2b893b632b6a8b5728572b3b583b8737563b263b372b362b5326532728576b37563b263b372 box12112_20_gram877_run0_eq (box12112_20_gram877_run32_eq)

def box12112_20_gram877 : Tree 12 := .close 56 0xb1a4a194b1729172a152b432b1325132a94143212130421053b8a2b832b6a8b542a57285a19472b3b5837183b8737563b26376b2b372b362a1528152b5326532813251324391213053b8a2b893b632b6a8b5728572b3b583b8737563b263b372b362b5326532728576b37563b263b372
private theorem box12112_20_gram877_checked : box12112_20_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram876_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram877_run (by decide +kernel)

private def box12112_20_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram876_right.bind (run row12112Orientation.signs 32 0x21b6b1a4a194b273a972b3629162a152b432b1326132513243919271a76121304210a6b853b8a2b893b632b6a8b542a5a19476b372b3b583b8738673b263a653b37293729172b3627632b532713261324031b980213053b8a2b8a3b732b6a8b5728572b3b583b873b263b372b3629062b532b03260324391927190712130))).map Grid.toRows)
private def box12112_20_gram878_run0 : Option (Grid 12) := box12112_20_gram878_run0Rows.map Grid.ofRows
private theorem box12112_20_gram878_run0_eq : (box12112_20_gram876_right.bind (run row12112Orientation.signs 32 0x21b6b1a4a194b273a972b3629162a152b432b1326132513243919271a76121304210a6b853b8a2b893b632b6a8b542a5a19476b372b3b583b8738673b263a653b37293729172b3627632b532713261324031b980213053b8a2b8a3b732b6a8b5728572b3b583b873b263b372b3629062b532b03260324391927190712130)) = box12112_20_gram878_run0 := by decide +kernel

private def box12112_20_gram878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram878_run0.bind (run row12112Orientation.signs 31 0x21b6b1a4a194b273a972b3629162a152b432b1326132513243919271a76121304210a6b853b8a2b893b632b6a8b542a5a19476b372b3b583b8738673b263))).map Grid.toRows)
private def box12112_20_gram878_run32 : Option (Grid 12) := box12112_20_gram878_run32Rows.map Grid.ofRows
private theorem box12112_20_gram878_run32_eq : (box12112_20_gram878_run0.bind (run row12112Orientation.signs 31 0x21b6b1a4a194b273a972b3629162a152b432b1326132513243919271a76121304210a6b853b8a2b893b632b6a8b542a5a19476b372b3b583b8738673b263)) = box12112_20_gram878_run32 := by decide +kernel

private theorem box12112_20_gram878_run : box12112_20_gram876_right.bind (run row12112Orientation.signs 63 0x21b6b1a4a194b273a972b3629162a152b432b1326132513243919271a76121304210a6b853b8a2b893b632b6a8b542a5a19476b372b3b583b8738673b263a653b37293729172b3627632b532713261324031b980213053b8a2b8a3b732b6a8b5728572b3b583b873b263b372b3629062b532b03260324391927190712130) = box12112_20_gram878_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x21b6b1a4a194b273a972b3629162a152b432b1326132513243919271a76121304210a6b853b8a2b893b632b6a8b542a5a19476b372b3b583b8738673b263a653b37293729172b3627632b532713261324031b980213053b8a2b8a3b732b6a8b5728572b3b583b873b263b372b3629062b532b03260324391927190712130 box12112_20_gram878_run0_eq (box12112_20_gram878_run32_eq)

def box12112_20_gram878 : Tree 12 := .close 63 0x21b6b1a4a194b273a972b3629162a152b432b1326132513243919271a76121304210a6b853b8a2b893b632b6a8b542a5a19476b372b3b583b8738673b263a653b37293729172b3627632b532713261324031b980213053b8a2b8a3b732b6a8b5728572b3b583b873b263b372b3629062b532b03260324391927190712130
private theorem box12112_20_gram878_checked : box12112_20_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram876_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram878_run (by decide +kernel)

def box12112_20_gram876 : Tree 12 := .split 119 0xa7b853b893b632b67285b873b5637563b2637063b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b8b38732b6728576b3b873b5637563b26370639172b362906265326032213053b8b38732b676b372b3b873b563b263b362653253b8b38732b6b873b563b263b3626532b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b063b3627632613221305120b38732b67285b8737563b2635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b692867683b873b263b362 2 8 (-138943994674911) box12112_20_gram877 box12112_20_gram878
private theorem box12112_20_gram876_checked : box12112_20_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram875_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram876_run box12112_20_gram876_left_eq box12112_20_gram876_right_eq box12112_20_gram877_checked box12112_20_gram878_checked

private def box12112_20_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram875_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_20_gram879_run0 : Option (Grid 12) := box12112_20_gram879_run0Rows.map Grid.ofRows
private theorem box12112_20_gram879_run0_eq : (box12112_20_gram875_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_20_gram879_run0 := by decide +kernel

private theorem box12112_20_gram879_run : box12112_20_gram875_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_20_gram879_run0 :=
  box12112_20_gram879_run0_eq

def box12112_20_gram879 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_20_gram879_checked : box12112_20_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram875_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram879_run (by decide +kernel)

def box12112_20_gram875 : Tree 12 := .split 8 0xb387b873b263b36232b6b2636582b362 3 6 (136387039937091) box12112_20_gram876 box12112_20_gram879
private theorem box12112_20_gram875_checked : box12112_20_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram873_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram875_run box12112_20_gram875_left_eq box12112_20_gram875_right_eq box12112_20_gram876_checked box12112_20_gram879_checked

def box12112_20_gram873 : Tree 12 := .split 37 0xb38732b6b873b263b38732b6b873b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b2636130 2 8 (-161851649837043) box12112_20_gram874 box12112_20_gram875
private theorem box12112_20_gram873_checked : box12112_20_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram872_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram873_run box12112_20_gram873_left_eq box12112_20_gram873_right_eq box12112_20_gram874_checked box12112_20_gram875_checked

private def box12112_20_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram872_right.bind (run row12112Orientation.signs 3 0x83b7b3868673))).map Grid.toRows)
private def box12112_20_gram880_run0 : Option (Grid 12) := box12112_20_gram880_run0Rows.map Grid.ofRows
private theorem box12112_20_gram880_run0_eq : (box12112_20_gram872_right.bind (run row12112Orientation.signs 3 0x83b7b3868673)) = box12112_20_gram880_run0 := by decide +kernel

private theorem box12112_20_gram880_run : box12112_20_gram872_right.bind (run row12112Orientation.signs 3 0x83b7b3868673) = box12112_20_gram880_run0 :=
  box12112_20_gram880_run0_eq

def box12112_20_gram880 : Tree 12 := .close 3 0x83b7b3868673
private theorem box12112_20_gram880_checked : box12112_20_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram872_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram880_run (by decide +kernel)

def box12112_20_gram872 : Tree 12 := .split 0 0x0 3 6 (160147013345163) box12112_20_gram873 box12112_20_gram880
private theorem box12112_20_gram872_checked : box12112_20_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram871_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram872_run box12112_20_gram872_left_eq box12112_20_gram872_right_eq box12112_20_gram873_checked box12112_20_gram880_checked

private def box12112_20_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram871_right.bind (run row12112Orientation.signs 18 0x321076212130612032107283658286328132613221303210213032104253823172302130))).map Grid.toRows)
private def box12112_20_gram881_run0 : Option (Grid 12) := box12112_20_gram881_run0Rows.map Grid.ofRows
private theorem box12112_20_gram881_run0_eq : (box12112_20_gram871_right.bind (run row12112Orientation.signs 18 0x321076212130612032107283658286328132613221303210213032104253823172302130)) = box12112_20_gram881_run0 := by decide +kernel

private theorem box12112_20_gram881_run : box12112_20_gram871_right.bind (run row12112Orientation.signs 18 0x321076212130612032107283658286328132613221303210213032104253823172302130) = box12112_20_gram881_run0 :=
  box12112_20_gram881_run0_eq

private def box12112_20_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram881_run0 0 0 3 6 (160147013345163) false).map Grid.toRows)
private def box12112_20_gram881_left : Option (Grid 12) := box12112_20_gram881_leftRows.map Grid.ofRows
private theorem box12112_20_gram881_left_eq : splitChild? row12112Orientation.signs box12112_20_gram881_run0 0 0 3 6 (160147013345163) false = box12112_20_gram881_left := by decide +kernel

private def box12112_20_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram881_run0 0 0 3 6 (160147013345163) true).map Grid.toRows)
private def box12112_20_gram881_right : Option (Grid 12) := box12112_20_gram881_rightRows.map Grid.ofRows
private theorem box12112_20_gram881_right_eq : splitChild? row12112Orientation.signs box12112_20_gram881_run0 0 0 3 6 (160147013345163) true = box12112_20_gram881_right := by decide +kernel

private def box12112_20_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram881_left.bind (run row12112Orientation.signs 8 0xb387b873b387b873b3629271b173b263))).map Grid.toRows)
private def box12112_20_gram882_run0 : Option (Grid 12) := box12112_20_gram882_run0Rows.map Grid.ofRows
private theorem box12112_20_gram882_run0_eq : (box12112_20_gram881_left.bind (run row12112Orientation.signs 8 0xb387b873b387b873b3629271b173b263)) = box12112_20_gram882_run0 := by decide +kernel

private theorem box12112_20_gram882_run : box12112_20_gram881_left.bind (run row12112Orientation.signs 8 0xb387b873b387b873b3629271b173b263) = box12112_20_gram882_run0 :=
  box12112_20_gram882_run0_eq

private def box12112_20_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram882_run0 0 0 3 6 (136387039937091) false).map Grid.toRows)
private def box12112_20_gram882_left : Option (Grid 12) := box12112_20_gram882_leftRows.map Grid.ofRows
private theorem box12112_20_gram882_left_eq : splitChild? row12112Orientation.signs box12112_20_gram882_run0 0 0 3 6 (136387039937091) false = box12112_20_gram882_left := by decide +kernel

private def box12112_20_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram882_run0 0 0 3 6 (136387039937091) true).map Grid.toRows)
private def box12112_20_gram882_right : Option (Grid 12) := box12112_20_gram882_rightRows.map Grid.ofRows
private theorem box12112_20_gram882_right_eq : splitChild? row12112Orientation.signs box12112_20_gram882_run0 0 0 3 6 (136387039937091) true = box12112_20_gram882_right := by decide +kernel

private def box12112_20_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram882_left.bind (run row12112Orientation.signs 14 0x403175214391b2637263936251325186768386739162516265326132))).map Grid.toRows)
private def box12112_20_gram883_run0 : Option (Grid 12) := box12112_20_gram883_run0Rows.map Grid.ofRows
private theorem box12112_20_gram883_run0_eq : (box12112_20_gram882_left.bind (run row12112Orientation.signs 14 0x403175214391b2637263936251325186768386739162516265326132)) = box12112_20_gram883_run0 := by decide +kernel

private theorem box12112_20_gram883_run : box12112_20_gram882_left.bind (run row12112Orientation.signs 14 0x403175214391b2637263936251325186768386739162516265326132) = box12112_20_gram883_run0 :=
  box12112_20_gram883_run0_eq

private def box12112_20_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram883_run0 0 0 2 8 (-133862878926476) false).map Grid.toRows)
private def box12112_20_gram883_left : Option (Grid 12) := box12112_20_gram883_leftRows.map Grid.ofRows
private theorem box12112_20_gram883_left_eq : splitChild? row12112Orientation.signs box12112_20_gram883_run0 0 0 2 8 (-133862878926476) false = box12112_20_gram883_left := by decide +kernel

private def box12112_20_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram883_run0 0 0 2 8 (-133862878926476) true).map Grid.toRows)
private def box12112_20_gram883_right : Option (Grid 12) := box12112_20_gram883_rightRows.map Grid.ofRows
private theorem box12112_20_gram883_right_eq : splitChild? row12112Orientation.signs box12112_20_gram883_run0 0 0 2 8 (-133862878926476) true = box12112_20_gram883_right := by decide +kernel

private def box12112_20_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram883_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram884_run0 : Option (Grid 12) := box12112_20_gram884_run0Rows.map Grid.ofRows
private theorem box12112_20_gram884_run0_eq : (box12112_20_gram883_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram884_run0 := by decide +kernel

private theorem box12112_20_gram884_run : box12112_20_gram883_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram884_run0 :=
  box12112_20_gram884_run0_eq

def box12112_20_gram884 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram884_checked : box12112_20_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram883_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram884_run (by decide +kernel)

private def box12112_20_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram883_right.bind (run row12112Orientation.signs 29 0xb263b387b873b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3877285b873b362))).map Grid.toRows)
private def box12112_20_gram885_run0 : Option (Grid 12) := box12112_20_gram885_run0Rows.map Grid.ofRows
private theorem box12112_20_gram885_run0_eq : (box12112_20_gram883_right.bind (run row12112Orientation.signs 29 0xb263b387b873b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3877285b873b362)) = box12112_20_gram885_run0 := by decide +kernel

private theorem box12112_20_gram885_run : box12112_20_gram883_right.bind (run row12112Orientation.signs 29 0xb263b387b873b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3877285b873b362) = box12112_20_gram885_run0 :=
  box12112_20_gram885_run0_eq

private def box12112_20_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram885_run0 0 0 2 3 (91546020923727) false).map Grid.toRows)
private def box12112_20_gram885_left : Option (Grid 12) := box12112_20_gram885_leftRows.map Grid.ofRows
private theorem box12112_20_gram885_left_eq : splitChild? row12112Orientation.signs box12112_20_gram885_run0 0 0 2 3 (91546020923727) false = box12112_20_gram885_left := by decide +kernel

private def box12112_20_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram885_run0 0 0 2 3 (91546020923727) true).map Grid.toRows)
private def box12112_20_gram885_right : Option (Grid 12) := box12112_20_gram885_rightRows.map Grid.ofRows
private theorem box12112_20_gram885_right_eq : splitChild? row12112Orientation.signs box12112_20_gram885_run0 0 0 2 3 (91546020923727) true = box12112_20_gram885_right := by decide +kernel

private def box12112_20_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram885_left.bind (run row12112Orientation.signs 32 0xa142a2b142b1b271b451b52154ba51bab1a4b583b263b582b372b172b362a152b432b132513243214230421053b8a2b8a8b572b3b583b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b3629162613251322130))).map Grid.toRows)
private def box12112_20_gram886_run0 : Option (Grid 12) := box12112_20_gram886_run0Rows.map Grid.ofRows
private theorem box12112_20_gram886_run0_eq : (box12112_20_gram885_left.bind (run row12112Orientation.signs 32 0xa142a2b142b1b271b451b52154ba51bab1a4b583b263b582b372b172b362a152b432b132513243214230421053b8a2b8a8b572b3b583b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b3629162613251322130)) = box12112_20_gram886_run0 := by decide +kernel

private def box12112_20_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram886_run0.bind (run row12112Orientation.signs 18 0xa142a2b142b1b271b451b52154ba51bab1a4b583b263b582b372b172b362a152b432b132))).map Grid.toRows)
private def box12112_20_gram886_run32 : Option (Grid 12) := box12112_20_gram886_run32Rows.map Grid.ofRows
private theorem box12112_20_gram886_run32_eq : (box12112_20_gram886_run0.bind (run row12112Orientation.signs 18 0xa142a2b142b1b271b451b52154ba51bab1a4b583b263b582b372b172b362a152b432b132)) = box12112_20_gram886_run32 := by decide +kernel

private theorem box12112_20_gram886_run : box12112_20_gram885_left.bind (run row12112Orientation.signs 50 0xa142a2b142b1b271b451b52154ba51bab1a4b583b263b582b372b172b362a152b432b132513243214230421053b8a2b8a8b572b3b583b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b3629162613251322130) = box12112_20_gram886_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xa142a2b142b1b271b451b52154ba51bab1a4b583b263b582b372b172b362a152b432b132513243214230421053b8a2b8a8b572b3b583b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b3629162613251322130 box12112_20_gram886_run0_eq (box12112_20_gram886_run32_eq)

def box12112_20_gram886 : Tree 12 := .close 50 0xa142a2b142b1b271b451b52154ba51bab1a4b583b263b582b372b172b362a152b432b132513243214230421053b8a2b8a8b572b3b583b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b3629162613251322130
private theorem box12112_20_gram886_checked : box12112_20_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram885_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram886_run (by decide +kernel)

private def box12112_20_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram885_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram887_run0 : Option (Grid 12) := box12112_20_gram887_run0Rows.map Grid.ofRows
private theorem box12112_20_gram887_run0_eq : (box12112_20_gram885_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram887_run0 := by decide +kernel

private theorem box12112_20_gram887_run : box12112_20_gram885_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram887_run0 :=
  box12112_20_gram887_run0_eq

def box12112_20_gram887 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram887_checked : box12112_20_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram885_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram887_run (by decide +kernel)

def box12112_20_gram885 : Tree 12 := .split 29 0xb263b387b873b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3877285b873b362 2 3 (91546020923727) box12112_20_gram886 box12112_20_gram887
private theorem box12112_20_gram885_checked : box12112_20_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram883_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram885_run box12112_20_gram885_left_eq box12112_20_gram885_right_eq box12112_20_gram886_checked box12112_20_gram887_checked

def box12112_20_gram883 : Tree 12 := .split 14 0x403175214391b2637263936251325186768386739162516265326132 2 8 (-133862878926476) box12112_20_gram884 box12112_20_gram885
private theorem box12112_20_gram883_checked : box12112_20_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram882_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram883_run box12112_20_gram883_left_eq box12112_20_gram883_right_eq box12112_20_gram884_checked box12112_20_gram885_checked

private def box12112_20_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram882_right.bind (run row12112Orientation.signs 28 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b36282317621b3877683b873b2638163b36265326132))).map Grid.toRows)
private def box12112_20_gram888_run0 : Option (Grid 12) := box12112_20_gram888_run0Rows.map Grid.ofRows
private theorem box12112_20_gram888_run0_eq : (box12112_20_gram882_right.bind (run row12112Orientation.signs 28 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b36282317621b3877683b873b2638163b36265326132)) = box12112_20_gram888_run0 := by decide +kernel

private theorem box12112_20_gram888_run : box12112_20_gram882_right.bind (run row12112Orientation.signs 28 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b36282317621b3877683b873b2638163b36265326132) = box12112_20_gram888_run0 :=
  box12112_20_gram888_run0_eq

def box12112_20_gram888 : Tree 12 := .close 28 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b36282317621b3877683b873b2638163b36265326132
private theorem box12112_20_gram888_checked : box12112_20_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram882_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram888_run (by decide +kernel)

def box12112_20_gram882 : Tree 12 := .split 8 0xb387b873b387b873b3629271b173b263 3 6 (136387039937091) box12112_20_gram883 box12112_20_gram888
private theorem box12112_20_gram882_checked : box12112_20_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram881_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram882_run box12112_20_gram882_left_eq box12112_20_gram882_right_eq box12112_20_gram883_checked box12112_20_gram888_checked

private def box12112_20_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram881_right.bind (run row12112Orientation.signs 5 0x82656583867365828632))).map Grid.toRows)
private def box12112_20_gram889_run0 : Option (Grid 12) := box12112_20_gram889_run0Rows.map Grid.ofRows
private theorem box12112_20_gram889_run0_eq : (box12112_20_gram881_right.bind (run row12112Orientation.signs 5 0x82656583867365828632)) = box12112_20_gram889_run0 := by decide +kernel

private theorem box12112_20_gram889_run : box12112_20_gram881_right.bind (run row12112Orientation.signs 5 0x82656583867365828632) = box12112_20_gram889_run0 :=
  box12112_20_gram889_run0_eq

def box12112_20_gram889 : Tree 12 := .close 5 0x82656583867365828632
private theorem box12112_20_gram889_checked : box12112_20_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram881_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram889_run (by decide +kernel)

def box12112_20_gram881 : Tree 12 := .split 18 0x321076212130612032107283658286328132613221303210213032104253823172302130 3 6 (160147013345163) box12112_20_gram882 box12112_20_gram889
private theorem box12112_20_gram881_checked : box12112_20_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram871_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram881_run box12112_20_gram881_left_eq box12112_20_gram881_right_eq box12112_20_gram882_checked box12112_20_gram889_checked

def box12112_20_gram871 : Tree 12 := .split 0 0x0 2 3 (77784968516956) box12112_20_gram872 box12112_20_gram881
theorem box12112_20_gram871_checked : box12112_20_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram870_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram871_run box12112_20_gram871_left_eq box12112_20_gram871_right_eq box12112_20_gram872_checked box12112_20_gram881_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
