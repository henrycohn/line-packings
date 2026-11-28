module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram815_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_25_gram816_run0 : Option (Grid 12) := box12112_25_gram816_run0Rows.map Grid.ofRows
private theorem box12112_25_gram816_run0_eq : (box12112_25_gram815_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_25_gram816_run0 := by decide +kernel

private theorem box12112_25_gram816_run : box12112_25_gram815_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_25_gram816_run0 :=
  box12112_25_gram816_run0_eq

private def box12112_25_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram816_run0 0 0 3 6 (90524212283026) false).map Grid.toRows)
private def box12112_25_gram816_left : Option (Grid 12) := box12112_25_gram816_leftRows.map Grid.ofRows
private theorem box12112_25_gram816_left_eq : splitChild? row12112Orientation.signs box12112_25_gram816_run0 0 0 3 6 (90524212283026) false = box12112_25_gram816_left := by decide +kernel

private def box12112_25_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram816_run0 0 0 3 6 (90524212283026) true).map Grid.toRows)
private def box12112_25_gram816_right : Option (Grid 12) := box12112_25_gram816_rightRows.map Grid.ofRows
private theorem box12112_25_gram816_right_eq : splitChild? row12112Orientation.signs box12112_25_gram816_run0 0 0 3 6 (90524212283026) true = box12112_25_gram816_right := by decide +kernel

private def box12112_25_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram816_left.bind (run row12112Orientation.signs 13 0xb263b372b362b173b263b372b36272857563b263726376836532))).map Grid.toRows)
private def box12112_25_gram817_run0 : Option (Grid 12) := box12112_25_gram817_run0Rows.map Grid.ofRows
private theorem box12112_25_gram817_run0_eq : (box12112_25_gram816_left.bind (run row12112Orientation.signs 13 0xb263b372b362b173b263b372b36272857563b263726376836532)) = box12112_25_gram817_run0 := by decide +kernel

private theorem box12112_25_gram817_run : box12112_25_gram816_left.bind (run row12112Orientation.signs 13 0xb263b372b362b173b263b372b36272857563b263726376836532) = box12112_25_gram817_run0 :=
  box12112_25_gram817_run0_eq

private def box12112_25_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram817_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram817_left : Option (Grid 12) := box12112_25_gram817_leftRows.map Grid.ofRows
private theorem box12112_25_gram817_left_eq : splitChild? row12112Orientation.signs box12112_25_gram817_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram817_left := by decide +kernel

private def box12112_25_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram817_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram817_right : Option (Grid 12) := box12112_25_gram817_rightRows.map Grid.ofRows
private theorem box12112_25_gram817_right_eq : splitChild? row12112Orientation.signs box12112_25_gram817_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram817_right := by decide +kernel

private def box12112_25_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram817_left.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b362a28572857283))).map Grid.toRows)
private def box12112_25_gram818_run0 : Option (Grid 12) := box12112_25_gram818_run0Rows.map Grid.ofRows
private theorem box12112_25_gram818_run0_eq : (box12112_25_gram817_left.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b362a28572857283)) = box12112_25_gram818_run0 := by decide +kernel

private theorem box12112_25_gram818_run : box12112_25_gram817_left.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b362a28572857283) = box12112_25_gram818_run0 :=
  box12112_25_gram818_run0_eq

private def box12112_25_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram818_run0 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram818_left : Option (Grid 12) := box12112_25_gram818_leftRows.map Grid.ofRows
private theorem box12112_25_gram818_left_eq : splitChild? row12112Orientation.signs box12112_25_gram818_run0 0 0 2 3 (39795909543796) false = box12112_25_gram818_left := by decide +kernel

private def box12112_25_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram818_run0 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram818_right : Option (Grid 12) := box12112_25_gram818_rightRows.map Grid.ofRows
private theorem box12112_25_gram818_right_eq : splitChild? row12112Orientation.signs box12112_25_gram818_run0 0 0 2 3 (39795909543796) true = box12112_25_gram818_right := by decide +kernel

private def box12112_25_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram818_left.bind (run row12112Orientation.signs 32 0x51bab1a5b18381538152532151baa165a6b3b372b362a352a632b5326532b132a1325132a3b853b8a2b8a8b5a285728582b3b873b563b263b372b362b532753253b8a3b6728572b3b873b563b263b372b3627532728572b37563b2635163b372b3625162653261322130))).map Grid.toRows)
private def box12112_25_gram819_run0 : Option (Grid 12) := box12112_25_gram819_run0Rows.map Grid.ofRows
private theorem box12112_25_gram819_run0_eq : (box12112_25_gram818_left.bind (run row12112Orientation.signs 32 0x51bab1a5b18381538152532151baa165a6b3b372b362a352a632b5326532b132a1325132a3b853b8a2b8a8b5a285728582b3b873b563b263b372b362b532753253b8a3b6728572b3b873b563b263b372b3627532728572b37563b2635163b372b3625162653261322130)) = box12112_25_gram819_run0 := by decide +kernel

private def box12112_25_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram819_run0.bind (run row12112Orientation.signs 21 0x51bab1a5b18381538152532151baa165a6b3b372b362a352a632b5326532b132a1325132a3b853b8a2b8))).map Grid.toRows)
private def box12112_25_gram819_run32 : Option (Grid 12) := box12112_25_gram819_run32Rows.map Grid.ofRows
private theorem box12112_25_gram819_run32_eq : (box12112_25_gram819_run0.bind (run row12112Orientation.signs 21 0x51bab1a5b18381538152532151baa165a6b3b372b362a352a632b5326532b132a1325132a3b853b8a2b8)) = box12112_25_gram819_run32 := by decide +kernel

private theorem box12112_25_gram819_run : box12112_25_gram818_left.bind (run row12112Orientation.signs 53 0x51bab1a5b18381538152532151baa165a6b3b372b362a352a632b5326532b132a1325132a3b853b8a2b8a8b5a285728582b3b873b563b263b372b362b532753253b8a3b6728572b3b873b563b263b372b3627532728572b37563b2635163b372b3625162653261322130) = box12112_25_gram819_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x51bab1a5b18381538152532151baa165a6b3b372b362a352a632b5326532b132a1325132a3b853b8a2b8a8b5a285728582b3b873b563b263b372b362b532753253b8a3b6728572b3b873b563b263b372b3627532728572b37563b2635163b372b3625162653261322130 box12112_25_gram819_run0_eq (box12112_25_gram819_run32_eq)

def box12112_25_gram819 : Tree 12 := .close 53 0x51bab1a5b18381538152532151baa165a6b3b372b362a352a632b5326532b132a1325132a3b853b8a2b8a8b5a285728582b3b873b563b263b372b362b532753253b8a3b6728572b3b873b563b263b372b3627532728572b37563b2635163b372b3625162653261322130
private theorem box12112_25_gram819_checked : box12112_25_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram818_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram819_run (by decide +kernel)

private def box12112_25_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram818_right.bind (run row12112Orientation.signs 24 0x7285b263b372b36275327285b263b372b36275327285b263b372b36275325132728572837563b2635162653261322130))).map Grid.toRows)
private def box12112_25_gram820_run0 : Option (Grid 12) := box12112_25_gram820_run0Rows.map Grid.ofRows
private theorem box12112_25_gram820_run0_eq : (box12112_25_gram818_right.bind (run row12112Orientation.signs 24 0x7285b263b372b36275327285b263b372b36275327285b263b372b36275325132728572837563b2635162653261322130)) = box12112_25_gram820_run0 := by decide +kernel

private theorem box12112_25_gram820_run : box12112_25_gram818_right.bind (run row12112Orientation.signs 24 0x7285b263b372b36275327285b263b372b36275327285b263b372b36275325132728572837563b2635162653261322130) = box12112_25_gram820_run0 :=
  box12112_25_gram820_run0_eq

private def box12112_25_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram820_run0 0 0 3 6 (78717578518465) false).map Grid.toRows)
private def box12112_25_gram820_left : Option (Grid 12) := box12112_25_gram820_leftRows.map Grid.ofRows
private theorem box12112_25_gram820_left_eq : splitChild? row12112Orientation.signs box12112_25_gram820_run0 0 0 3 6 (78717578518465) false = box12112_25_gram820_left := by decide +kernel

private def box12112_25_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram820_run0 0 0 3 6 (78717578518465) true).map Grid.toRows)
private def box12112_25_gram820_right : Option (Grid 12) := box12112_25_gram820_rightRows.map Grid.ofRows
private theorem box12112_25_gram820_right_eq : splitChild? row12112Orientation.signs box12112_25_gram820_run0 0 0 3 6 (78717578518465) true = box12112_25_gram820_right := by decide +kernel

private def box12112_25_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram820_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8a8b5a3b5a19472b3b873b563b263b3729172b362a1527632b1327132a3b8a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a3b6728572b37563b263a6b276b2b372b362a2b8a8b5728572b3b873b5637563b263b06376b2b372b362653261326032))).map Grid.toRows)
private def box12112_25_gram821_run0 : Option (Grid 12) := box12112_25_gram821_run0Rows.map Grid.ofRows
private theorem box12112_25_gram821_run0_eq : (box12112_25_gram820_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8a8b5a3b5a19472b3b873b563b263b3729172b362a1527632b1327132a3b8a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a3b6728572b37563b263a6b276b2b372b362a2b8a8b5728572b3b873b5637563b263b06376b2b372b362653261326032)) = box12112_25_gram821_run0 := by decide +kernel

private def box12112_25_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram821_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8a8b5a3b5a19472b3b873b563b263b3729172b362a1527632b1327132a3b8a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372))).map Grid.toRows)
private def box12112_25_gram821_run32 : Option (Grid 12) := box12112_25_gram821_run32Rows.map Grid.ofRows
private theorem box12112_25_gram821_run32_eq : (box12112_25_gram821_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8a8b5a3b5a19472b3b873b563b263b3729172b362a1527632b1327132a3b8a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372)) = box12112_25_gram821_run32 := by decide +kernel

private def box12112_25_gram821_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram821_run32.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8))).map Grid.toRows)
private def box12112_25_gram821_run64 : Option (Grid 12) := box12112_25_gram821_run64Rows.map Grid.ofRows
private theorem box12112_25_gram821_run64_eq : (box12112_25_gram821_run32.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8)) = box12112_25_gram821_run64 := by decide +kernel

private def box12112_25_gram821_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram821_run64.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532))).map Grid.toRows)
private def box12112_25_gram821_run96 : Option (Grid 12) := box12112_25_gram821_run96Rows.map Grid.ofRows
private theorem box12112_25_gram821_run96_eq : (box12112_25_gram821_run64.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532)) = box12112_25_gram821_run96 := by decide +kernel

private def box12112_25_gram821_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram821_run96.bind (run row12112Orientation.signs 20 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3))).map Grid.toRows)
private def box12112_25_gram821_run128 : Option (Grid 12) := box12112_25_gram821_run128Rows.map Grid.ofRows
private theorem box12112_25_gram821_run128_eq : (box12112_25_gram821_run96.bind (run row12112Orientation.signs 20 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3)) = box12112_25_gram821_run128 := by decide +kernel

private theorem box12112_25_gram821_run : box12112_25_gram820_left.bind (run row12112Orientation.signs 148 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8a8b5a3b5a19472b3b873b563b263b3729172b362a1527632b1327132a3b8a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a3b6728572b37563b263a6b276b2b372b362a2b8a8b5728572b3b873b5637563b263b06376b2b372b362653261326032) = box12112_25_gram821_run128 :=
  run_from_eq row12112Orientation.signs 32 116 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8a8b5a3b5a19472b3b873b563b263b3729172b362a1527632b1327132a3b8a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a3b6728572b37563b263a6b276b2b372b362a2b8a8b5728572b3b873b5637563b263b06376b2b372b362653261326032 box12112_25_gram821_run0_eq (run_from_eq row12112Orientation.signs 32 84 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8a8b5a3b5a19472b3b873b563b263b3729172b362a1527632b1327132a3b8a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372 box12112_25_gram821_run32_eq (run_from_eq row12112Orientation.signs 32 52 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8 box12112_25_gram821_run64_eq (run_from_eq row12112Orientation.signs 32 20 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532 box12112_25_gram821_run96_eq (box12112_25_gram821_run128_eq))))

def box12112_25_gram821 : Tree 12 := .close 148 0xb1a4a1949183815393628152b432b132439192714251532151ba93b6b1a5a16591a4a194a6b372b3b563b3729172b362a15265327132a3215321b98054ba51baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b3729172b36290628062a15276326532b1327132b03292717521a321532151baa2b8a3b57285a865a194a6b372b3b8738673b563b263a253b37291727521a321532151ba7285a152a632752151baa2b8a8b5a3b5a19472b3b873b563b263b3729172b362a1527632b1327132a3b8a2b8a8b5728572b3b873b5637563b26376b2b372b362728572b37563b26376b2b372b362728572b37563b26376b2b372b362a3b6728572b37563b263a6b276b2b372b362a2b8a8b5728572b3b873b5637563b263b06376b2b372b362653261326032
private theorem box12112_25_gram821_checked : box12112_25_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram820_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram821_run (by decide +kernel)

private def box12112_25_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram820_right.bind (run row12112Orientation.signs 22 0x51baa194b583b873b3729172b362a152b532b13271325132927153b8a2b8a8b572b3b873b563b263b372b362))).map Grid.toRows)
private def box12112_25_gram822_run0 : Option (Grid 12) := box12112_25_gram822_run0Rows.map Grid.ofRows
private theorem box12112_25_gram822_run0_eq : (box12112_25_gram820_right.bind (run row12112Orientation.signs 22 0x51baa194b583b873b3729172b362a152b532b13271325132927153b8a2b8a8b572b3b873b563b263b372b362)) = box12112_25_gram822_run0 := by decide +kernel

private theorem box12112_25_gram822_run : box12112_25_gram820_right.bind (run row12112Orientation.signs 22 0x51baa194b583b873b3729172b362a152b532b13271325132927153b8a2b8a8b572b3b873b563b263b372b362) = box12112_25_gram822_run0 :=
  box12112_25_gram822_run0_eq

def box12112_25_gram822 : Tree 12 := .close 22 0x51baa194b583b873b3729172b362a152b532b13271325132927153b8a2b8a8b572b3b873b563b263b372b362
private theorem box12112_25_gram822_checked : box12112_25_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram820_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram822_run (by decide +kernel)

def box12112_25_gram820 : Tree 12 := .split 24 0x7285b263b372b36275327285b263b372b36275327285b263b372b36275325132728572837563b2635162653261322130 3 6 (78717578518465) box12112_25_gram821 box12112_25_gram822
private theorem box12112_25_gram820_checked : box12112_25_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram818_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram820_run box12112_25_gram820_left_eq box12112_25_gram820_right_eq box12112_25_gram821_checked box12112_25_gram822_checked

def box12112_25_gram818 : Tree 12 := .split 9 0xb263b372b362b263b372b362a28572857283 2 3 (39795909543796) box12112_25_gram819 box12112_25_gram820
private theorem box12112_25_gram818_checked : box12112_25_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram817_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram818_run box12112_25_gram818_left_eq box12112_25_gram818_right_eq box12112_25_gram819_checked box12112_25_gram820_checked

private def box12112_25_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram817_right.bind (run row12112Orientation.signs 32 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b37283b873b563b263b982b372b362b832b53232b6928682b3b8738673b263b372b36276327283b263b372b3627285b263b372b362))).map Grid.toRows)
private def box12112_25_gram823_run0 : Option (Grid 12) := box12112_25_gram823_run0Rows.map Grid.ofRows
private theorem box12112_25_gram823_run0_eq : (box12112_25_gram817_right.bind (run row12112Orientation.signs 32 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b37283b873b563b263b982b372b362b832b53232b6928682b3b8738673b263b372b36276327283b263b372b3627285b263b372b362)) = box12112_25_gram823_run0 := by decide +kernel

private def box12112_25_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram823_run0.bind (run row12112Orientation.signs 19 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532))).map Grid.toRows)
private def box12112_25_gram823_run32 : Option (Grid 12) := box12112_25_gram823_run32Rows.map Grid.ofRows
private theorem box12112_25_gram823_run32_eq : (box12112_25_gram823_run0.bind (run row12112Orientation.signs 19 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532)) = box12112_25_gram823_run32 := by decide +kernel

private theorem box12112_25_gram823_run : box12112_25_gram817_right.bind (run row12112Orientation.signs 51 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b37283b873b563b263b982b372b362b832b53232b6928682b3b8738673b263b372b36276327283b263b372b3627285b263b372b362) = box12112_25_gram823_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b37283b873b563b263b982b372b362b832b53232b6928682b3b8738673b263b372b36276327283b263b372b3627285b263b372b362 box12112_25_gram823_run0_eq (box12112_25_gram823_run32_eq)

def box12112_25_gram823 : Tree 12 := .close 51 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b37283b873b563b263b982b372b362b832b53232b6928682b3b8738673b263b372b36276327283b263b372b3627285b263b372b362
private theorem box12112_25_gram823_checked : box12112_25_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram817_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram823_run (by decide +kernel)

def box12112_25_gram817 : Tree 12 := .split 13 0xb263b372b362b173b263b372b36272857563b263726376836532 2 8 (-140544712837055) box12112_25_gram818 box12112_25_gram823
private theorem box12112_25_gram817_checked : box12112_25_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram816_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram817_run box12112_25_gram817_left_eq box12112_25_gram817_right_eq box12112_25_gram818_checked box12112_25_gram823_checked

private def box12112_25_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram816_right.bind (run row12112Orientation.signs 32 0x32b6b273b372b36232b6728582b3b8737563b26376b2b372b362653253b832b6728582b372b3b8737563b263b372b362b53232b6728576b37563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_25_gram824_run0 : Option (Grid 12) := box12112_25_gram824_run0Rows.map Grid.ofRows
private theorem box12112_25_gram824_run0_eq : (box12112_25_gram816_right.bind (run row12112Orientation.signs 32 0x32b6b273b372b36232b6728582b3b8737563b26376b2b372b362653253b832b6728582b372b3b8737563b263b372b362b53232b6728576b37563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_25_gram824_run0 := by decide +kernel

private def box12112_25_gram824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram824_run0.bind (run row12112Orientation.signs 16 0x32b6b273b372b36232b6728582b3b8737563b26376b2b372b362653253b832b6))).map Grid.toRows)
private def box12112_25_gram824_run32 : Option (Grid 12) := box12112_25_gram824_run32Rows.map Grid.ofRows
private theorem box12112_25_gram824_run32_eq : (box12112_25_gram824_run0.bind (run row12112Orientation.signs 16 0x32b6b273b372b36232b6728582b3b8737563b26376b2b372b362653253b832b6)) = box12112_25_gram824_run32 := by decide +kernel

private theorem box12112_25_gram824_run : box12112_25_gram816_right.bind (run row12112Orientation.signs 48 0x32b6b273b372b36232b6728582b3b8737563b26376b2b372b362653253b832b6728582b372b3b8737563b263b372b362b53232b6728576b37563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_25_gram824_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x32b6b273b372b36232b6728582b3b8737563b26376b2b372b362653253b832b6728582b372b3b8737563b263b372b362b53232b6728576b37563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532 box12112_25_gram824_run0_eq (box12112_25_gram824_run32_eq)

def box12112_25_gram824 : Tree 12 := .close 48 0x32b6b273b372b36232b6728582b3b8737563b26376b2b372b362653253b832b6728582b372b3b8737563b263b372b362b53232b6728576b37563b26376b2b372b36272b3b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_25_gram824_checked : box12112_25_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram816_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram824_run (by decide +kernel)

def box12112_25_gram816 : Tree 12 := .split 1 0xb263 3 6 (90524212283026) box12112_25_gram817 box12112_25_gram824
theorem box12112_25_gram816_checked : box12112_25_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram815_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram816_run box12112_25_gram816_left_eq box12112_25_gram816_right_eq box12112_25_gram817_checked box12112_25_gram824_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
