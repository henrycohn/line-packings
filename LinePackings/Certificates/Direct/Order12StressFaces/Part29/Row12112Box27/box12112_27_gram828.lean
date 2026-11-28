module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram827_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_27_gram828_run0 : Option (Grid 12) := box12112_27_gram828_run0Rows.map Grid.ofRows
private theorem box12112_27_gram828_run0_eq : (box12112_27_gram827_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_27_gram828_run0 := by decide +kernel

private theorem box12112_27_gram828_run : box12112_27_gram827_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_27_gram828_run0 :=
  box12112_27_gram828_run0_eq

private def box12112_27_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram828_run0 0 0 3 6 (91191764884487) false).map Grid.toRows)
private def box12112_27_gram828_left : Option (Grid 12) := box12112_27_gram828_leftRows.map Grid.ofRows
private theorem box12112_27_gram828_left_eq : splitChild? row12112Orientation.signs box12112_27_gram828_run0 0 0 3 6 (91191764884487) false = box12112_27_gram828_left := by decide +kernel

private def box12112_27_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram828_run0 0 0 3 6 (91191764884487) true).map Grid.toRows)
private def box12112_27_gram828_right : Option (Grid 12) := box12112_27_gram828_rightRows.map Grid.ofRows
private theorem box12112_27_gram828_right_eq : splitChild? row12112Orientation.signs box12112_27_gram828_run0 0 0 3 6 (91191764884487) true = box12112_27_gram828_right := by decide +kernel

private def box12112_27_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram828_left.bind (run row12112Orientation.signs 12 0xb173b263b372b362b263b37272857563b263726376836532))).map Grid.toRows)
private def box12112_27_gram829_run0 : Option (Grid 12) := box12112_27_gram829_run0Rows.map Grid.ofRows
private theorem box12112_27_gram829_run0_eq : (box12112_27_gram828_left.bind (run row12112Orientation.signs 12 0xb173b263b372b362b263b37272857563b263726376836532)) = box12112_27_gram829_run0 := by decide +kernel

private theorem box12112_27_gram829_run : box12112_27_gram828_left.bind (run row12112Orientation.signs 12 0xb173b263b372b362b263b37272857563b263726376836532) = box12112_27_gram829_run0 :=
  box12112_27_gram829_run0_eq

private def box12112_27_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram829_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram829_left : Option (Grid 12) := box12112_27_gram829_leftRows.map Grid.ofRows
private theorem box12112_27_gram829_left_eq : splitChild? row12112Orientation.signs box12112_27_gram829_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram829_left := by decide +kernel

private def box12112_27_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram829_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram829_right : Option (Grid 12) := box12112_27_gram829_rightRows.map Grid.ofRows
private theorem box12112_27_gram829_right_eq : splitChild? row12112Orientation.signs box12112_27_gram829_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram829_right := by decide +kernel

private def box12112_27_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram829_left.bind (run row12112Orientation.signs 7 0xb263b372a28572857283b263b372))).map Grid.toRows)
private def box12112_27_gram830_run0 : Option (Grid 12) := box12112_27_gram830_run0Rows.map Grid.ofRows
private theorem box12112_27_gram830_run0_eq : (box12112_27_gram829_left.bind (run row12112Orientation.signs 7 0xb263b372a28572857283b263b372)) = box12112_27_gram830_run0 := by decide +kernel

private theorem box12112_27_gram830_run : box12112_27_gram829_left.bind (run row12112Orientation.signs 7 0xb263b372a28572857283b263b372) = box12112_27_gram830_run0 :=
  box12112_27_gram830_run0_eq

private def box12112_27_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram830_run0 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram830_left : Option (Grid 12) := box12112_27_gram830_leftRows.map Grid.ofRows
private theorem box12112_27_gram830_left_eq : splitChild? row12112Orientation.signs box12112_27_gram830_run0 0 0 2 3 (40611498548930) false = box12112_27_gram830_left := by decide +kernel

private def box12112_27_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram830_run0 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram830_right : Option (Grid 12) := box12112_27_gram830_rightRows.map Grid.ofRows
private theorem box12112_27_gram830_right_eq : splitChild? row12112Orientation.signs box12112_27_gram830_run0 0 0 2 3 (40611498548930) true = box12112_27_gram830_right := by decide +kernel

private def box12112_27_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram830_left.bind (run row12112Orientation.signs 32 0x53212130321051bab1a5b18381532153b3728152b532532151ba7285a16582b3b263b372b362b5327532b132a1325132a6b8a3b853b8a8b5728572b3b8738673b263b372b362a6327632b5327532a3b853b8a2b8a3b6a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130))).map Grid.toRows)
private def box12112_27_gram831_run0 : Option (Grid 12) := box12112_27_gram831_run0Rows.map Grid.ofRows
private theorem box12112_27_gram831_run0_eq : (box12112_27_gram830_left.bind (run row12112Orientation.signs 32 0x53212130321051bab1a5b18381532153b3728152b532532151ba7285a16582b3b263b372b362b5327532b132a1325132a6b8a3b853b8a8b5728572b3b8738673b263b372b362a6327632b5327532a3b853b8a2b8a3b6a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130)) = box12112_27_gram831_run0 := by decide +kernel

private def box12112_27_gram831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram831_run0.bind (run row12112Orientation.signs 32 0x53212130321051bab1a5b18381532153b3728152b532532151ba7285a16582b3b263b372b362b5327532b132a1325132a6b8a3b853b8a8b5728572b3b8738673b263b372b362a6327632b532))).map Grid.toRows)
private def box12112_27_gram831_run32 : Option (Grid 12) := box12112_27_gram831_run32Rows.map Grid.ofRows
private theorem box12112_27_gram831_run32_eq : (box12112_27_gram831_run0.bind (run row12112Orientation.signs 32 0x53212130321051bab1a5b18381532153b3728152b532532151ba7285a16582b3b263b372b362b5327532b132a1325132a6b8a3b853b8a8b5728572b3b8738673b263b372b362a6327632b532)) = box12112_27_gram831_run32 := by decide +kernel

private def box12112_27_gram831_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram831_run32.bind (run row12112Orientation.signs 6 0x53212130321051bab1a5b183))).map Grid.toRows)
private def box12112_27_gram831_run64 : Option (Grid 12) := box12112_27_gram831_run64Rows.map Grid.ofRows
private theorem box12112_27_gram831_run64_eq : (box12112_27_gram831_run32.bind (run row12112Orientation.signs 6 0x53212130321051bab1a5b183)) = box12112_27_gram831_run64 := by decide +kernel

private theorem box12112_27_gram831_run : box12112_27_gram830_left.bind (run row12112Orientation.signs 70 0x53212130321051bab1a5b18381532153b3728152b532532151ba7285a16582b3b263b372b362b5327532b132a1325132a6b8a3b853b8a8b5728572b3b8738673b263b372b362a6327632b5327532a3b853b8a2b8a3b6a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130) = box12112_27_gram831_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0x53212130321051bab1a5b18381532153b3728152b532532151ba7285a16582b3b263b372b362b5327532b132a1325132a6b8a3b853b8a8b5728572b3b8738673b263b372b362a6327632b5327532a3b853b8a2b8a3b6a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130 box12112_27_gram831_run0_eq (run_from_eq row12112Orientation.signs 32 6 0x53212130321051bab1a5b18381532153b3728152b532532151ba7285a16582b3b263b372b362b5327532b132a1325132a6b8a3b853b8a8b5728572b3b8738673b263b372b362a6327632b532 box12112_27_gram831_run32_eq (box12112_27_gram831_run64_eq))

def box12112_27_gram831 : Tree 12 := .close 70 0x53212130321051bab1a5b18381532153b3728152b532532151ba7285a16582b3b263b372b362b5327532b132a1325132a6b8a3b853b8a8b5728572b3b8738673b263b372b362a6327632b5327532a3b853b8a2b8a3b6a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130
private theorem box12112_27_gram831_checked : box12112_27_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram830_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram831_run (by decide +kernel)

private def box12112_27_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram830_right.bind (run row12112Orientation.signs 11 0xb263b372b3627285b263753251327283516261322130))).map Grid.toRows)
private def box12112_27_gram832_run0 : Option (Grid 12) := box12112_27_gram832_run0Rows.map Grid.ofRows
private theorem box12112_27_gram832_run0_eq : (box12112_27_gram830_right.bind (run row12112Orientation.signs 11 0xb263b372b3627285b263753251327283516261322130)) = box12112_27_gram832_run0 := by decide +kernel

private theorem box12112_27_gram832_run : box12112_27_gram830_right.bind (run row12112Orientation.signs 11 0xb263b372b3627285b263753251327283516261322130) = box12112_27_gram832_run0 :=
  box12112_27_gram832_run0_eq

private def box12112_27_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram832_run0 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram832_left : Option (Grid 12) := box12112_27_gram832_leftRows.map Grid.ofRows
private theorem box12112_27_gram832_left_eq : splitChild? row12112Orientation.signs box12112_27_gram832_run0 0 0 3 6 (79414942789378) false = box12112_27_gram832_left := by decide +kernel

private def box12112_27_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram832_run0 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram832_right : Option (Grid 12) := box12112_27_gram832_rightRows.map Grid.ofRows
private theorem box12112_27_gram832_right_eq : splitChild? row12112Orientation.signs box12112_27_gram832_run0 0 0 3 6 (79414942789378) true = box12112_27_gram832_right := by decide +kernel

private def box12112_27_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram832_left.bind (run row12112Orientation.signs 13 0xa8b57285b873b5637563b26376b2b372b362b263b37265326032))).map Grid.toRows)
private def box12112_27_gram833_run0 : Option (Grid 12) := box12112_27_gram833_run0Rows.map Grid.ofRows
private theorem box12112_27_gram833_run0_eq : (box12112_27_gram832_left.bind (run row12112Orientation.signs 13 0xa8b57285b873b5637563b26376b2b372b362b263b37265326032)) = box12112_27_gram833_run0 := by decide +kernel

private theorem box12112_27_gram833_run : box12112_27_gram832_left.bind (run row12112Orientation.signs 13 0xa8b57285b873b5637563b26376b2b372b362b263b37265326032) = box12112_27_gram833_run0 :=
  box12112_27_gram833_run0_eq

private def box12112_27_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram833_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram833_left : Option (Grid 12) := box12112_27_gram833_leftRows.map Grid.ofRows
private theorem box12112_27_gram833_left_eq : splitChild? row12112Orientation.signs box12112_27_gram833_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram833_left := by decide +kernel

private def box12112_27_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram833_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram833_right : Option (Grid 12) := box12112_27_gram833_rightRows.map Grid.ofRows
private theorem box12112_27_gram833_right_eq : splitChild? row12112Orientation.signs box12112_27_gram833_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram833_right := by decide +kernel

private def box12112_27_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram833_left.bind (run row12112Orientation.signs 32 0x325151ba21bab1a5a165a194a6b3b563b263a253b3729172b3626532b1327132a321532151baa165a194a6b3b5a3b263a253b3729172b362a321a3b8a3b7a8b57285a194b873b5637563b263a6b276b2b3729172a1526532b13271329271a7215120a2b8a8b5a285728575837283b873b563b26353825082b372b3627132))).map Grid.toRows)
private def box12112_27_gram834_run0 : Option (Grid 12) := box12112_27_gram834_run0Rows.map Grid.ofRows
private theorem box12112_27_gram834_run0_eq : (box12112_27_gram833_left.bind (run row12112Orientation.signs 32 0x325151ba21bab1a5a165a194a6b3b563b263a253b3729172b3626532b1327132a321532151baa165a194a6b3b5a3b263a253b3729172b362a321a3b8a3b7a8b57285a194b873b5637563b263a6b276b2b3729172a1526532b13271329271a7215120a2b8a8b5a285728575837283b873b563b26353825082b372b3627132)) = box12112_27_gram834_run0 := by decide +kernel

private def box12112_27_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram834_run0.bind (run row12112Orientation.signs 31 0x325151ba21bab1a5a165a194a6b3b563b263a253b3729172b3626532b1327132a321532151baa165a194a6b3b5a3b263a253b3729172b362a321a3b8a3b7))).map Grid.toRows)
private def box12112_27_gram834_run32 : Option (Grid 12) := box12112_27_gram834_run32Rows.map Grid.ofRows
private theorem box12112_27_gram834_run32_eq : (box12112_27_gram834_run0.bind (run row12112Orientation.signs 31 0x325151ba21bab1a5a165a194a6b3b563b263a253b3729172b3626532b1327132a321532151baa165a194a6b3b5a3b263a253b3729172b362a321a3b8a3b7)) = box12112_27_gram834_run32 := by decide +kernel

private theorem box12112_27_gram834_run : box12112_27_gram833_left.bind (run row12112Orientation.signs 63 0x325151ba21bab1a5a165a194a6b3b563b263a253b3729172b3626532b1327132a321532151baa165a194a6b3b5a3b263a253b3729172b362a321a3b8a3b7a8b57285a194b873b5637563b263a6b276b2b3729172a1526532b13271329271a7215120a2b8a8b5a285728575837283b873b563b26353825082b372b3627132) = box12112_27_gram834_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x325151ba21bab1a5a165a194a6b3b563b263a253b3729172b3626532b1327132a321532151baa165a194a6b3b5a3b263a253b3729172b362a321a3b8a3b7a8b57285a194b873b5637563b263a6b276b2b3729172a1526532b13271329271a7215120a2b8a8b5a285728575837283b873b563b26353825082b372b3627132 box12112_27_gram834_run0_eq (box12112_27_gram834_run32_eq)

def box12112_27_gram834 : Tree 12 := .close 63 0x325151ba21bab1a5a165a194a6b3b563b263a253b3729172b3626532b1327132a321532151baa165a194a6b3b5a3b263a253b3729172b362a321a3b8a3b7a8b57285a194b873b5637563b263a6b276b2b3729172a1526532b13271329271a7215120a2b8a8b5a285728575837283b873b563b26353825082b372b3627132
private theorem box12112_27_gram834_checked : box12112_27_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram833_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram834_run (by decide +kernel)

private def box12112_27_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram833_right.bind (run row12112Orientation.signs 32 0xb19491838153b96293628152b432b132439192714251532154ba51ba93b642a5b1a591a4a19472b3b3729172b3629362a152b53271325321b98051baa2b8a8b5a19472b3b873b563b263b3729172b36290628062a152b1327132b0329271a2b8a8b572b3b8738673b563b263b063b372b3627285))).map Grid.toRows)
private def box12112_27_gram835_run0 : Option (Grid 12) := box12112_27_gram835_run0Rows.map Grid.ofRows
private theorem box12112_27_gram835_run0_eq : (box12112_27_gram833_right.bind (run row12112Orientation.signs 32 0xb19491838153b96293628152b432b132439192714251532154ba51ba93b642a5b1a591a4a19472b3b3729172b3629362a152b53271325321b98051baa2b8a8b5a19472b3b873b563b263b3729172b36290628062a152b1327132b0329271a2b8a8b572b3b8738673b563b263b063b372b3627285)) = box12112_27_gram835_run0 := by decide +kernel

private def box12112_27_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram835_run0.bind (run row12112Orientation.signs 26 0xb19491838153b96293628152b432b132439192714251532154ba51ba93b642a5b1a591a4a19472b3b3729172b3629362a152b532))).map Grid.toRows)
private def box12112_27_gram835_run32 : Option (Grid 12) := box12112_27_gram835_run32Rows.map Grid.ofRows
private theorem box12112_27_gram835_run32_eq : (box12112_27_gram835_run0.bind (run row12112Orientation.signs 26 0xb19491838153b96293628152b432b132439192714251532154ba51ba93b642a5b1a591a4a19472b3b3729172b3629362a152b532)) = box12112_27_gram835_run32 := by decide +kernel

private theorem box12112_27_gram835_run : box12112_27_gram833_right.bind (run row12112Orientation.signs 58 0xb19491838153b96293628152b432b132439192714251532154ba51ba93b642a5b1a591a4a19472b3b3729172b3629362a152b53271325321b98051baa2b8a8b5a19472b3b873b563b263b3729172b36290628062a152b1327132b0329271a2b8a8b572b3b8738673b563b263b063b372b3627285) = box12112_27_gram835_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb19491838153b96293628152b432b132439192714251532154ba51ba93b642a5b1a591a4a19472b3b3729172b3629362a152b53271325321b98051baa2b8a8b5a19472b3b873b563b263b3729172b36290628062a152b1327132b0329271a2b8a8b572b3b8738673b563b263b063b372b3627285 box12112_27_gram835_run0_eq (box12112_27_gram835_run32_eq)

def box12112_27_gram835 : Tree 12 := .close 58 0xb19491838153b96293628152b432b132439192714251532154ba51ba93b642a5b1a591a4a19472b3b3729172b3629362a152b53271325321b98051baa2b8a8b5a19472b3b873b563b263b3729172b36290628062a152b1327132b0329271a2b8a8b572b3b8738673b563b263b063b372b3627285
private theorem box12112_27_gram835_checked : box12112_27_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram833_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram835_run (by decide +kernel)

def box12112_27_gram833 : Tree 12 := .split 13 0xa8b57285b873b5637563b26376b2b372b362b263b37265326032 2 8 (-152481891742646) box12112_27_gram834 box12112_27_gram835
private theorem box12112_27_gram833_checked : box12112_27_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram832_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram833_run box12112_27_gram833_left_eq box12112_27_gram833_right_eq box12112_27_gram834_checked box12112_27_gram835_checked

private def box12112_27_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram832_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172b362a1526532b13271329271532151baa2b87285a19472b3b5637563b26376b2b3729172b362a152b1327132513253b8a2b8a8b5728572b3b873b5637563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_27_gram836_run0 : Option (Grid 12) := box12112_27_gram836_run0Rows.map Grid.ofRows
private theorem box12112_27_gram836_run0_eq : (box12112_27_gram832_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172b362a1526532b13271329271532151baa2b87285a19472b3b5637563b26376b2b3729172b362a152b1327132513253b8a2b8a8b5728572b3b873b5637563b26376b2b372b3626532)) = box12112_27_gram836_run0 := by decide +kernel

private def box12112_27_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram836_run0.bind (run row12112Orientation.signs 10 0x51bab1a5a194b563b3729172b362a1526532b132))).map Grid.toRows)
private def box12112_27_gram836_run32 : Option (Grid 12) := box12112_27_gram836_run32Rows.map Grid.ofRows
private theorem box12112_27_gram836_run32_eq : (box12112_27_gram836_run0.bind (run row12112Orientation.signs 10 0x51bab1a5a194b563b3729172b362a1526532b132)) = box12112_27_gram836_run32 := by decide +kernel

private theorem box12112_27_gram836_run : box12112_27_gram832_right.bind (run row12112Orientation.signs 42 0x51bab1a5a194b563b3729172b362a1526532b13271329271532151baa2b87285a19472b3b5637563b26376b2b3729172b362a152b1327132513253b8a2b8a8b5728572b3b873b5637563b26376b2b372b3626532) = box12112_27_gram836_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51bab1a5a194b563b3729172b362a1526532b13271329271532151baa2b87285a19472b3b5637563b26376b2b3729172b362a152b1327132513253b8a2b8a8b5728572b3b873b5637563b26376b2b372b3626532 box12112_27_gram836_run0_eq (box12112_27_gram836_run32_eq)

def box12112_27_gram836 : Tree 12 := .close 42 0x51bab1a5a194b563b3729172b362a1526532b13271329271532151baa2b87285a19472b3b5637563b26376b2b3729172b362a152b1327132513253b8a2b8a8b5728572b3b873b5637563b26376b2b372b3626532
private theorem box12112_27_gram836_checked : box12112_27_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram832_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram836_run (by decide +kernel)

def box12112_27_gram832 : Tree 12 := .split 11 0xb263b372b3627285b263753251327283516261322130 3 6 (79414942789378) box12112_27_gram833 box12112_27_gram836
private theorem box12112_27_gram832_checked : box12112_27_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram830_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram832_run box12112_27_gram832_left_eq box12112_27_gram832_right_eq box12112_27_gram833_checked box12112_27_gram836_checked

def box12112_27_gram830 : Tree 12 := .split 7 0xb263b372a28572857283b263b372 2 3 (40611498548930) box12112_27_gram831 box12112_27_gram832
private theorem box12112_27_gram830_checked : box12112_27_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram829_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram830_run box12112_27_gram830_left_eq box12112_27_gram830_right_eq box12112_27_gram831_checked box12112_27_gram832_checked

private def box12112_27_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram829_right.bind (run row12112Orientation.signs 32 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b3b9837283b873b563b263b3729372b362b832b53293b632b682b372b37283b873b263b982b372b36232b6b8739273b263b372b362b263b372b36293627283b263b372b36292867285b263b372b3628652))).map Grid.toRows)
private def box12112_27_gram837_run0 : Option (Grid 12) := box12112_27_gram837_run0Rows.map Grid.ofRows
private theorem box12112_27_gram837_run0_eq : (box12112_27_gram829_right.bind (run row12112Orientation.signs 32 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b3b9837283b873b563b263b3729372b362b832b53293b632b682b372b37283b873b263b982b372b36232b6b8739273b263b372b362b263b372b36293627283b263b372b36292867285b263b372b3628652)) = box12112_27_gram837_run0 := by decide +kernel

private def box12112_27_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram837_run0.bind (run row12112Orientation.signs 32 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b3b9837283b873b563b263b3729372b362))).map Grid.toRows)
private def box12112_27_gram837_run32 : Option (Grid 12) := box12112_27_gram837_run32Rows.map Grid.ofRows
private theorem box12112_27_gram837_run32_eq : (box12112_27_gram837_run0.bind (run row12112Orientation.signs 32 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b3b9837283b873b563b263b3729372b362)) = box12112_27_gram837_run32 := by decide +kernel

private def box12112_27_gram837_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram837_run32.bind (run row12112Orientation.signs 1 0xb243))).map Grid.toRows)
private def box12112_27_gram837_run64 : Option (Grid 12) := box12112_27_gram837_run64Rows.map Grid.ofRows
private theorem box12112_27_gram837_run64_eq : (box12112_27_gram837_run32.bind (run row12112Orientation.signs 1 0xb243)) = box12112_27_gram837_run64 := by decide +kernel

private theorem box12112_27_gram837_run : box12112_27_gram829_right.bind (run row12112Orientation.signs 65 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b3b9837283b873b563b263b3729372b362b832b53293b632b682b372b37283b873b263b982b372b36232b6b8739273b263b372b362b263b372b36293627283b263b372b36292867285b263b372b3628652) = box12112_27_gram837_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b3b9837283b873b563b263b3729372b362b832b53293b632b682b372b37283b873b263b982b372b36232b6b8739273b263b372b362b263b372b36293627283b263b372b36292867285b263b372b3628652 box12112_27_gram837_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b3b9837283b873b563b263b3729372b362 box12112_27_gram837_run32_eq (box12112_27_gram837_run64_eq))

def box12112_27_gram837 : Tree 12 := .close 65 0xb24343b2b372b36243212130429732b642a5746572b372839273b2637582b372b36276326532a2b893b632b6a8b582b372b3b9837283b873b563b263b3729372b362b832b53293b632b682b372b37283b873b263b982b372b36232b6b8739273b263b372b362b263b372b36293627283b263b372b36292867285b263b372b3628652
private theorem box12112_27_gram837_checked : box12112_27_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram829_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram837_run (by decide +kernel)

def box12112_27_gram829 : Tree 12 := .split 12 0xb173b263b372b362b263b37272857563b263726376836532 2 8 (-141186272924060) box12112_27_gram830 box12112_27_gram837
private theorem box12112_27_gram829_checked : box12112_27_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram828_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram829_run box12112_27_gram829_left_eq box12112_27_gram829_right_eq box12112_27_gram830_checked box12112_27_gram837_checked

private def box12112_27_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram828_right.bind (run row12112Orientation.signs 32 0x51baa1949172a152b532b13271325132213053b8a2b832b6728582b372b3b8739273b263b372b36275b893b632b6a8b5728582b3b583b8737563b263b372b36232b6728576b382b3b8737563b26351b2b372b362b5326532b132213053b832b6728576b3b873b5637563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b3877683b873b3626532))).map Grid.toRows)
private def box12112_27_gram838_run0 : Option (Grid 12) := box12112_27_gram838_run0Rows.map Grid.ofRows
private theorem box12112_27_gram838_run0_eq : (box12112_27_gram828_right.bind (run row12112Orientation.signs 32 0x51baa1949172a152b532b13271325132213053b8a2b832b6728582b372b3b8739273b263b372b36275b893b632b6a8b5728582b3b583b8737563b263b372b36232b6728576b382b3b8737563b26351b2b372b362b5326532b132213053b832b6728576b3b873b5637563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b3877683b873b3626532)) = box12112_27_gram838_run0 := by decide +kernel

private def box12112_27_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram838_run0.bind (run row12112Orientation.signs 32 0x51baa1949172a152b532b13271325132213053b8a2b832b6728582b372b3b8739273b263b372b36275b893b632b6a8b5728582b3b583b8737563b263b372b36232b6728576b382b3b8737563b26351b2b372))).map Grid.toRows)
private def box12112_27_gram838_run32 : Option (Grid 12) := box12112_27_gram838_run32Rows.map Grid.ofRows
private theorem box12112_27_gram838_run32_eq : (box12112_27_gram838_run0.bind (run row12112Orientation.signs 32 0x51baa1949172a152b532b13271325132213053b8a2b832b6728582b372b3b8739273b263b372b36275b893b632b6a8b5728582b3b583b8737563b263b372b36232b6728576b382b3b8737563b26351b2b372)) = box12112_27_gram838_run32 := by decide +kernel

private def box12112_27_gram838_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram838_run32.bind (run row12112Orientation.signs 9 0x51baa1949172a152b532b132713251322130))).map Grid.toRows)
private def box12112_27_gram838_run64 : Option (Grid 12) := box12112_27_gram838_run64Rows.map Grid.ofRows
private theorem box12112_27_gram838_run64_eq : (box12112_27_gram838_run32.bind (run row12112Orientation.signs 9 0x51baa1949172a152b532b132713251322130)) = box12112_27_gram838_run64 := by decide +kernel

private theorem box12112_27_gram838_run : box12112_27_gram828_right.bind (run row12112Orientation.signs 73 0x51baa1949172a152b532b13271325132213053b8a2b832b6728582b372b3b8739273b263b372b36275b893b632b6a8b5728582b3b583b8737563b263b372b36232b6728576b382b3b8737563b26351b2b372b362b5326532b132213053b832b6728576b3b873b5637563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b3877683b873b3626532) = box12112_27_gram838_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0x51baa1949172a152b532b13271325132213053b8a2b832b6728582b372b3b8739273b263b372b36275b893b632b6a8b5728582b3b583b8737563b263b372b36232b6728576b382b3b8737563b26351b2b372b362b5326532b132213053b832b6728576b3b873b5637563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b3877683b873b3626532 box12112_27_gram838_run0_eq (run_from_eq row12112Orientation.signs 32 9 0x51baa1949172a152b532b13271325132213053b8a2b832b6728582b372b3b8739273b263b372b36275b893b632b6a8b5728582b3b583b8737563b263b372b36232b6728576b382b3b8737563b26351b2b372 box12112_27_gram838_run32_eq (box12112_27_gram838_run64_eq))

def box12112_27_gram838 : Tree 12 := .close 73 0x51baa1949172a152b532b13271325132213053b8a2b832b6728582b372b3b8739273b263b372b36275b893b632b6a8b5728582b3b583b8737563b263b372b36232b6728576b382b3b8737563b26351b2b372b362b5326532b132213053b832b6728576b3b873b5637563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b3877683b873b3626532
private theorem box12112_27_gram838_checked : box12112_27_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram828_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram838_run (by decide +kernel)

def box12112_27_gram828 : Tree 12 := .split 1 0xb263 3 6 (91191764884487) box12112_27_gram829 box12112_27_gram838
theorem box12112_27_gram828_checked : box12112_27_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram827_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram828_run box12112_27_gram828_left_eq box12112_27_gram828_right_eq box12112_27_gram829_checked box12112_27_gram838_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
