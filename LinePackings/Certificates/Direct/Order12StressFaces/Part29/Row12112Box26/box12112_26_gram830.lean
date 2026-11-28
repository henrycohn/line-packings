module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram829_left.bind (run row12112Orientation.signs 2 0xb2632130))).map Grid.toRows)
private def box12112_26_gram830_run0 : Option (Grid 12) := box12112_26_gram830_run0Rows.map Grid.ofRows
private theorem box12112_26_gram830_run0_eq : (box12112_26_gram829_left.bind (run row12112Orientation.signs 2 0xb2632130)) = box12112_26_gram830_run0 := by decide +kernel

private theorem box12112_26_gram830_run : box12112_26_gram829_left.bind (run row12112Orientation.signs 2 0xb2632130) = box12112_26_gram830_run0 :=
  box12112_26_gram830_run0_eq

private def box12112_26_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram830_run0 0 0 3 6 (90857651920362) false).map Grid.toRows)
private def box12112_26_gram830_left : Option (Grid 12) := box12112_26_gram830_leftRows.map Grid.ofRows
private theorem box12112_26_gram830_left_eq : splitChild? row12112Orientation.signs box12112_26_gram830_run0 0 0 3 6 (90857651920362) false = box12112_26_gram830_left := by decide +kernel

private def box12112_26_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram830_run0 0 0 3 6 (90857651920362) true).map Grid.toRows)
private def box12112_26_gram830_right : Option (Grid 12) := box12112_26_gram830_rightRows.map Grid.ofRows
private theorem box12112_26_gram830_right_eq : splitChild? row12112Orientation.signs box12112_26_gram830_run0 0 0 3 6 (90857651920362) true = box12112_26_gram830_right := by decide +kernel

private def box12112_26_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram830_left.bind (run row12112Orientation.signs 12 0xb173b263b372b263b37272857563b2637263768365326132))).map Grid.toRows)
private def box12112_26_gram831_run0 : Option (Grid 12) := box12112_26_gram831_run0Rows.map Grid.ofRows
private theorem box12112_26_gram831_run0_eq : (box12112_26_gram830_left.bind (run row12112Orientation.signs 12 0xb173b263b372b263b37272857563b2637263768365326132)) = box12112_26_gram831_run0 := by decide +kernel

private theorem box12112_26_gram831_run : box12112_26_gram830_left.bind (run row12112Orientation.signs 12 0xb173b263b372b263b37272857563b2637263768365326132) = box12112_26_gram831_run0 :=
  box12112_26_gram831_run0_eq

private def box12112_26_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram831_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
private def box12112_26_gram831_left : Option (Grid 12) := box12112_26_gram831_leftRows.map Grid.ofRows
private theorem box12112_26_gram831_left_eq : splitChild? row12112Orientation.signs box12112_26_gram831_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram831_left := by decide +kernel

private def box12112_26_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram831_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
private def box12112_26_gram831_right : Option (Grid 12) := box12112_26_gram831_rightRows.map Grid.ofRows
private theorem box12112_26_gram831_right_eq : splitChild? row12112Orientation.signs box12112_26_gram831_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram831_right := by decide +kernel

private def box12112_26_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram831_left.bind (run row12112Orientation.signs 11 0xb263b372b362b263b372b362b263b372b263b372b362))).map Grid.toRows)
private def box12112_26_gram832_run0 : Option (Grid 12) := box12112_26_gram832_run0Rows.map Grid.ofRows
private theorem box12112_26_gram832_run0_eq : (box12112_26_gram831_left.bind (run row12112Orientation.signs 11 0xb263b372b362b263b372b362b263b372b263b372b362)) = box12112_26_gram832_run0 := by decide +kernel

private theorem box12112_26_gram832_run : box12112_26_gram831_left.bind (run row12112Orientation.signs 11 0xb263b372b362b263b372b362b263b372b263b372b362) = box12112_26_gram832_run0 :=
  box12112_26_gram832_run0_eq

private def box12112_26_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram832_run0 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram832_left : Option (Grid 12) := box12112_26_gram832_leftRows.map Grid.ofRows
private theorem box12112_26_gram832_left_eq : splitChild? row12112Orientation.signs box12112_26_gram832_run0 0 0 2 3 (40203911896087) false = box12112_26_gram832_left := by decide +kernel

private def box12112_26_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram832_run0 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram832_right : Option (Grid 12) := box12112_26_gram832_rightRows.map Grid.ofRows
private theorem box12112_26_gram832_right_eq : splitChild? row12112Orientation.signs box12112_26_gram832_run0 0 0 2 3 (40203911896087) true = box12112_26_gram832_right := by decide +kernel

private def box12112_26_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram832_left.bind (run row12112Orientation.signs 32 0x51bab1a5b1838153b3728152b53251323251532151ba7285a16582b3b5327532b132a1325132a6b872b3b8738673b26376b2b372b362a352a6327632a3b853b8a2b8a3b6a8b5a285728572b3b873b563b263b372b362b5327532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130))).map Grid.toRows)
private def box12112_26_gram833_run0 : Option (Grid 12) := box12112_26_gram833_run0Rows.map Grid.ofRows
private theorem box12112_26_gram833_run0_eq : (box12112_26_gram832_left.bind (run row12112Orientation.signs 32 0x51bab1a5b1838153b3728152b53251323251532151ba7285a16582b3b5327532b132a1325132a6b872b3b8738673b26376b2b372b362a352a6327632a3b853b8a2b8a3b6a8b5a285728572b3b873b563b263b372b362b5327532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130)) = box12112_26_gram833_run0 := by decide +kernel

private def box12112_26_gram833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram833_run0.bind (run row12112Orientation.signs 31 0x51bab1a5b1838153b3728152b53251323251532151ba7285a16582b3b5327532b132a1325132a6b872b3b8738673b26376b2b372b362a352a6327632a3b8))).map Grid.toRows)
private def box12112_26_gram833_run32 : Option (Grid 12) := box12112_26_gram833_run32Rows.map Grid.ofRows
private theorem box12112_26_gram833_run32_eq : (box12112_26_gram833_run0.bind (run row12112Orientation.signs 31 0x51bab1a5b1838153b3728152b53251323251532151ba7285a16582b3b5327532b132a1325132a6b872b3b8738673b26376b2b372b362a352a6327632a3b8)) = box12112_26_gram833_run32 := by decide +kernel

private theorem box12112_26_gram833_run : box12112_26_gram832_left.bind (run row12112Orientation.signs 63 0x51bab1a5b1838153b3728152b53251323251532151ba7285a16582b3b5327532b132a1325132a6b872b3b8738673b26376b2b372b362a352a6327632a3b853b8a2b8a3b6a8b5a285728572b3b873b563b263b372b362b5327532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130) = box12112_26_gram833_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x51bab1a5b1838153b3728152b53251323251532151ba7285a16582b3b5327532b132a1325132a6b872b3b8738673b26376b2b372b362a352a6327632a3b853b8a2b8a3b6a8b5a285728572b3b873b563b263b372b362b5327532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130 box12112_26_gram833_run0_eq (box12112_26_gram833_run32_eq)

def box12112_26_gram833 : Tree 12 := .close 63 0x51bab1a5b1838153b3728152b53251323251532151ba7285a16582b3b5327532b132a1325132a6b872b3b8738673b26376b2b372b362a352a6327632a3b853b8a2b8a3b6a8b5a285728572b3b873b563b263b372b362b5327532728572b3b263b372b3627532728572b372837563b2635163b372b3625162653261322130
private theorem box12112_26_gram833_checked : box12112_26_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram832_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram833_run (by decide +kernel)

private def box12112_26_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram832_right.bind (run row12112Orientation.signs 29 0xb263b372b362b263b372b362b263b372b263b372b36292717285b263b3727532713272859162815275325132927172857283b263516351622130))).map Grid.toRows)
private def box12112_26_gram834_run0 : Option (Grid 12) := box12112_26_gram834_run0Rows.map Grid.ofRows
private theorem box12112_26_gram834_run0_eq : (box12112_26_gram832_right.bind (run row12112Orientation.signs 29 0xb263b372b362b263b372b362b263b372b263b372b36292717285b263b3727532713272859162815275325132927172857283b263516351622130)) = box12112_26_gram834_run0 := by decide +kernel

private theorem box12112_26_gram834_run : box12112_26_gram832_right.bind (run row12112Orientation.signs 29 0xb263b372b362b263b372b362b263b372b263b372b36292717285b263b3727532713272859162815275325132927172857283b263516351622130) = box12112_26_gram834_run0 :=
  box12112_26_gram834_run0_eq

private def box12112_26_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram834_run0 0 0 3 6 (79065890324188) false).map Grid.toRows)
private def box12112_26_gram834_left : Option (Grid 12) := box12112_26_gram834_leftRows.map Grid.ofRows
private theorem box12112_26_gram834_left_eq : splitChild? row12112Orientation.signs box12112_26_gram834_run0 0 0 3 6 (79065890324188) false = box12112_26_gram834_left := by decide +kernel

private def box12112_26_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram834_run0 0 0 3 6 (79065890324188) true).map Grid.toRows)
private def box12112_26_gram834_right : Option (Grid 12) := box12112_26_gram834_rightRows.map Grid.ofRows
private theorem box12112_26_gram834_right_eq : splitChild? row12112Orientation.signs box12112_26_gram834_run0 0 0 3 6 (79065890324188) true = box12112_26_gram834_right := by decide +kernel

private def box12112_26_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram834_left.bind (run row12112Orientation.signs 29 0x7285a3b67563b263a6b276b2b372b362a2b8a8b57285b873b5637563b26376b2b372728572b3b372b3627563b26376b2b372b362b26365326132))).map Grid.toRows)
private def box12112_26_gram835_run0 : Option (Grid 12) := box12112_26_gram835_run0Rows.map Grid.ofRows
private theorem box12112_26_gram835_run0_eq : (box12112_26_gram834_left.bind (run row12112Orientation.signs 29 0x7285a3b67563b263a6b276b2b372b362a2b8a8b57285b873b5637563b26376b2b372728572b3b372b3627563b26376b2b372b362b26365326132)) = box12112_26_gram835_run0 := by decide +kernel

private theorem box12112_26_gram835_run : box12112_26_gram834_left.bind (run row12112Orientation.signs 29 0x7285a3b67563b263a6b276b2b372b362a2b8a8b57285b873b5637563b26376b2b372728572b3b372b3627563b26376b2b372b362b26365326132) = box12112_26_gram835_run0 :=
  box12112_26_gram835_run0_eq

private def box12112_26_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram835_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram835_left : Option (Grid 12) := box12112_26_gram835_leftRows.map Grid.ofRows
private theorem box12112_26_gram835_left_eq : splitChild? row12112Orientation.signs box12112_26_gram835_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram835_left := by decide +kernel

private def box12112_26_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram835_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram835_right : Option (Grid 12) := box12112_26_gram835_rightRows.map Grid.ofRows
private theorem box12112_26_gram835_right_eq : splitChild? row12112Orientation.signs box12112_26_gram835_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram835_right := by decide +kernel

private def box12112_26_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram835_left.bind (run row12112Orientation.signs 32 0x51bab1a5a165a194a6b3b5a3b563b37291726532b132a321532151baa3b87285a194b873b563756376b2b3729172b362b13271325120a8b5a285728575837283b873b563b26353825082b372b362a152))).map Grid.toRows)
private def box12112_26_gram836_run0 : Option (Grid 12) := box12112_26_gram836_run0Rows.map Grid.ofRows
private theorem box12112_26_gram836_run0_eq : (box12112_26_gram835_left.bind (run row12112Orientation.signs 32 0x51bab1a5a165a194a6b3b5a3b563b37291726532b132a321532151baa3b87285a194b873b563756376b2b3729172b362b13271325120a8b5a285728575837283b873b563b26353825082b372b362a152)) = box12112_26_gram836_run0 := by decide +kernel

private def box12112_26_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram836_run0.bind (run row12112Orientation.signs 8 0x51bab1a5a165a194a6b3b5a3b563b372))).map Grid.toRows)
private def box12112_26_gram836_run32 : Option (Grid 12) := box12112_26_gram836_run32Rows.map Grid.ofRows
private theorem box12112_26_gram836_run32_eq : (box12112_26_gram836_run0.bind (run row12112Orientation.signs 8 0x51bab1a5a165a194a6b3b5a3b563b372)) = box12112_26_gram836_run32 := by decide +kernel

private theorem box12112_26_gram836_run : box12112_26_gram835_left.bind (run row12112Orientation.signs 40 0x51bab1a5a165a194a6b3b5a3b563b37291726532b132a321532151baa3b87285a194b873b563756376b2b3729172b362b13271325120a8b5a285728575837283b873b563b26353825082b372b362a152) = box12112_26_gram836_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51bab1a5a165a194a6b3b5a3b563b37291726532b132a321532151baa3b87285a194b873b563756376b2b3729172b362b13271325120a8b5a285728575837283b873b563b26353825082b372b362a152 box12112_26_gram836_run0_eq (box12112_26_gram836_run32_eq)

def box12112_26_gram836 : Tree 12 := .close 40 0x51bab1a5a165a194a6b3b5a3b563b37291726532b132a321532151baa3b87285a194b873b563756376b2b3729172b362b13271325120a8b5a285728575837283b873b563b26353825082b372b362a152
private theorem box12112_26_gram836_checked : box12112_26_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram835_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram836_run (by decide +kernel)

private def box12112_26_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram835_right.bind (run row12112Orientation.signs 32 0xa19491838153a1b293628152b1329271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a15265327132532151baa2b8a8b5a19472b3b873b563b263b3729172b362a152b1327132a2b8728572b3b873))).map Grid.toRows)
private def box12112_26_gram837_run0 : Option (Grid 12) := box12112_26_gram837_run0Rows.map Grid.ofRows
private theorem box12112_26_gram837_run0_eq : (box12112_26_gram835_right.bind (run row12112Orientation.signs 32 0xa19491838153a1b293628152b1329271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a15265327132532151baa2b8a8b5a19472b3b873b563b263b3729172b362a152b1327132a2b8728572b3b873)) = box12112_26_gram837_run0 := by decide +kernel

private def box12112_26_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram837_run0.bind (run row12112Orientation.signs 14 0xa19491838153a1b293628152b1329271a2513251a941532151baa2b8))).map Grid.toRows)
private def box12112_26_gram837_run32 : Option (Grid 12) := box12112_26_gram837_run32Rows.map Grid.ofRows
private theorem box12112_26_gram837_run32_eq : (box12112_26_gram837_run0.bind (run row12112Orientation.signs 14 0xa19491838153a1b293628152b1329271a2513251a941532151baa2b8)) = box12112_26_gram837_run32 := by decide +kernel

private theorem box12112_26_gram837_run : box12112_26_gram835_right.bind (run row12112Orientation.signs 46 0xa19491838153a1b293628152b1329271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a15265327132532151baa2b8a8b5a19472b3b873b563b263b3729172b362a152b1327132a2b8728572b3b873) = box12112_26_gram837_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xa19491838153a1b293628152b1329271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a15265327132532151baa2b8a8b5a19472b3b873b563b263b3729172b362a152b1327132a2b8728572b3b873 box12112_26_gram837_run0_eq (box12112_26_gram837_run32_eq)

def box12112_26_gram837 : Tree 12 := .close 46 0xa19491838153a1b293628152b1329271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a15265327132532151baa2b8a8b5a19472b3b873b563b263b3729172b362a152b1327132a2b8728572b3b873
private theorem box12112_26_gram837_checked : box12112_26_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram835_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram837_run (by decide +kernel)

def box12112_26_gram835 : Tree 12 := .split 29 0x7285a3b67563b263a6b276b2b372b362a2b8a8b57285b873b5637563b26376b2b372728572b3b372b3627563b26376b2b372b362b26365326132 2 8 (-152183712950926) box12112_26_gram836 box12112_26_gram837
private theorem box12112_26_gram835_checked : box12112_26_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram834_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram835_run box12112_26_gram835_left_eq box12112_26_gram835_right_eq box12112_26_gram836_checked box12112_26_gram837_checked

private def box12112_26_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram834_right.bind (run row12112Orientation.signs 32 0xb194b18391838153b372b4324391425132515321b98051ba93b654969586728591a4a19480b3b583b183b8738673b5637563b2638163b06376b2b3729172b3629062a15276326532b13271325132b98053b8a2b89286a8b5728586b372b380b3b8738673b5637563b263b06376b2b372b362b06290627632653261326032))).map Grid.toRows)
private def box12112_26_gram838_run0 : Option (Grid 12) := box12112_26_gram838_run0Rows.map Grid.ofRows
private theorem box12112_26_gram838_run0_eq : (box12112_26_gram834_right.bind (run row12112Orientation.signs 32 0xb194b18391838153b372b4324391425132515321b98051ba93b654969586728591a4a19480b3b583b183b8738673b5637563b2638163b06376b2b3729172b3629062a15276326532b13271325132b98053b8a2b89286a8b5728586b372b380b3b8738673b5637563b263b06376b2b372b362b06290627632653261326032)) = box12112_26_gram838_run0 := by decide +kernel

private def box12112_26_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram838_run0.bind (run row12112Orientation.signs 31 0xb194b18391838153b372b4324391425132515321b98051ba93b654969586728591a4a19480b3b583b183b8738673b5637563b2638163b06376b2b3729172))).map Grid.toRows)
private def box12112_26_gram838_run32 : Option (Grid 12) := box12112_26_gram838_run32Rows.map Grid.ofRows
private theorem box12112_26_gram838_run32_eq : (box12112_26_gram838_run0.bind (run row12112Orientation.signs 31 0xb194b18391838153b372b4324391425132515321b98051ba93b654969586728591a4a19480b3b583b183b8738673b5637563b2638163b06376b2b3729172)) = box12112_26_gram838_run32 := by decide +kernel

private theorem box12112_26_gram838_run : box12112_26_gram834_right.bind (run row12112Orientation.signs 63 0xb194b18391838153b372b4324391425132515321b98051ba93b654969586728591a4a19480b3b583b183b8738673b5637563b2638163b06376b2b3729172b3629062a15276326532b13271325132b98053b8a2b89286a8b5728586b372b380b3b8738673b5637563b263b06376b2b372b362b06290627632653261326032) = box12112_26_gram838_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0xb194b18391838153b372b4324391425132515321b98051ba93b654969586728591a4a19480b3b583b183b8738673b5637563b2638163b06376b2b3729172b3629062a15276326532b13271325132b98053b8a2b89286a8b5728586b372b380b3b8738673b5637563b263b06376b2b372b362b06290627632653261326032 box12112_26_gram838_run0_eq (box12112_26_gram838_run32_eq)

def box12112_26_gram838 : Tree 12 := .close 63 0xb194b18391838153b372b4324391425132515321b98051ba93b654969586728591a4a19480b3b583b183b8738673b5637563b2638163b06376b2b3729172b3629062a15276326532b13271325132b98053b8a2b89286a8b5728586b372b380b3b8738673b5637563b263b06376b2b372b362b06290627632653261326032
private theorem box12112_26_gram838_checked : box12112_26_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram834_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram838_run (by decide +kernel)

def box12112_26_gram834 : Tree 12 := .split 29 0xb263b372b362b263b372b362b263b372b263b372b36292717285b263b3727532713272859162815275325132927172857283b263516351622130 3 6 (79065890324188) box12112_26_gram835 box12112_26_gram838
private theorem box12112_26_gram834_checked : box12112_26_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram832_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram834_run box12112_26_gram834_left_eq box12112_26_gram834_right_eq box12112_26_gram835_checked box12112_26_gram838_checked

def box12112_26_gram832 : Tree 12 := .split 11 0xb263b372b362b263b372b362b263b372b263b372b362 2 3 (40203911896087) box12112_26_gram833 box12112_26_gram834
private theorem box12112_26_gram832_checked : box12112_26_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram831_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram832_run box12112_26_gram832_left_eq box12112_26_gram832_right_eq box12112_26_gram833_checked box12112_26_gram834_checked

private def box12112_26_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram831_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b582b1729172a152b832b532713251322130a2b832b6a8b582b372b37283b873b563b263b372b36232b672b3b263b372b362b263516351b2b372b172b3627283b563b263b3727285b263b372b362))).map Grid.toRows)
private def box12112_26_gram839_run0 : Option (Grid 12) := box12112_26_gram839_run0Rows.map Grid.ofRows
private theorem box12112_26_gram839_run0_eq : (box12112_26_gram831_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b582b1729172a152b832b532713251322130a2b832b6a8b582b372b37283b873b563b263b372b36232b672b3b263b372b362b263516351b2b372b172b3627283b563b263b3727285b263b372b362)) = box12112_26_gram839_run0 := by decide +kernel

private def box12112_26_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram839_run0.bind (run row12112Orientation.signs 10 0x51bab1a5a194b582b1729172a152b832b5327132))).map Grid.toRows)
private def box12112_26_gram839_run32 : Option (Grid 12) := box12112_26_gram839_run32Rows.map Grid.ofRows
private theorem box12112_26_gram839_run32_eq : (box12112_26_gram839_run0.bind (run row12112Orientation.signs 10 0x51bab1a5a194b582b1729172a152b832b5327132)) = box12112_26_gram839_run32 := by decide +kernel

private theorem box12112_26_gram839_run : box12112_26_gram831_right.bind (run row12112Orientation.signs 42 0x51bab1a5a194b582b1729172a152b832b532713251322130a2b832b6a8b582b372b37283b873b563b263b372b36232b672b3b263b372b362b263516351b2b372b172b3627283b563b263b3727285b263b372b362) = box12112_26_gram839_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51bab1a5a194b582b1729172a152b832b532713251322130a2b832b6a8b582b372b37283b873b563b263b372b36232b672b3b263b372b362b263516351b2b372b172b3627283b563b263b3727285b263b372b362 box12112_26_gram839_run0_eq (box12112_26_gram839_run32_eq)

def box12112_26_gram839 : Tree 12 := .close 42 0x51bab1a5a194b582b1729172a152b832b532713251322130a2b832b6a8b582b372b37283b873b563b263b372b36232b672b3b263b372b362b263516351b2b372b172b3627283b563b263b3727285b263b372b362
private theorem box12112_26_gram839_checked : box12112_26_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram831_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram839_run (by decide +kernel)

def box12112_26_gram831 : Tree 12 := .split 12 0xb173b263b372b263b37272857563b2637263768365326132 2 8 (-140865401964690) box12112_26_gram832 box12112_26_gram839
private theorem box12112_26_gram831_checked : box12112_26_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram830_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram831_run box12112_26_gram831_left_eq box12112_26_gram831_right_eq box12112_26_gram832_checked box12112_26_gram839_checked

private def box12112_26_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram830_right.bind (run row12112Orientation.signs 32 0x51baa1949172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b8737563b263b372728576b382b3b8737563b263516376b2b372b3625162b532653271326132213053b832b6728582b372b3b8737563b26376b2b372b36272b3b563b263b372b362b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_26_gram840_run0 : Option (Grid 12) := box12112_26_gram840_run0Rows.map Grid.ofRows
private theorem box12112_26_gram840_run0_eq : (box12112_26_gram830_right.bind (run row12112Orientation.signs 32 0x51baa1949172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b8737563b263b372728576b382b3b8737563b263516376b2b372b3625162b532653271326132213053b832b6728582b372b3b8737563b26376b2b372b36272b3b563b263b372b362b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_26_gram840_run0 := by decide +kernel

private def box12112_26_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram840_run0.bind (run row12112Orientation.signs 32 0x51baa1949172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b8737563b263b372728576b382b3b8737563b263516376b2b372b3625162b53265327132))).map Grid.toRows)
private def box12112_26_gram840_run32 : Option (Grid 12) := box12112_26_gram840_run32Rows.map Grid.ofRows
private theorem box12112_26_gram840_run32_eq : (box12112_26_gram840_run0.bind (run row12112Orientation.signs 32 0x51baa1949172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b8737563b263b372728576b382b3b8737563b263516376b2b372b3625162b53265327132)) = box12112_26_gram840_run32 := by decide +kernel

private def box12112_26_gram840_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram840_run32.bind (run row12112Orientation.signs 4 0x51baa1949172a152))).map Grid.toRows)
private def box12112_26_gram840_run64 : Option (Grid 12) := box12112_26_gram840_run64Rows.map Grid.ofRows
private theorem box12112_26_gram840_run64_eq : (box12112_26_gram840_run32.bind (run row12112Orientation.signs 4 0x51baa1949172a152)) = box12112_26_gram840_run64 := by decide +kernel

private theorem box12112_26_gram840_run : box12112_26_gram830_right.bind (run row12112Orientation.signs 68 0x51baa1949172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b8737563b263b372728576b382b3b8737563b263516376b2b372b3625162b532653271326132213053b832b6728582b372b3b8737563b26376b2b372b36272b3b563b263b372b362b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_26_gram840_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x51baa1949172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b8737563b263b372728576b382b3b8737563b263516376b2b372b3625162b532653271326132213053b832b6728582b372b3b8737563b26376b2b372b36272b3b563b263b372b362b263b372b36272857563b2637263b362b3877683b873b263b3626532 box12112_26_gram840_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x51baa1949172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b8737563b263b372728576b382b3b8737563b263516376b2b372b3625162b53265327132 box12112_26_gram840_run32_eq (box12112_26_gram840_run64_eq))

def box12112_26_gram840 : Tree 12 := .close 68 0x51baa1949172a152b532b132713251329271213053b8a2b832b6a8b5728582b372b3b583b8737563b263b372728576b382b3b8737563b263516376b2b372b3625162b532653271326132213053b832b6728582b372b3b8737563b26376b2b372b36272b3b563b263b372b362b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_26_gram840_checked : box12112_26_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram830_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram840_run (by decide +kernel)

def box12112_26_gram830 : Tree 12 := .split 2 0xb2632130 3 6 (90857651920362) box12112_26_gram831 box12112_26_gram840
theorem box12112_26_gram830_checked : box12112_26_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram829_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram830_run box12112_26_gram830_left_eq box12112_26_gram830_right_eq box12112_26_gram831_checked box12112_26_gram840_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
