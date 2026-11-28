module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11395_3_start : Option (Grid 12) := box11395_3_startRows.map Grid.ofRows
private theorem box11395_3_start_eq : (some (angleStart row11395Pattern row11395Cuts (204896190859312, 205265626766245))) = box11395_3_start := by decide +kernel

private def box11395_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_start.bind (run row11395Orientation.signs 9 0x70814031327081434381a184425381436372))).map Grid.toRows)
private def box11395_3_gram0_run0 : Option (Grid 12) := box11395_3_gram0_run0Rows.map Grid.ofRows
private theorem box11395_3_gram0_run0_eq : (box11395_3_start.bind (run row11395Orientation.signs 9 0x70814031327081434381a184425381436372)) = box11395_3_gram0_run0 := by decide +kernel

private theorem box11395_3_gram0_run : box11395_3_start.bind (run row11395Orientation.signs 9 0x70814031327081434381a184425381436372) = box11395_3_gram0_run0 :=
  box11395_3_gram0_run0_eq

private def box11395_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram0_run0 0 0 3 6 (51961886253140) false).map Grid.toRows)
private def box11395_3_gram0_left : Option (Grid 12) := box11395_3_gram0_leftRows.map Grid.ofRows
private theorem box11395_3_gram0_left_eq : splitChild? row11395Orientation.signs box11395_3_gram0_run0 0 0 3 6 (51961886253140) false = box11395_3_gram0_left := by decide +kernel

private def box11395_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram0_run0 0 0 3 6 (51961886253140) true).map Grid.toRows)
private def box11395_3_gram0_right : Option (Grid 12) := box11395_3_gram0_rightRows.map Grid.ofRows
private theorem box11395_3_gram0_right_eq : splitChild? row11395Orientation.signs box11395_3_gram0_run0 0 0 3 6 (51961886253140) true = box11395_3_gram0_right := by decide +kernel

private theorem box11395_3_gram1_run : box11395_3_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_3_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_3_gram0_left

private def box11395_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram0_left 0 0 3 6 (-24689984003412) false).map Grid.toRows)
private def box11395_3_gram1_left : Option (Grid 12) := box11395_3_gram1_leftRows.map Grid.ofRows
private theorem box11395_3_gram1_left_eq : splitChild? row11395Orientation.signs box11395_3_gram0_left 0 0 3 6 (-24689984003412) false = box11395_3_gram1_left := by decide +kernel

private def box11395_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram0_left 0 0 3 6 (-24689984003412) true).map Grid.toRows)
private def box11395_3_gram1_right : Option (Grid 12) := box11395_3_gram1_rightRows.map Grid.ofRows
private theorem box11395_3_gram1_right_eq : splitChild? row11395Orientation.signs box11395_3_gram0_left 0 0 3 6 (-24689984003412) true = box11395_3_gram1_right := by decide +kernel

private def box11395_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram1_left.bind (run row11395Orientation.signs 9 0xa276b2637653a17265326130213032767653))).map Grid.toRows)
private def box11395_3_gram2_run0 : Option (Grid 12) := box11395_3_gram2_run0Rows.map Grid.ofRows
private theorem box11395_3_gram2_run0_eq : (box11395_3_gram1_left.bind (run row11395Orientation.signs 9 0xa276b2637653a17265326130213032767653)) = box11395_3_gram2_run0 := by decide +kernel

private theorem box11395_3_gram2_run : box11395_3_gram1_left.bind (run row11395Orientation.signs 9 0xa276b2637653a17265326130213032767653) = box11395_3_gram2_run0 :=
  box11395_3_gram2_run0_eq

private def box11395_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram2_run0 0 0 2 3 (58232522921950) false).map Grid.toRows)
private def box11395_3_gram2_left : Option (Grid 12) := box11395_3_gram2_leftRows.map Grid.ofRows
private theorem box11395_3_gram2_left_eq : splitChild? row11395Orientation.signs box11395_3_gram2_run0 0 0 2 3 (58232522921950) false = box11395_3_gram2_left := by decide +kernel

private def box11395_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram2_run0 0 0 2 3 (58232522921950) true).map Grid.toRows)
private def box11395_3_gram2_right : Option (Grid 12) := box11395_3_gram2_rightRows.map Grid.ofRows
private theorem box11395_3_gram2_right_eq : splitChild? row11395Orientation.signs box11395_3_gram2_run0 0 0 2 3 (58232522921950) true = box11395_3_gram2_right := by decide +kernel

private def box11395_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram2_left.bind (run row11395Orientation.signs 32 0x6543653264324361326163212130321064b9b4a996b861a721a7a27663a57285a475a583865376537453645382534253ba726372a1726532b432743271326132a27143212130321021a7b276a2767285a365a5836573b263765382534253a582b372a3726372a17261728652645265327132432121304210321021a7b276a276728576538253a1726532a27182712130))).map Grid.toRows)
private def box11395_3_gram3_run0 : Option (Grid 12) := box11395_3_gram3_run0Rows.map Grid.ofRows
private theorem box11395_3_gram3_run0_eq : (box11395_3_gram2_left.bind (run row11395Orientation.signs 32 0x6543653264324361326163212130321064b9b4a996b861a721a7a27663a57285a475a583865376537453645382534253ba726372a1726532b432743271326132a27143212130321021a7b276a2767285a365a5836573b263765382534253a582b372a3726372a17261728652645265327132432121304210321021a7b276a276728576538253a1726532a27182712130)) = box11395_3_gram3_run0 := by decide +kernel

private def box11395_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram3_run0.bind (run row11395Orientation.signs 32 0x6543653264324361326163212130321064b9b4a996b861a721a7a27663a57285a475a583865376537453645382534253ba726372a1726532b432743271326132a27143212130321021a7b276a2767285))).map Grid.toRows)
private def box11395_3_gram3_run32 : Option (Grid 12) := box11395_3_gram3_run32Rows.map Grid.ofRows
private theorem box11395_3_gram3_run32_eq : (box11395_3_gram3_run0.bind (run row11395Orientation.signs 32 0x6543653264324361326163212130321064b9b4a996b861a721a7a27663a57285a475a583865376537453645382534253ba726372a1726532b432743271326132a27143212130321021a7b276a2767285)) = box11395_3_gram3_run32 := by decide +kernel

private def box11395_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram3_run32.bind (run row11395Orientation.signs 8 0x65436532643243613261632121303210))).map Grid.toRows)
private def box11395_3_gram3_run64 : Option (Grid 12) := box11395_3_gram3_run64Rows.map Grid.ofRows
private theorem box11395_3_gram3_run64_eq : (box11395_3_gram3_run32.bind (run row11395Orientation.signs 8 0x65436532643243613261632121303210)) = box11395_3_gram3_run64 := by decide +kernel

private theorem box11395_3_gram3_run : box11395_3_gram2_left.bind (run row11395Orientation.signs 72 0x6543653264324361326163212130321064b9b4a996b861a721a7a27663a57285a475a583865376537453645382534253ba726372a1726532b432743271326132a27143212130321021a7b276a2767285a365a5836573b263765382534253a582b372a3726372a17261728652645265327132432121304210321021a7b276a276728576538253a1726532a27182712130) = box11395_3_gram3_run64 :=
  run_from_eq row11395Orientation.signs 32 40 0x6543653264324361326163212130321064b9b4a996b861a721a7a27663a57285a475a583865376537453645382534253ba726372a1726532b432743271326132a27143212130321021a7b276a2767285a365a5836573b263765382534253a582b372a3726372a17261728652645265327132432121304210321021a7b276a276728576538253a1726532a27182712130 box11395_3_gram3_run0_eq (run_from_eq row11395Orientation.signs 32 8 0x6543653264324361326163212130321064b9b4a996b861a721a7a27663a57285a475a583865376537453645382534253ba726372a1726532b432743271326132a27143212130321021a7b276a2767285 box11395_3_gram3_run32_eq (box11395_3_gram3_run64_eq))

def box11395_3_gram3 : Tree 12 := .close 72 0x6543653264324361326163212130321064b9b4a996b861a721a7a27663a57285a475a583865376537453645382534253ba726372a1726532b432743271326132a27143212130321021a7b276a2767285a365a5836573b263765382534253a582b372a3726372a17261728652645265327132432121304210321021a7b276a276728576538253a1726532a27182712130
private theorem box11395_3_gram3_checked : box11395_3_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11395_3_gram3_run (by decide +kernel)

private def box11395_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_3_gram4_run0 : Option (Grid 12) := box11395_3_gram4_run0Rows.map Grid.ofRows
private theorem box11395_3_gram4_run0_eq : (box11395_3_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_3_gram4_run0 := by decide +kernel

private theorem box11395_3_gram4_run : box11395_3_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_3_gram4_run0 :=
  box11395_3_gram4_run0_eq

def box11395_3_gram4 : Tree 12 := .close 3 0x304140212130
private theorem box11395_3_gram4_checked : box11395_3_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_3_gram4_run (by decide +kernel)

def box11395_3_gram2 : Tree 12 := .split 9 0xa276b2637653a17265326130213032767653 2 3 (58232522921950) box11395_3_gram3 box11395_3_gram4
private theorem box11395_3_gram2_checked : box11395_3_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_3_gram2_run box11395_3_gram2_left_eq box11395_3_gram2_right_eq box11395_3_gram3_checked box11395_3_gram4_checked

private theorem box11395_3_gram5_run : box11395_3_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_3_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_3_gram1_right

private def box11395_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram1_right 0 0 2 3 (78600019285926) false).map Grid.toRows)
private def box11395_3_gram5_left : Option (Grid 12) := box11395_3_gram5_leftRows.map Grid.ofRows
private theorem box11395_3_gram5_left_eq : splitChild? row11395Orientation.signs box11395_3_gram1_right 0 0 2 3 (78600019285926) false = box11395_3_gram5_left := by decide +kernel

private def box11395_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram1_right 0 0 2 3 (78600019285926) true).map Grid.toRows)
private def box11395_3_gram5_right : Option (Grid 12) := box11395_3_gram5_rightRows.map Grid.ofRows
private theorem box11395_3_gram5_right_eq : splitChild? row11395Orientation.signs box11395_3_gram1_right 0 0 2 3 (78600019285926) true = box11395_3_gram5_right := by decide +kernel

private def box11395_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram5_left.bind (run row11395Orientation.signs 5 0x728582538273a1722130))).map Grid.toRows)
private def box11395_3_gram6_run0 : Option (Grid 12) := box11395_3_gram6_run0Rows.map Grid.ofRows
private theorem box11395_3_gram6_run0_eq : (box11395_3_gram5_left.bind (run row11395Orientation.signs 5 0x728582538273a1722130)) = box11395_3_gram6_run0 := by decide +kernel

private theorem box11395_3_gram6_run : box11395_3_gram5_left.bind (run row11395Orientation.signs 5 0x728582538273a1722130) = box11395_3_gram6_run0 :=
  box11395_3_gram6_run0_eq

private def box11395_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram6_run0 0 0 3 6 (13635951124864) false).map Grid.toRows)
private def box11395_3_gram6_left : Option (Grid 12) := box11395_3_gram6_leftRows.map Grid.ofRows
private theorem box11395_3_gram6_left_eq : splitChild? row11395Orientation.signs box11395_3_gram6_run0 0 0 3 6 (13635951124864) false = box11395_3_gram6_left := by decide +kernel

private def box11395_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram6_run0 0 0 3 6 (13635951124864) true).map Grid.toRows)
private def box11395_3_gram6_right : Option (Grid 12) := box11395_3_gram6_rightRows.map Grid.ofRows
private theorem box11395_3_gram6_right_eq : splitChild? row11395Orientation.signs box11395_3_gram6_run0 0 0 3 6 (13635951124864) true = box11395_3_gram6_right := by decide +kernel

private theorem box11395_3_gram7_run : box11395_3_gram6_left.bind (run row11395Orientation.signs 0 0x0) = box11395_3_gram6_left :=
  run_from_zero row11395Orientation.signs 0 box11395_3_gram6_left

private def box11395_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram6_left 0 0 2 3 (47714142221284) false).map Grid.toRows)
private def box11395_3_gram7_left : Option (Grid 12) := box11395_3_gram7_leftRows.map Grid.ofRows
private theorem box11395_3_gram7_left_eq : splitChild? row11395Orientation.signs box11395_3_gram6_left 0 0 2 3 (47714142221284) false = box11395_3_gram7_left := by decide +kernel

private def box11395_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram6_left 0 0 2 3 (47714142221284) true).map Grid.toRows)
private def box11395_3_gram7_right : Option (Grid 12) := box11395_3_gram7_rightRows.map Grid.ofRows
private theorem box11395_3_gram7_right_eq : splitChild? row11395Orientation.signs box11395_3_gram6_left 0 0 2 3 (47714142221284) true = box11395_3_gram7_right := by decide +kernel

private def box11395_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram7_left.bind (run row11395Orientation.signs 32 0x4031431040b84365b063b37264b9b4a9a475a583b263ba72b372b4807480a365a583b263b063b372703296b8b276a2767285a365a583a573865376538253a362645265326032a2712130))).map Grid.toRows)
private def box11395_3_gram8_run0 : Option (Grid 12) := box11395_3_gram8_run0Rows.map Grid.ofRows
private theorem box11395_3_gram8_run0_eq : (box11395_3_gram7_left.bind (run row11395Orientation.signs 32 0x4031431040b84365b063b37264b9b4a9a475a583b263ba72b372b4807480a365a583b263b063b372703296b8b276a2767285a365a583a573865376538253a362645265326032a2712130)) = box11395_3_gram8_run0 := by decide +kernel

private def box11395_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram8_run0.bind (run row11395Orientation.signs 5 0x4031431040b84365b063))).map Grid.toRows)
private def box11395_3_gram8_run32 : Option (Grid 12) := box11395_3_gram8_run32Rows.map Grid.ofRows
private theorem box11395_3_gram8_run32_eq : (box11395_3_gram8_run0.bind (run row11395Orientation.signs 5 0x4031431040b84365b063)) = box11395_3_gram8_run32 := by decide +kernel

private theorem box11395_3_gram8_run : box11395_3_gram7_left.bind (run row11395Orientation.signs 37 0x4031431040b84365b063b37264b9b4a9a475a583b263ba72b372b4807480a365a583b263b063b372703296b8b276a2767285a365a583a573865376538253a362645265326032a2712130) = box11395_3_gram8_run32 :=
  run_from_eq row11395Orientation.signs 32 5 0x4031431040b84365b063b37264b9b4a9a475a583b263ba72b372b4807480a365a583b263b063b372703296b8b276a2767285a365a583a573865376538253a362645265326032a2712130 box11395_3_gram8_run0_eq (box11395_3_gram8_run32_eq)

def box11395_3_gram8 : Tree 12 := .close 37 0x4031431040b84365b063b37264b9b4a9a475a583b263ba72b372b4807480a365a583b263b063b372703296b8b276a2767285a365a583a573865376538253a362645265326032a2712130
private theorem box11395_3_gram8_checked : box11395_3_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box11395_3_gram8_run (by decide +kernel)

private def box11395_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_3_gram9_run0 : Option (Grid 12) := box11395_3_gram9_run0Rows.map Grid.ofRows
private theorem box11395_3_gram9_run0_eq : (box11395_3_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_3_gram9_run0 := by decide +kernel

private theorem box11395_3_gram9_run : box11395_3_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_3_gram9_run0 :=
  box11395_3_gram9_run0_eq

def box11395_3_gram9 : Tree 12 := .close 3 0x304140212130
private theorem box11395_3_gram9_checked : box11395_3_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11395_3_gram9_run (by decide +kernel)

def box11395_3_gram7 : Tree 12 := .split 0 0x0 2 3 (47714142221284) box11395_3_gram8 box11395_3_gram9
private theorem box11395_3_gram7_checked : box11395_3_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box11395_3_gram7_run box11395_3_gram7_left_eq box11395_3_gram7_right_eq box11395_3_gram8_checked box11395_3_gram9_checked

private def box11395_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram6_right.bind (run row11395Orientation.signs 3 0xb27676536532))).map Grid.toRows)
private def box11395_3_gram10_run0 : Option (Grid 12) := box11395_3_gram10_run0Rows.map Grid.ofRows
private theorem box11395_3_gram10_run0_eq : (box11395_3_gram6_right.bind (run row11395Orientation.signs 3 0xb27676536532)) = box11395_3_gram10_run0 := by decide +kernel

private theorem box11395_3_gram10_run : box11395_3_gram6_right.bind (run row11395Orientation.signs 3 0xb27676536532) = box11395_3_gram10_run0 :=
  box11395_3_gram10_run0_eq

private def box11395_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram10_run0 0 0 2 3 (47714142221284) false).map Grid.toRows)
private def box11395_3_gram10_left : Option (Grid 12) := box11395_3_gram10_leftRows.map Grid.ofRows
private theorem box11395_3_gram10_left_eq : splitChild? row11395Orientation.signs box11395_3_gram10_run0 0 0 2 3 (47714142221284) false = box11395_3_gram10_left := by decide +kernel

private def box11395_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram10_run0 0 0 2 3 (47714142221284) true).map Grid.toRows)
private def box11395_3_gram10_right : Option (Grid 12) := box11395_3_gram10_rightRows.map Grid.ofRows
private theorem box11395_3_gram10_right_eq : splitChild? row11395Orientation.signs box11395_3_gram10_run0 0 0 2 3 (47714142221284) true = box11395_3_gram10_right := by decide +kernel

private def box11395_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram10_left.bind (run row11395Orientation.signs 32 0x64a884a6a486846586a464b3b4536453b3724310a4b943b840b8b475b563b263ba72b372b072a2717480b263b37270327285b26386538253b372645265327132))).map Grid.toRows)
private def box11395_3_gram11_run0 : Option (Grid 12) := box11395_3_gram11_run0Rows.map Grid.ofRows
private theorem box11395_3_gram11_run0_eq : (box11395_3_gram10_left.bind (run row11395Orientation.signs 32 0x64a884a6a486846586a464b3b4536453b3724310a4b943b840b8b475b563b263ba72b372b072a2717480b263b37270327285b26386538253b372645265327132)) = box11395_3_gram11_run0 := by decide +kernel

private theorem box11395_3_gram11_run : box11395_3_gram10_left.bind (run row11395Orientation.signs 32 0x64a884a6a486846586a464b3b4536453b3724310a4b943b840b8b475b563b263ba72b372b072a2717480b263b37270327285b26386538253b372645265327132) = box11395_3_gram11_run0 :=
  box11395_3_gram11_run0_eq

def box11395_3_gram11 : Tree 12 := .close 32 0x64a884a6a486846586a464b3b4536453b3724310a4b943b840b8b475b563b263ba72b372b072a2717480b263b37270327285b26386538253b372645265327132
private theorem box11395_3_gram11_checked : box11395_3_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box11395_3_gram11_run (by decide +kernel)

private def box11395_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram10_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_3_gram12_run0 : Option (Grid 12) := box11395_3_gram12_run0Rows.map Grid.ofRows
private theorem box11395_3_gram12_run0_eq : (box11395_3_gram10_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_3_gram12_run0 := by decide +kernel

private theorem box11395_3_gram12_run : box11395_3_gram10_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_3_gram12_run0 :=
  box11395_3_gram12_run0_eq

def box11395_3_gram12 : Tree 12 := .close 3 0x304140212130
private theorem box11395_3_gram12_checked : box11395_3_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box11395_3_gram12_run (by decide +kernel)

def box11395_3_gram10 : Tree 12 := .split 3 0xb27676536532 2 3 (47714142221284) box11395_3_gram11 box11395_3_gram12
private theorem box11395_3_gram10_checked : box11395_3_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box11395_3_gram10_run box11395_3_gram10_left_eq box11395_3_gram10_right_eq box11395_3_gram11_checked box11395_3_gram12_checked

def box11395_3_gram6 : Tree 12 := .split 5 0x728582538273a1722130 3 6 (13635951124864) box11395_3_gram7 box11395_3_gram10
private theorem box11395_3_gram6_checked : box11395_3_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box11395_3_gram6_run box11395_3_gram6_left_eq box11395_3_gram6_right_eq box11395_3_gram7_checked box11395_3_gram10_checked

private def box11395_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram5_right.bind (run row11395Orientation.signs 4 0x3041432140212130))).map Grid.toRows)
private def box11395_3_gram13_run0 : Option (Grid 12) := box11395_3_gram13_run0Rows.map Grid.ofRows
private theorem box11395_3_gram13_run0_eq : (box11395_3_gram5_right.bind (run row11395Orientation.signs 4 0x3041432140212130)) = box11395_3_gram13_run0 := by decide +kernel

private theorem box11395_3_gram13_run : box11395_3_gram5_right.bind (run row11395Orientation.signs 4 0x3041432140212130) = box11395_3_gram13_run0 :=
  box11395_3_gram13_run0_eq

def box11395_3_gram13 : Tree 12 := .close 4 0x3041432140212130
private theorem box11395_3_gram13_checked : box11395_3_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box11395_3_gram13_run (by decide +kernel)

def box11395_3_gram5 : Tree 12 := .split 0 0x0 2 3 (78600019285926) box11395_3_gram6 box11395_3_gram13
private theorem box11395_3_gram5_checked : box11395_3_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_3_gram5_run box11395_3_gram5_left_eq box11395_3_gram5_right_eq box11395_3_gram6_checked box11395_3_gram13_checked

def box11395_3_gram1 : Tree 12 := .split 0 0x0 3 6 (-24689984003412) box11395_3_gram2 box11395_3_gram5
private theorem box11395_3_gram1_checked : box11395_3_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_3_gram1_run box11395_3_gram1_left_eq box11395_3_gram1_right_eq box11395_3_gram2_checked box11395_3_gram5_checked

private theorem box11395_3_gram14_run : box11395_3_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_3_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_3_gram0_right

private def box11395_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram0_right 0 0 3 6 (128613756509692) false).map Grid.toRows)
private def box11395_3_gram14_left : Option (Grid 12) := box11395_3_gram14_leftRows.map Grid.ofRows
private theorem box11395_3_gram14_left_eq : splitChild? row11395Orientation.signs box11395_3_gram0_right 0 0 3 6 (128613756509692) false = box11395_3_gram14_left := by decide +kernel

private def box11395_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram0_right 0 0 3 6 (128613756509692) true).map Grid.toRows)
private def box11395_3_gram14_right : Option (Grid 12) := box11395_3_gram14_rightRows.map Grid.ofRows
private theorem box11395_3_gram14_right_eq : splitChild? row11395Orientation.signs box11395_3_gram0_right 0 0 3 6 (128613756509692) true = box11395_3_gram14_right := by decide +kernel

private theorem box11395_3_gram15_run : box11395_3_gram14_left.bind (run row11395Orientation.signs 0 0x0) = box11395_3_gram14_left :=
  run_from_zero row11395Orientation.signs 0 box11395_3_gram14_left

private def box11395_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram14_left 0 0 2 3 (78600019285926) false).map Grid.toRows)
private def box11395_3_gram15_left : Option (Grid 12) := box11395_3_gram15_leftRows.map Grid.ofRows
private theorem box11395_3_gram15_left_eq : splitChild? row11395Orientation.signs box11395_3_gram14_left 0 0 2 3 (78600019285926) false = box11395_3_gram15_left := by decide +kernel

private def box11395_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram14_left 0 0 2 3 (78600019285926) true).map Grid.toRows)
private def box11395_3_gram15_right : Option (Grid 12) := box11395_3_gram15_rightRows.map Grid.ofRows
private theorem box11395_3_gram15_right_eq : splitChild? row11395Orientation.signs box11395_3_gram14_left 0 0 2 3 (78600019285926) true = box11395_3_gram15_right := by decide +kernel

private def box11395_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram15_left.bind (run row11395Orientation.signs 5 0x65827285825386738273))).map Grid.toRows)
private def box11395_3_gram16_run0 : Option (Grid 12) := box11395_3_gram16_run0Rows.map Grid.ofRows
private theorem box11395_3_gram16_run0_eq : (box11395_3_gram15_left.bind (run row11395Orientation.signs 5 0x65827285825386738273)) = box11395_3_gram16_run0 := by decide +kernel

private theorem box11395_3_gram16_run : box11395_3_gram15_left.bind (run row11395Orientation.signs 5 0x65827285825386738273) = box11395_3_gram16_run0 :=
  box11395_3_gram16_run0_eq

private def box11395_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram16_run0 0 0 3 6 (90287821381416) false).map Grid.toRows)
private def box11395_3_gram16_left : Option (Grid 12) := box11395_3_gram16_leftRows.map Grid.ofRows
private theorem box11395_3_gram16_left_eq : splitChild? row11395Orientation.signs box11395_3_gram16_run0 0 0 3 6 (90287821381416) false = box11395_3_gram16_left := by decide +kernel

private def box11395_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram16_run0 0 0 3 6 (90287821381416) true).map Grid.toRows)
private def box11395_3_gram16_right : Option (Grid 12) := box11395_3_gram16_rightRows.map Grid.ofRows
private theorem box11395_3_gram16_right_eq : splitChild? row11395Orientation.signs box11395_3_gram16_run0 0 0 3 6 (90287821381416) true = box11395_3_gram16_right := by decide +kernel

private def box11395_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram16_left.bind (run row11395Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532))).map Grid.toRows)
private def box11395_3_gram17_run0 : Option (Grid 12) := box11395_3_gram17_run0Rows.map Grid.ofRows
private theorem box11395_3_gram17_run0_eq : (box11395_3_gram16_left.bind (run row11395Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532)) = box11395_3_gram17_run0 := by decide +kernel

private theorem box11395_3_gram17_run : box11395_3_gram16_left.bind (run row11395Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532) = box11395_3_gram17_run0 :=
  box11395_3_gram17_run0_eq

private def box11395_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram17_run0 0 0 2 3 (47714142221284) false).map Grid.toRows)
private def box11395_3_gram17_left : Option (Grid 12) := box11395_3_gram17_leftRows.map Grid.ofRows
private theorem box11395_3_gram17_left_eq : splitChild? row11395Orientation.signs box11395_3_gram17_run0 0 0 2 3 (47714142221284) false = box11395_3_gram17_left := by decide +kernel

private def box11395_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram17_run0 0 0 2 3 (47714142221284) true).map Grid.toRows)
private def box11395_3_gram17_right : Option (Grid 12) := box11395_3_gram17_rightRows.map Grid.ofRows
private theorem box11395_3_gram17_right_eq : splitChild? row11395Orientation.signs box11395_3_gram17_run0 0 0 2 3 (47714142221284) true = box11395_3_gram17_right := by decide +kernel

private def box11395_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram17_left.bind (run row11395Orientation.signs 32 0x50b45064605465b364b350b35073b4536453b54370b2b072b532b4324031431064b843b840b8b08480b3b263b4534253b372b072b5324031b480431040b8b084b263b372b0727032b4807285b263b0638253b3726532))).map Grid.toRows)
private def box11395_3_gram18_run0 : Option (Grid 12) := box11395_3_gram18_run0Rows.map Grid.ofRows
private theorem box11395_3_gram18_run0_eq : (box11395_3_gram17_left.bind (run row11395Orientation.signs 32 0x50b45064605465b364b350b35073b4536453b54370b2b072b532b4324031431064b843b840b8b08480b3b263b4534253b372b072b5324031b480431040b8b084b263b372b0727032b4807285b263b0638253b3726532)) = box11395_3_gram18_run0 := by decide +kernel

private def box11395_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram18_run0.bind (run row11395Orientation.signs 11 0x50b45064605465b364b350b35073b4536453b54370b2))).map Grid.toRows)
private def box11395_3_gram18_run32 : Option (Grid 12) := box11395_3_gram18_run32Rows.map Grid.ofRows
private theorem box11395_3_gram18_run32_eq : (box11395_3_gram18_run0.bind (run row11395Orientation.signs 11 0x50b45064605465b364b350b35073b4536453b54370b2)) = box11395_3_gram18_run32 := by decide +kernel

private theorem box11395_3_gram18_run : box11395_3_gram17_left.bind (run row11395Orientation.signs 43 0x50b45064605465b364b350b35073b4536453b54370b2b072b532b4324031431064b843b840b8b08480b3b263b4534253b372b072b5324031b480431040b8b084b263b372b0727032b4807285b263b0638253b3726532) = box11395_3_gram18_run32 :=
  run_from_eq row11395Orientation.signs 32 11 0x50b45064605465b364b350b35073b4536453b54370b2b072b532b4324031431064b843b840b8b08480b3b263b4534253b372b072b5324031b480431040b8b084b263b372b0727032b4807285b263b0638253b3726532 box11395_3_gram18_run0_eq (box11395_3_gram18_run32_eq)

def box11395_3_gram18 : Tree 12 := .close 43 0x50b45064605465b364b350b35073b4536453b54370b2b072b532b4324031431064b843b840b8b08480b3b263b4534253b372b072b5324031b480431040b8b084b263b372b0727032b4807285b263b0638253b3726532
private theorem box11395_3_gram18_checked : box11395_3_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box11395_3_gram18_run (by decide +kernel)

private def box11395_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_3_gram19_run0 : Option (Grid 12) := box11395_3_gram19_run0Rows.map Grid.ofRows
private theorem box11395_3_gram19_run0_eq : (box11395_3_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_3_gram19_run0 := by decide +kernel

private theorem box11395_3_gram19_run : box11395_3_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_3_gram19_run0 :=
  box11395_3_gram19_run0_eq

def box11395_3_gram19 : Tree 12 := .close 3 0x304140212130
private theorem box11395_3_gram19_checked : box11395_3_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box11395_3_gram19_run (by decide +kernel)

def box11395_3_gram17 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532 2 3 (47714142221284) box11395_3_gram18 box11395_3_gram19
private theorem box11395_3_gram17_checked : box11395_3_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box11395_3_gram17_run box11395_3_gram17_left_eq box11395_3_gram17_right_eq box11395_3_gram18_checked box11395_3_gram19_checked

private def box11395_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram16_right.bind (run row11395Orientation.signs 3 0xb27676537632))).map Grid.toRows)
private def box11395_3_gram20_run0 : Option (Grid 12) := box11395_3_gram20_run0Rows.map Grid.ofRows
private theorem box11395_3_gram20_run0_eq : (box11395_3_gram16_right.bind (run row11395Orientation.signs 3 0xb27676537632)) = box11395_3_gram20_run0 := by decide +kernel

private theorem box11395_3_gram20_run : box11395_3_gram16_right.bind (run row11395Orientation.signs 3 0xb27676537632) = box11395_3_gram20_run0 :=
  box11395_3_gram20_run0_eq

private def box11395_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram20_run0 0 0 2 3 (47714142221284) false).map Grid.toRows)
private def box11395_3_gram20_left : Option (Grid 12) := box11395_3_gram20_leftRows.map Grid.ofRows
private theorem box11395_3_gram20_left_eq : splitChild? row11395Orientation.signs box11395_3_gram20_run0 0 0 2 3 (47714142221284) false = box11395_3_gram20_left := by decide +kernel

private def box11395_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram20_run0 0 0 2 3 (47714142221284) true).map Grid.toRows)
private def box11395_3_gram20_right : Option (Grid 12) := box11395_3_gram20_rightRows.map Grid.ofRows
private theorem box11395_3_gram20_right_eq : splitChild? row11395Orientation.signs box11395_3_gram20_run0 0 0 2 3 (47714142221284) true = box11395_3_gram20_right := by decide +kernel

private def box11395_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram20_left.bind (run row11395Orientation.signs 9 0x32b6b273b372b3627285b2638253b372b362))).map Grid.toRows)
private def box11395_3_gram21_run0 : Option (Grid 12) := box11395_3_gram21_run0Rows.map Grid.ofRows
private theorem box11395_3_gram21_run0_eq : (box11395_3_gram20_left.bind (run row11395Orientation.signs 9 0x32b6b273b372b3627285b2638253b372b362)) = box11395_3_gram21_run0 := by decide +kernel

private theorem box11395_3_gram21_run : box11395_3_gram20_left.bind (run row11395Orientation.signs 9 0x32b6b273b372b3627285b2638253b372b362) = box11395_3_gram21_run0 :=
  box11395_3_gram21_run0_eq

def box11395_3_gram21 : Tree 12 := .close 9 0x32b6b273b372b3627285b2638253b372b362
private theorem box11395_3_gram21_checked : box11395_3_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box11395_3_gram21_run (by decide +kernel)

private def box11395_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram20_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_3_gram22_run0 : Option (Grid 12) := box11395_3_gram22_run0Rows.map Grid.ofRows
private theorem box11395_3_gram22_run0_eq : (box11395_3_gram20_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_3_gram22_run0 := by decide +kernel

private theorem box11395_3_gram22_run : box11395_3_gram20_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_3_gram22_run0 :=
  box11395_3_gram22_run0_eq

def box11395_3_gram22 : Tree 12 := .close 3 0x304140212130
private theorem box11395_3_gram22_checked : box11395_3_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box11395_3_gram22_run (by decide +kernel)

def box11395_3_gram20 : Tree 12 := .split 3 0xb27676537632 2 3 (47714142221284) box11395_3_gram21 box11395_3_gram22
private theorem box11395_3_gram20_checked : box11395_3_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box11395_3_gram20_run box11395_3_gram20_left_eq box11395_3_gram20_right_eq box11395_3_gram21_checked box11395_3_gram22_checked

def box11395_3_gram16 : Tree 12 := .split 5 0x65827285825386738273 3 6 (90287821381416) box11395_3_gram17 box11395_3_gram20
private theorem box11395_3_gram16_checked : box11395_3_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box11395_3_gram16_run box11395_3_gram16_left_eq box11395_3_gram16_right_eq box11395_3_gram17_checked box11395_3_gram20_checked

private def box11395_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram15_right.bind (run row11395Orientation.signs 4 0x3041432140212130))).map Grid.toRows)
private def box11395_3_gram23_run0 : Option (Grid 12) := box11395_3_gram23_run0Rows.map Grid.ofRows
private theorem box11395_3_gram23_run0_eq : (box11395_3_gram15_right.bind (run row11395Orientation.signs 4 0x3041432140212130)) = box11395_3_gram23_run0 := by decide +kernel

private theorem box11395_3_gram23_run : box11395_3_gram15_right.bind (run row11395Orientation.signs 4 0x3041432140212130) = box11395_3_gram23_run0 :=
  box11395_3_gram23_run0_eq

def box11395_3_gram23 : Tree 12 := .close 4 0x3041432140212130
private theorem box11395_3_gram23_checked : box11395_3_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box11395_3_gram23_run (by decide +kernel)

def box11395_3_gram15 : Tree 12 := .split 0 0x0 2 3 (78600019285926) box11395_3_gram16 box11395_3_gram23
private theorem box11395_3_gram15_checked : box11395_3_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box11395_3_gram15_run box11395_3_gram15_left_eq box11395_3_gram15_right_eq box11395_3_gram16_checked box11395_3_gram23_checked

private def box11395_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram14_right.bind (run row11395Orientation.signs 1 0x6453))).map Grid.toRows)
private def box11395_3_gram24_run0 : Option (Grid 12) := box11395_3_gram24_run0Rows.map Grid.ofRows
private theorem box11395_3_gram24_run0_eq : (box11395_3_gram14_right.bind (run row11395Orientation.signs 1 0x6453)) = box11395_3_gram24_run0 := by decide +kernel

private theorem box11395_3_gram24_run : box11395_3_gram14_right.bind (run row11395Orientation.signs 1 0x6453) = box11395_3_gram24_run0 :=
  box11395_3_gram24_run0_eq

private def box11395_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram24_run0 0 0 2 3 (78600019285926) false).map Grid.toRows)
private def box11395_3_gram24_left : Option (Grid 12) := box11395_3_gram24_leftRows.map Grid.ofRows
private theorem box11395_3_gram24_left_eq : splitChild? row11395Orientation.signs box11395_3_gram24_run0 0 0 2 3 (78600019285926) false = box11395_3_gram24_left := by decide +kernel

private def box11395_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram24_run0 0 0 2 3 (78600019285926) true).map Grid.toRows)
private def box11395_3_gram24_right : Option (Grid 12) := box11395_3_gram24_rightRows.map Grid.ofRows
private theorem box11395_3_gram24_right_eq : splitChild? row11395Orientation.signs box11395_3_gram24_run0 0 0 2 3 (78600019285926) true = box11395_3_gram24_right := by decide +kernel

private def box11395_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram24_left.bind (run row11395Orientation.signs 4 0x7285825382736032))).map Grid.toRows)
private def box11395_3_gram25_run0 : Option (Grid 12) := box11395_3_gram25_run0Rows.map Grid.ofRows
private theorem box11395_3_gram25_run0_eq : (box11395_3_gram24_left.bind (run row11395Orientation.signs 4 0x7285825382736032)) = box11395_3_gram25_run0 := by decide +kernel

private theorem box11395_3_gram25_run : box11395_3_gram24_left.bind (run row11395Orientation.signs 4 0x7285825382736032) = box11395_3_gram25_run0 :=
  box11395_3_gram25_run0_eq

private def box11395_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram25_run0 0 0 3 6 (166939691637968) false).map Grid.toRows)
private def box11395_3_gram25_left : Option (Grid 12) := box11395_3_gram25_leftRows.map Grid.ofRows
private theorem box11395_3_gram25_left_eq : splitChild? row11395Orientation.signs box11395_3_gram25_run0 0 0 3 6 (166939691637968) false = box11395_3_gram25_left := by decide +kernel

private def box11395_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_3_gram25_run0 0 0 3 6 (166939691637968) true).map Grid.toRows)
private def box11395_3_gram25_right : Option (Grid 12) := box11395_3_gram25_rightRows.map Grid.ofRows
private theorem box11395_3_gram25_right_eq : splitChild? row11395Orientation.signs box11395_3_gram25_run0 0 0 3 6 (166939691637968) true = box11395_3_gram25_right := by decide +kernel

private def box11395_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram25_left.bind (run row11395Orientation.signs 32 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b27672858475b08460848653765374538253425365324031ba8074806430431064b840b832b6b486b0846084b372a06240316430431040b8a286b086b27676857285b084608486537653825365324031b4806480431064b840b832b6b086b0637063b372b27676858653765364526532b480b0636582b372b362b276867376537632))).map Grid.toRows)
private def box11395_3_gram26_run0 : Option (Grid 12) := box11395_3_gram26_run0Rows.map Grid.ofRows
private theorem box11395_3_gram26_run0_eq : (box11395_3_gram25_left.bind (run row11395Orientation.signs 32 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b27672858475b08460848653765374538253425365324031ba8074806430431064b840b832b6b486b0846084b372a06240316430431040b8a286b086b27676857285b084608486537653825365324031b4806480431064b840b832b6b086b0637063b372b27676858653765364526532b480b0636582b372b362b276867376537632)) = box11395_3_gram26_run0 := by decide +kernel

private def box11395_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram26_run0.bind (run row11395Orientation.signs 32 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b27672858475b08460848653765374538253425365324031ba8074806430431064b840b832b6b486b0846084b372a06240316430431040b8a286b086b27676857285))).map Grid.toRows)
private def box11395_3_gram26_run32 : Option (Grid 12) := box11395_3_gram26_run32Rows.map Grid.ofRows
private theorem box11395_3_gram26_run32_eq : (box11395_3_gram26_run0.bind (run row11395Orientation.signs 32 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b27672858475b08460848653765374538253425365324031ba8074806430431064b840b832b6b486b0846084b372a06240316430431040b8a286b086b27676857285)) = box11395_3_gram26_run32 := by decide +kernel

private def box11395_3_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram26_run32.bind (run row11395Orientation.signs 32 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b276))).map Grid.toRows)
private def box11395_3_gram26_run64 : Option (Grid 12) := box11395_3_gram26_run64Rows.map Grid.ofRows
private theorem box11395_3_gram26_run64_eq : (box11395_3_gram26_run32.bind (run row11395Orientation.signs 32 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b276)) = box11395_3_gram26_run64 := by decide +kernel

private def box11395_3_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram26_run64.bind (run row11395Orientation.signs 16 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031))).map Grid.toRows)
private def box11395_3_gram26_run96 : Option (Grid 12) := box11395_3_gram26_run96Rows.map Grid.ofRows
private theorem box11395_3_gram26_run96_eq : (box11395_3_gram26_run64.bind (run row11395Orientation.signs 16 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031)) = box11395_3_gram26_run96 := by decide +kernel

private theorem box11395_3_gram26_run : box11395_3_gram25_left.bind (run row11395Orientation.signs 112 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b27672858475b08460848653765374538253425365324031ba8074806430431064b840b832b6b486b0846084b372a06240316430431040b8a286b086b27676857285b084608486537653825365324031b4806480431064b840b832b6b086b0637063b372b27676858653765364526532b480b0636582b372b362b276867376537632) = box11395_3_gram26_run96 :=
  run_from_eq row11395Orientation.signs 32 80 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b27672858475b08460848653765374538253425365324031ba8074806430431064b840b832b6b486b0846084b372a06240316430431040b8a286b086b27676857285b084608486537653825365324031b4806480431064b840b832b6b086b0637063b372b27676858653765364526532b480b0636582b372b362b276867376537632 box11395_3_gram26_run0_eq (run_from_eq row11395Orientation.signs 32 48 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b27672858475b08460848653765374538253425365324031ba8074806430431064b840b832b6b486b0846084b372a06240316430431040b8a286b086b27676857285 box11395_3_gram26_run32_eq (run_from_eq row11395Orientation.signs 32 16 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b276 box11395_3_gram26_run64_eq (box11395_3_gram26_run96_eq)))

def box11395_3_gram26 : Tree 12 := .close 112 0x20b6b286b086b28586b4b0846084b864b573b563865382538043b37265324031b36032406430431064b840b832b642a6b486b086b27672858475b084608486537653745382534253b37265324031324064304310a4b964b840b8b486b086b27672858475b08460848653765374538253425365324031ba8074806430431064b840b832b6b486b0846084b372a06240316430431040b8a286b086b27676857285b084608486537653825365324031b4806480431064b840b832b6b086b0637063b372b27676858653765364526532b480b0636582b372b362b276867376537632
private theorem box11395_3_gram26_checked : box11395_3_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box11395_3_gram26_run (by decide +kernel)

private def box11395_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram25_right.bind (run row11395Orientation.signs 7 0x3285826565838673658286307630))).map Grid.toRows)
private def box11395_3_gram27_run0 : Option (Grid 12) := box11395_3_gram27_run0Rows.map Grid.ofRows
private theorem box11395_3_gram27_run0_eq : (box11395_3_gram25_right.bind (run row11395Orientation.signs 7 0x3285826565838673658286307630)) = box11395_3_gram27_run0 := by decide +kernel

private theorem box11395_3_gram27_run : box11395_3_gram25_right.bind (run row11395Orientation.signs 7 0x3285826565838673658286307630) = box11395_3_gram27_run0 :=
  box11395_3_gram27_run0_eq

def box11395_3_gram27 : Tree 12 := .close 7 0x3285826565838673658286307630
private theorem box11395_3_gram27_checked : box11395_3_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box11395_3_gram27_run (by decide +kernel)

def box11395_3_gram25 : Tree 12 := .split 4 0x7285825382736032 3 6 (166939691637968) box11395_3_gram26 box11395_3_gram27
private theorem box11395_3_gram25_checked : box11395_3_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box11395_3_gram25_run box11395_3_gram25_left_eq box11395_3_gram25_right_eq box11395_3_gram26_checked box11395_3_gram27_checked

private def box11395_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_3_gram24_right.bind (run row11395Orientation.signs 4 0x3041432140212130))).map Grid.toRows)
private def box11395_3_gram28_run0 : Option (Grid 12) := box11395_3_gram28_run0Rows.map Grid.ofRows
private theorem box11395_3_gram28_run0_eq : (box11395_3_gram24_right.bind (run row11395Orientation.signs 4 0x3041432140212130)) = box11395_3_gram28_run0 := by decide +kernel

private theorem box11395_3_gram28_run : box11395_3_gram24_right.bind (run row11395Orientation.signs 4 0x3041432140212130) = box11395_3_gram28_run0 :=
  box11395_3_gram28_run0_eq

def box11395_3_gram28 : Tree 12 := .close 4 0x3041432140212130
private theorem box11395_3_gram28_checked : box11395_3_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box11395_3_gram28_run (by decide +kernel)

def box11395_3_gram24 : Tree 12 := .split 1 0x6453 2 3 (78600019285926) box11395_3_gram25 box11395_3_gram28
private theorem box11395_3_gram24_checked : box11395_3_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box11395_3_gram24_run box11395_3_gram24_left_eq box11395_3_gram24_right_eq box11395_3_gram25_checked box11395_3_gram28_checked

def box11395_3_gram14 : Tree 12 := .split 0 0x0 3 6 (128613756509692) box11395_3_gram15 box11395_3_gram24
private theorem box11395_3_gram14_checked : box11395_3_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_3_gram14_run box11395_3_gram14_left_eq box11395_3_gram14_right_eq box11395_3_gram15_checked box11395_3_gram24_checked

def box11395_3_gram0 : Tree 12 := .split 9 0x70814031327081434381a184425381436372 3 6 (51961886253140) box11395_3_gram1 box11395_3_gram14
private theorem box11395_3_gram0_checked : box11395_3_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_3_start = true :=
  Tree.checkToFrom_split_eq box11395_3_gram0_run box11395_3_gram0_left_eq box11395_3_gram0_right_eq box11395_3_gram1_checked box11395_3_gram14_checked

def box11395_3 : CoherenceTree 12 := .box box11395_3_gram0

theorem box11395_3_checked : box11395_3.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11395_3_gram0)
    box11395_3_start_eq box11395_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
