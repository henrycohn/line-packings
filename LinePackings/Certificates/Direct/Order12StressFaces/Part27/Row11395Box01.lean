module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11395_1_start : Option (Grid 12) := box11395_1_startRows.map Grid.ofRows
private theorem box11395_1_start_eq : (some (angleStart row11395Pattern row11395Cuts (204157319045446, 204526754952379))) = box11395_1_start := by decide +kernel

private def box11395_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_start.bind (run row11395Orientation.signs 7 0x4031a18442536372b07243813270))).map Grid.toRows)
private def box11395_1_gram0_run0 : Option (Grid 12) := box11395_1_gram0_run0Rows.map Grid.ofRows
private theorem box11395_1_gram0_run0_eq : (box11395_1_start.bind (run row11395Orientation.signs 7 0x4031a18442536372b07243813270)) = box11395_1_gram0_run0 := by decide +kernel

private theorem box11395_1_gram0_run : box11395_1_start.bind (run row11395Orientation.signs 7 0x4031a18442536372b07243813270) = box11395_1_gram0_run0 :=
  box11395_1_gram0_run0_eq

private def box11395_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram0_run0 0 0 3 6 (48486874265651) false).map Grid.toRows)
private def box11395_1_gram0_left : Option (Grid 12) := box11395_1_gram0_leftRows.map Grid.ofRows
private theorem box11395_1_gram0_left_eq : splitChild? row11395Orientation.signs box11395_1_gram0_run0 0 0 3 6 (48486874265651) false = box11395_1_gram0_left := by decide +kernel

private def box11395_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram0_run0 0 0 3 6 (48486874265651) true).map Grid.toRows)
private def box11395_1_gram0_right : Option (Grid 12) := box11395_1_gram0_rightRows.map Grid.ofRows
private theorem box11395_1_gram0_right_eq : splitChild? row11395Orientation.signs box11395_1_gram0_run0 0 0 3 6 (48486874265651) true = box11395_1_gram0_right := by decide +kernel

private theorem box11395_1_gram1_run : box11395_1_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_1_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_1_gram0_left

private def box11395_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram0_left 0 0 3 6 (-29533066077713) false).map Grid.toRows)
private def box11395_1_gram1_left : Option (Grid 12) := box11395_1_gram1_leftRows.map Grid.ofRows
private theorem box11395_1_gram1_left_eq : splitChild? row11395Orientation.signs box11395_1_gram0_left 0 0 3 6 (-29533066077713) false = box11395_1_gram1_left := by decide +kernel

private def box11395_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram0_left 0 0 3 6 (-29533066077713) true).map Grid.toRows)
private def box11395_1_gram1_right : Option (Grid 12) := box11395_1_gram1_rightRows.map Grid.ofRows
private theorem box11395_1_gram1_right_eq : splitChild? row11395Orientation.signs box11395_1_gram0_left 0 0 3 6 (-29533066077713) true = box11395_1_gram1_right := by decide +kernel

private def box11395_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram1_left.bind (run row11395Orientation.signs 32 0x10636032326163212130321061a721a7a27663a57285a58376538253a582a372653271326132a2712130321021a7a276728576538253a172617265322130321021a7a2768273765365322130321021a7a2767653a17265322130a276327661737653))).map Grid.toRows)
private def box11395_1_gram2_run0 : Option (Grid 12) := box11395_1_gram2_run0Rows.map Grid.ofRows
private theorem box11395_1_gram2_run0_eq : (box11395_1_gram1_left.bind (run row11395Orientation.signs 32 0x10636032326163212130321061a721a7a27663a57285a58376538253a582a372653271326132a2712130321021a7a276728576538253a172617265322130321021a7a2768273765365322130321021a7a2767653a17265322130a276327661737653)) = box11395_1_gram2_run0 := by decide +kernel

private def box11395_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram2_run0.bind (run row11395Orientation.signs 17 0x10636032326163212130321061a721a7a27663a57285a58376538253a582a3726532))).map Grid.toRows)
private def box11395_1_gram2_run32 : Option (Grid 12) := box11395_1_gram2_run32Rows.map Grid.ofRows
private theorem box11395_1_gram2_run32_eq : (box11395_1_gram2_run0.bind (run row11395Orientation.signs 17 0x10636032326163212130321061a721a7a27663a57285a58376538253a582a3726532)) = box11395_1_gram2_run32 := by decide +kernel

private theorem box11395_1_gram2_run : box11395_1_gram1_left.bind (run row11395Orientation.signs 49 0x10636032326163212130321061a721a7a27663a57285a58376538253a582a372653271326132a2712130321021a7a276728576538253a172617265322130321021a7a2768273765365322130321021a7a2767653a17265322130a276327661737653) = box11395_1_gram2_run32 :=
  run_from_eq row11395Orientation.signs 32 17 0x10636032326163212130321061a721a7a27663a57285a58376538253a582a372653271326132a2712130321021a7a276728576538253a172617265322130321021a7a2768273765365322130321021a7a2767653a17265322130a276327661737653 box11395_1_gram2_run0_eq (box11395_1_gram2_run32_eq)

def box11395_1_gram2 : Tree 12 := .close 49 0x10636032326163212130321061a721a7a27663a57285a58376538253a582a372653271326132a2712130321021a7a276728576538253a172617265322130321021a7a2768273765365322130321021a7a2767653a17265322130a276327661737653
private theorem box11395_1_gram2_checked : box11395_1_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box11395_1_gram2_run (by decide +kernel)

private theorem box11395_1_gram3_run : box11395_1_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_1_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_1_gram1_right

private def box11395_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram1_right 0 0 2 3 (77733354003060) false).map Grid.toRows)
private def box11395_1_gram3_left : Option (Grid 12) := box11395_1_gram3_leftRows.map Grid.ofRows
private theorem box11395_1_gram3_left_eq : splitChild? row11395Orientation.signs box11395_1_gram1_right 0 0 2 3 (77733354003060) false = box11395_1_gram3_left := by decide +kernel

private def box11395_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram1_right 0 0 2 3 (77733354003060) true).map Grid.toRows)
private def box11395_1_gram3_right : Option (Grid 12) := box11395_1_gram3_rightRows.map Grid.ofRows
private theorem box11395_1_gram3_right_eq : splitChild? row11395Orientation.signs box11395_1_gram1_right 0 0 2 3 (77733354003060) true = box11395_1_gram3_right := by decide +kernel

private def box11395_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram3_left.bind (run row11395Orientation.signs 3 0x728582538273))).map Grid.toRows)
private def box11395_1_gram4_run0 : Option (Grid 12) := box11395_1_gram4_run0Rows.map Grid.ofRows
private theorem box11395_1_gram4_run0_eq : (box11395_1_gram3_left.bind (run row11395Orientation.signs 3 0x728582538273)) = box11395_1_gram4_run0 := by decide +kernel

private theorem box11395_1_gram4_run : box11395_1_gram3_left.bind (run row11395Orientation.signs 3 0x728582538273) = box11395_1_gram4_run0 :=
  box11395_1_gram4_run0_eq

private def box11395_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram4_run0 0 0 3 6 (9476904093969) false).map Grid.toRows)
private def box11395_1_gram4_left : Option (Grid 12) := box11395_1_gram4_leftRows.map Grid.ofRows
private theorem box11395_1_gram4_left_eq : splitChild? row11395Orientation.signs box11395_1_gram4_run0 0 0 3 6 (9476904093969) false = box11395_1_gram4_left := by decide +kernel

private def box11395_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram4_run0 0 0 3 6 (9476904093969) true).map Grid.toRows)
private def box11395_1_gram4_right : Option (Grid 12) := box11395_1_gram4_rightRows.map Grid.ofRows
private theorem box11395_1_gram4_right_eq : splitChild? row11395Orientation.signs box11395_1_gram4_run0 0 0 3 6 (9476904093969) true = box11395_1_gram4_right := by decide +kernel

private theorem box11395_1_gram5_run : box11395_1_gram4_left.bind (run row11395Orientation.signs 0 0x0) = box11395_1_gram4_left :=
  run_from_zero row11395Orientation.signs 0 box11395_1_gram4_left

private def box11395_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram4_left 0 0 2 3 (46207044116350) false).map Grid.toRows)
private def box11395_1_gram5_left : Option (Grid 12) := box11395_1_gram5_leftRows.map Grid.ofRows
private theorem box11395_1_gram5_left_eq : splitChild? row11395Orientation.signs box11395_1_gram4_left 0 0 2 3 (46207044116350) false = box11395_1_gram5_left := by decide +kernel

private def box11395_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram4_left 0 0 2 3 (46207044116350) true).map Grid.toRows)
private def box11395_1_gram5_right : Option (Grid 12) := box11395_1_gram5_rightRows.map Grid.ofRows
private theorem box11395_1_gram5_right_eq : splitChild? row11395Orientation.signs box11395_1_gram4_left 0 0 2 3 (46207044116350) true = box11395_1_gram5_right := by decide +kernel

private def box11395_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram5_left.bind (run row11395Orientation.signs 32 0xb154b563b372b17271325132b4a921a7a475a583b263ba72b372b4807480a365a583b173b263b063b372a1727032b276a2767285a365a583a57376538253a36265326032a2712130))).map Grid.toRows)
private def box11395_1_gram6_run0 : Option (Grid 12) := box11395_1_gram6_run0Rows.map Grid.ofRows
private theorem box11395_1_gram6_run0_eq : (box11395_1_gram5_left.bind (run row11395Orientation.signs 32 0xb154b563b372b17271325132b4a921a7a475a583b263ba72b372b4807480a365a583b173b263b063b372a1727032b276a2767285a365a583a57376538253a36265326032a2712130)) = box11395_1_gram6_run0 := by decide +kernel

private def box11395_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram6_run0.bind (run row11395Orientation.signs 4 0xb154b563b372b172))).map Grid.toRows)
private def box11395_1_gram6_run32 : Option (Grid 12) := box11395_1_gram6_run32Rows.map Grid.ofRows
private theorem box11395_1_gram6_run32_eq : (box11395_1_gram6_run0.bind (run row11395Orientation.signs 4 0xb154b563b372b172)) = box11395_1_gram6_run32 := by decide +kernel

private theorem box11395_1_gram6_run : box11395_1_gram5_left.bind (run row11395Orientation.signs 36 0xb154b563b372b17271325132b4a921a7a475a583b263ba72b372b4807480a365a583b173b263b063b372a1727032b276a2767285a365a583a57376538253a36265326032a2712130) = box11395_1_gram6_run32 :=
  run_from_eq row11395Orientation.signs 32 4 0xb154b563b372b17271325132b4a921a7a475a583b263ba72b372b4807480a365a583b173b263b063b372a1727032b276a2767285a365a583a57376538253a36265326032a2712130 box11395_1_gram6_run0_eq (box11395_1_gram6_run32_eq)

def box11395_1_gram6 : Tree 12 := .close 36 0xb154b563b372b17271325132b4a921a7a475a583b263ba72b372b4807480a365a583b173b263b063b372a1727032b276a2767285a365a583a57376538253a36265326032a2712130
private theorem box11395_1_gram6_checked : box11395_1_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box11395_1_gram6_run (by decide +kernel)

private def box11395_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram5_right.bind (run row11395Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box11395_1_gram7_run0 : Option (Grid 12) := box11395_1_gram7_run0Rows.map Grid.ofRows
private theorem box11395_1_gram7_run0_eq : (box11395_1_gram5_right.bind (run row11395Orientation.signs 2 0x32412130)) = box11395_1_gram7_run0 := by decide +kernel

private theorem box11395_1_gram7_run : box11395_1_gram5_right.bind (run row11395Orientation.signs 2 0x32412130) = box11395_1_gram7_run0 :=
  box11395_1_gram7_run0_eq

def box11395_1_gram7 : Tree 12 := .close 2 0x32412130
private theorem box11395_1_gram7_checked : box11395_1_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box11395_1_gram7_run (by decide +kernel)

def box11395_1_gram5 : Tree 12 := .split 0 0x0 2 3 (46207044116350) box11395_1_gram6 box11395_1_gram7
private theorem box11395_1_gram5_checked : box11395_1_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box11395_1_gram5_run box11395_1_gram5_left_eq box11395_1_gram5_right_eq box11395_1_gram6_checked box11395_1_gram7_checked

private def box11395_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram4_right.bind (run row11395Orientation.signs 3 0xb27676536532))).map Grid.toRows)
private def box11395_1_gram8_run0 : Option (Grid 12) := box11395_1_gram8_run0Rows.map Grid.ofRows
private theorem box11395_1_gram8_run0_eq : (box11395_1_gram4_right.bind (run row11395Orientation.signs 3 0xb27676536532)) = box11395_1_gram8_run0 := by decide +kernel

private theorem box11395_1_gram8_run : box11395_1_gram4_right.bind (run row11395Orientation.signs 3 0xb27676536532) = box11395_1_gram8_run0 :=
  box11395_1_gram8_run0_eq

private def box11395_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram8_run0 0 0 2 3 (46207044116350) false).map Grid.toRows)
private def box11395_1_gram8_left : Option (Grid 12) := box11395_1_gram8_leftRows.map Grid.ofRows
private theorem box11395_1_gram8_left_eq : splitChild? row11395Orientation.signs box11395_1_gram8_run0 0 0 2 3 (46207044116350) false = box11395_1_gram8_left := by decide +kernel

private def box11395_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram8_run0 0 0 2 3 (46207044116350) true).map Grid.toRows)
private def box11395_1_gram8_right : Option (Grid 12) := box11395_1_gram8_rightRows.map Grid.ofRows
private theorem box11395_1_gram8_right_eq : splitChild? row11395Orientation.signs box11395_1_gram8_run0 0 0 2 3 (46207044116350) true = box11395_1_gram8_right := by decide +kernel

private def box11395_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram8_left.bind (run row11395Orientation.signs 21 0x4031431043b840b880b3b372b0724031b480431040b8b084b263b063b37270327285b2638253b3726032))).map Grid.toRows)
private def box11395_1_gram9_run0 : Option (Grid 12) := box11395_1_gram9_run0Rows.map Grid.ofRows
private theorem box11395_1_gram9_run0_eq : (box11395_1_gram8_left.bind (run row11395Orientation.signs 21 0x4031431043b840b880b3b372b0724031b480431040b8b084b263b063b37270327285b2638253b3726032)) = box11395_1_gram9_run0 := by decide +kernel

private theorem box11395_1_gram9_run : box11395_1_gram8_left.bind (run row11395Orientation.signs 21 0x4031431043b840b880b3b372b0724031b480431040b8b084b263b063b37270327285b2638253b3726032) = box11395_1_gram9_run0 :=
  box11395_1_gram9_run0_eq

def box11395_1_gram9 : Tree 12 := .close 21 0x4031431043b840b880b3b372b0724031b480431040b8b084b263b063b37270327285b2638253b3726032
private theorem box11395_1_gram9_checked : box11395_1_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box11395_1_gram9_run (by decide +kernel)

private def box11395_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram8_right.bind (run row11395Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box11395_1_gram10_run0 : Option (Grid 12) := box11395_1_gram10_run0Rows.map Grid.ofRows
private theorem box11395_1_gram10_run0_eq : (box11395_1_gram8_right.bind (run row11395Orientation.signs 2 0x32412130)) = box11395_1_gram10_run0 := by decide +kernel

private theorem box11395_1_gram10_run : box11395_1_gram8_right.bind (run row11395Orientation.signs 2 0x32412130) = box11395_1_gram10_run0 :=
  box11395_1_gram10_run0_eq

def box11395_1_gram10 : Tree 12 := .close 2 0x32412130
private theorem box11395_1_gram10_checked : box11395_1_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box11395_1_gram10_run (by decide +kernel)

def box11395_1_gram8 : Tree 12 := .split 3 0xb27676536532 2 3 (46207044116350) box11395_1_gram9 box11395_1_gram10
private theorem box11395_1_gram8_checked : box11395_1_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box11395_1_gram8_run box11395_1_gram8_left_eq box11395_1_gram8_right_eq box11395_1_gram9_checked box11395_1_gram10_checked

def box11395_1_gram4 : Tree 12 := .split 3 0x728582538273 3 6 (9476904093969) box11395_1_gram5 box11395_1_gram8
private theorem box11395_1_gram4_checked : box11395_1_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box11395_1_gram4_run box11395_1_gram4_left_eq box11395_1_gram4_right_eq box11395_1_gram5_checked box11395_1_gram8_checked

private def box11395_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram3_right.bind (run row11395Orientation.signs 4 0x3041432140212130))).map Grid.toRows)
private def box11395_1_gram11_run0 : Option (Grid 12) := box11395_1_gram11_run0Rows.map Grid.ofRows
private theorem box11395_1_gram11_run0_eq : (box11395_1_gram3_right.bind (run row11395Orientation.signs 4 0x3041432140212130)) = box11395_1_gram11_run0 := by decide +kernel

private theorem box11395_1_gram11_run : box11395_1_gram3_right.bind (run row11395Orientation.signs 4 0x3041432140212130) = box11395_1_gram11_run0 :=
  box11395_1_gram11_run0_eq

def box11395_1_gram11 : Tree 12 := .close 4 0x3041432140212130
private theorem box11395_1_gram11_checked : box11395_1_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11395_1_gram11_run (by decide +kernel)

def box11395_1_gram3 : Tree 12 := .split 0 0x0 2 3 (77733354003060) box11395_1_gram4 box11395_1_gram11
private theorem box11395_1_gram3_checked : box11395_1_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_1_gram3_run box11395_1_gram3_left_eq box11395_1_gram3_right_eq box11395_1_gram4_checked box11395_1_gram11_checked

def box11395_1_gram1 : Tree 12 := .split 0 0x0 3 6 (-29533066077713) box11395_1_gram2 box11395_1_gram3
private theorem box11395_1_gram1_checked : box11395_1_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_1_gram1_run box11395_1_gram1_left_eq box11395_1_gram1_right_eq box11395_1_gram2_checked box11395_1_gram3_checked

private theorem box11395_1_gram12_run : box11395_1_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_1_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_1_gram0_right

private def box11395_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram0_right 0 0 3 6 (126506814609015) false).map Grid.toRows)
private def box11395_1_gram12_left : Option (Grid 12) := box11395_1_gram12_leftRows.map Grid.ofRows
private theorem box11395_1_gram12_left_eq : splitChild? row11395Orientation.signs box11395_1_gram0_right 0 0 3 6 (126506814609015) false = box11395_1_gram12_left := by decide +kernel

private def box11395_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram0_right 0 0 3 6 (126506814609015) true).map Grid.toRows)
private def box11395_1_gram12_right : Option (Grid 12) := box11395_1_gram12_rightRows.map Grid.ofRows
private theorem box11395_1_gram12_right_eq : splitChild? row11395Orientation.signs box11395_1_gram0_right 0 0 3 6 (126506814609015) true = box11395_1_gram12_right := by decide +kernel

private theorem box11395_1_gram13_run : box11395_1_gram12_left.bind (run row11395Orientation.signs 0 0x0) = box11395_1_gram12_left :=
  run_from_zero row11395Orientation.signs 0 box11395_1_gram12_left

private def box11395_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram12_left 0 0 2 3 (77733354003060) false).map Grid.toRows)
private def box11395_1_gram13_left : Option (Grid 12) := box11395_1_gram13_leftRows.map Grid.ofRows
private theorem box11395_1_gram13_left_eq : splitChild? row11395Orientation.signs box11395_1_gram12_left 0 0 2 3 (77733354003060) false = box11395_1_gram13_left := by decide +kernel

private def box11395_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram12_left 0 0 2 3 (77733354003060) true).map Grid.toRows)
private def box11395_1_gram13_right : Option (Grid 12) := box11395_1_gram13_rightRows.map Grid.ofRows
private theorem box11395_1_gram13_right_eq : splitChild? row11395Orientation.signs box11395_1_gram12_left 0 0 2 3 (77733354003060) true = box11395_1_gram13_right := by decide +kernel

private def box11395_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram13_left.bind (run row11395Orientation.signs 6 0x658286737632728582538273))).map Grid.toRows)
private def box11395_1_gram14_run0 : Option (Grid 12) := box11395_1_gram14_run0Rows.map Grid.ofRows
private theorem box11395_1_gram14_run0_eq : (box11395_1_gram13_left.bind (run row11395Orientation.signs 6 0x658286737632728582538273)) = box11395_1_gram14_run0 := by decide +kernel

private theorem box11395_1_gram14_run : box11395_1_gram13_left.bind (run row11395Orientation.signs 6 0x658286737632728582538273) = box11395_1_gram14_run0 :=
  box11395_1_gram14_run0_eq

private def box11395_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram14_run0 0 0 3 6 (87496844437333) false).map Grid.toRows)
private def box11395_1_gram14_left : Option (Grid 12) := box11395_1_gram14_leftRows.map Grid.ofRows
private theorem box11395_1_gram14_left_eq : splitChild? row11395Orientation.signs box11395_1_gram14_run0 0 0 3 6 (87496844437333) false = box11395_1_gram14_left := by decide +kernel

private def box11395_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram14_run0 0 0 3 6 (87496844437333) true).map Grid.toRows)
private def box11395_1_gram14_right : Option (Grid 12) := box11395_1_gram14_rightRows.map Grid.ofRows
private theorem box11395_1_gram14_right_eq : splitChild? row11395Orientation.signs box11395_1_gram14_run0 0 0 3 6 (87496844437333) true = box11395_1_gram14_right := by decide +kernel

private def box11395_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram14_left.bind (run row11395Orientation.signs 10 0xb263b372b263b372b263b372b263b37676536532))).map Grid.toRows)
private def box11395_1_gram15_run0 : Option (Grid 12) := box11395_1_gram15_run0Rows.map Grid.ofRows
private theorem box11395_1_gram15_run0_eq : (box11395_1_gram14_left.bind (run row11395Orientation.signs 10 0xb263b372b263b372b263b372b263b37676536532)) = box11395_1_gram15_run0 := by decide +kernel

private theorem box11395_1_gram15_run : box11395_1_gram14_left.bind (run row11395Orientation.signs 10 0xb263b372b263b372b263b372b263b37676536532) = box11395_1_gram15_run0 :=
  box11395_1_gram15_run0_eq

private def box11395_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram15_run0 0 0 2 3 (46207044116350) false).map Grid.toRows)
private def box11395_1_gram15_left : Option (Grid 12) := box11395_1_gram15_leftRows.map Grid.ofRows
private theorem box11395_1_gram15_left_eq : splitChild? row11395Orientation.signs box11395_1_gram15_run0 0 0 2 3 (46207044116350) false = box11395_1_gram15_left := by decide +kernel

private def box11395_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram15_run0 0 0 2 3 (46207044116350) true).map Grid.toRows)
private def box11395_1_gram15_right : Option (Grid 12) := box11395_1_gram15_rightRows.map Grid.ofRows
private theorem box11395_1_gram15_right_eq : splitChild? row11395Orientation.signs box11395_1_gram15_run0 0 0 2 3 (46207044116350) true = box11395_1_gram15_right := by decide +kernel

private def box11395_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram15_left.bind (run row11395Orientation.signs 11 0x304143b840b8b084b372b07270327285b2638253b372))).map Grid.toRows)
private def box11395_1_gram16_run0 : Option (Grid 12) := box11395_1_gram16_run0Rows.map Grid.ofRows
private theorem box11395_1_gram16_run0_eq : (box11395_1_gram15_left.bind (run row11395Orientation.signs 11 0x304143b840b8b084b372b07270327285b2638253b372)) = box11395_1_gram16_run0 := by decide +kernel

private theorem box11395_1_gram16_run : box11395_1_gram15_left.bind (run row11395Orientation.signs 11 0x304143b840b8b084b372b07270327285b2638253b372) = box11395_1_gram16_run0 :=
  box11395_1_gram16_run0_eq

def box11395_1_gram16 : Tree 12 := .close 11 0x304143b840b8b084b372b07270327285b2638253b372
private theorem box11395_1_gram16_checked : box11395_1_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box11395_1_gram16_run (by decide +kernel)

private def box11395_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram15_right.bind (run row11395Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box11395_1_gram17_run0 : Option (Grid 12) := box11395_1_gram17_run0Rows.map Grid.ofRows
private theorem box11395_1_gram17_run0_eq : (box11395_1_gram15_right.bind (run row11395Orientation.signs 2 0x32412130)) = box11395_1_gram17_run0 := by decide +kernel

private theorem box11395_1_gram17_run : box11395_1_gram15_right.bind (run row11395Orientation.signs 2 0x32412130) = box11395_1_gram17_run0 :=
  box11395_1_gram17_run0_eq

def box11395_1_gram17 : Tree 12 := .close 2 0x32412130
private theorem box11395_1_gram17_checked : box11395_1_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box11395_1_gram17_run (by decide +kernel)

def box11395_1_gram15 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b37676536532 2 3 (46207044116350) box11395_1_gram16 box11395_1_gram17
private theorem box11395_1_gram15_checked : box11395_1_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box11395_1_gram15_run box11395_1_gram15_left_eq box11395_1_gram15_right_eq box11395_1_gram16_checked box11395_1_gram17_checked

private def box11395_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram14_right.bind (run row11395Orientation.signs 19 0xb263b372b362b263b372b263b372b263b372b263b372b263b372b263b372b362b27676536532))).map Grid.toRows)
private def box11395_1_gram18_run0 : Option (Grid 12) := box11395_1_gram18_run0Rows.map Grid.ofRows
private theorem box11395_1_gram18_run0_eq : (box11395_1_gram14_right.bind (run row11395Orientation.signs 19 0xb263b372b362b263b372b263b372b263b372b263b372b263b372b263b372b362b27676536532)) = box11395_1_gram18_run0 := by decide +kernel

private theorem box11395_1_gram18_run : box11395_1_gram14_right.bind (run row11395Orientation.signs 19 0xb263b372b362b263b372b263b372b263b372b263b372b263b372b263b372b362b27676536532) = box11395_1_gram18_run0 :=
  box11395_1_gram18_run0_eq

private def box11395_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram18_run0 0 0 2 3 (46207044116350) false).map Grid.toRows)
private def box11395_1_gram18_left : Option (Grid 12) := box11395_1_gram18_leftRows.map Grid.ofRows
private theorem box11395_1_gram18_left_eq : splitChild? row11395Orientation.signs box11395_1_gram18_run0 0 0 2 3 (46207044116350) false = box11395_1_gram18_left := by decide +kernel

private def box11395_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram18_run0 0 0 2 3 (46207044116350) true).map Grid.toRows)
private def box11395_1_gram18_right : Option (Grid 12) := box11395_1_gram18_rightRows.map Grid.ofRows
private theorem box11395_1_gram18_right_eq : splitChild? row11395Orientation.signs box11395_1_gram18_run0 0 0 2 3 (46207044116350) true = box11395_1_gram18_right := by decide +kernel

private def box11395_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram18_left.bind (run row11395Orientation.signs 25 0xb1545183b573b56381538143b372b1728172b362653271325132213032b67285b375b573b173b563b2638253b372b3626532))).map Grid.toRows)
private def box11395_1_gram19_run0 : Option (Grid 12) := box11395_1_gram19_run0Rows.map Grid.ofRows
private theorem box11395_1_gram19_run0_eq : (box11395_1_gram18_left.bind (run row11395Orientation.signs 25 0xb1545183b573b56381538143b372b1728172b362653271325132213032b67285b375b573b173b563b2638253b372b3626532)) = box11395_1_gram19_run0 := by decide +kernel

private theorem box11395_1_gram19_run : box11395_1_gram18_left.bind (run row11395Orientation.signs 25 0xb1545183b573b56381538143b372b1728172b362653271325132213032b67285b375b573b173b563b2638253b372b3626532) = box11395_1_gram19_run0 :=
  box11395_1_gram19_run0_eq

def box11395_1_gram19 : Tree 12 := .close 25 0xb1545183b573b56381538143b372b1728172b362653271325132213032b67285b375b573b173b563b2638253b372b3626532
private theorem box11395_1_gram19_checked : box11395_1_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box11395_1_gram19_run (by decide +kernel)

private def box11395_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram18_right.bind (run row11395Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box11395_1_gram20_run0 : Option (Grid 12) := box11395_1_gram20_run0Rows.map Grid.ofRows
private theorem box11395_1_gram20_run0_eq : (box11395_1_gram18_right.bind (run row11395Orientation.signs 2 0x32412130)) = box11395_1_gram20_run0 := by decide +kernel

private theorem box11395_1_gram20_run : box11395_1_gram18_right.bind (run row11395Orientation.signs 2 0x32412130) = box11395_1_gram20_run0 :=
  box11395_1_gram20_run0_eq

def box11395_1_gram20 : Tree 12 := .close 2 0x32412130
private theorem box11395_1_gram20_checked : box11395_1_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box11395_1_gram20_run (by decide +kernel)

def box11395_1_gram18 : Tree 12 := .split 19 0xb263b372b362b263b372b263b372b263b372b263b372b263b372b263b372b362b27676536532 2 3 (46207044116350) box11395_1_gram19 box11395_1_gram20
private theorem box11395_1_gram18_checked : box11395_1_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box11395_1_gram18_run box11395_1_gram18_left_eq box11395_1_gram18_right_eq box11395_1_gram19_checked box11395_1_gram20_checked

def box11395_1_gram14 : Tree 12 := .split 6 0x658286737632728582538273 3 6 (87496844437333) box11395_1_gram15 box11395_1_gram18
private theorem box11395_1_gram14_checked : box11395_1_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box11395_1_gram14_run box11395_1_gram14_left_eq box11395_1_gram14_right_eq box11395_1_gram15_checked box11395_1_gram18_checked

private def box11395_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram13_right.bind (run row11395Orientation.signs 4 0x3041432140212130))).map Grid.toRows)
private def box11395_1_gram21_run0 : Option (Grid 12) := box11395_1_gram21_run0Rows.map Grid.ofRows
private theorem box11395_1_gram21_run0_eq : (box11395_1_gram13_right.bind (run row11395Orientation.signs 4 0x3041432140212130)) = box11395_1_gram21_run0 := by decide +kernel

private theorem box11395_1_gram21_run : box11395_1_gram13_right.bind (run row11395Orientation.signs 4 0x3041432140212130) = box11395_1_gram21_run0 :=
  box11395_1_gram21_run0_eq

def box11395_1_gram21 : Tree 12 := .close 4 0x3041432140212130
private theorem box11395_1_gram21_checked : box11395_1_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box11395_1_gram21_run (by decide +kernel)

def box11395_1_gram13 : Tree 12 := .split 0 0x0 2 3 (77733354003060) box11395_1_gram14 box11395_1_gram21
private theorem box11395_1_gram13_checked : box11395_1_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box11395_1_gram13_run box11395_1_gram13_left_eq box11395_1_gram13_right_eq box11395_1_gram14_checked box11395_1_gram21_checked

private def box11395_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram12_right.bind (run row11395Orientation.signs 1 0x6453))).map Grid.toRows)
private def box11395_1_gram22_run0 : Option (Grid 12) := box11395_1_gram22_run0Rows.map Grid.ofRows
private theorem box11395_1_gram22_run0_eq : (box11395_1_gram12_right.bind (run row11395Orientation.signs 1 0x6453)) = box11395_1_gram22_run0 := by decide +kernel

private theorem box11395_1_gram22_run : box11395_1_gram12_right.bind (run row11395Orientation.signs 1 0x6453) = box11395_1_gram22_run0 :=
  box11395_1_gram22_run0_eq

private def box11395_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram22_run0 0 0 2 3 (77733354003060) false).map Grid.toRows)
private def box11395_1_gram22_left : Option (Grid 12) := box11395_1_gram22_leftRows.map Grid.ofRows
private theorem box11395_1_gram22_left_eq : splitChild? row11395Orientation.signs box11395_1_gram22_run0 0 0 2 3 (77733354003060) false = box11395_1_gram22_left := by decide +kernel

private def box11395_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram22_run0 0 0 2 3 (77733354003060) true).map Grid.toRows)
private def box11395_1_gram22_right : Option (Grid 12) := box11395_1_gram22_rightRows.map Grid.ofRows
private theorem box11395_1_gram22_right_eq : splitChild? row11395Orientation.signs box11395_1_gram22_run0 0 0 2 3 (77733354003060) true = box11395_1_gram22_right := by decide +kernel

private def box11395_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram22_left.bind (run row11395Orientation.signs 5 0xb2767285825382736032))).map Grid.toRows)
private def box11395_1_gram23_run0 : Option (Grid 12) := box11395_1_gram23_run0Rows.map Grid.ofRows
private theorem box11395_1_gram23_run0_eq : (box11395_1_gram22_left.bind (run row11395Orientation.signs 5 0xb2767285825382736032)) = box11395_1_gram23_run0 := by decide +kernel

private theorem box11395_1_gram23_run : box11395_1_gram22_left.bind (run row11395Orientation.signs 5 0xb2767285825382736032) = box11395_1_gram23_run0 :=
  box11395_1_gram23_run0_eq

private def box11395_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram23_run0 0 0 3 6 (165516784780697) false).map Grid.toRows)
private def box11395_1_gram23_left : Option (Grid 12) := box11395_1_gram23_leftRows.map Grid.ofRows
private theorem box11395_1_gram23_left_eq : splitChild? row11395Orientation.signs box11395_1_gram23_run0 0 0 3 6 (165516784780697) false = box11395_1_gram23_left := by decide +kernel

private def box11395_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_1_gram23_run0 0 0 3 6 (165516784780697) true).map Grid.toRows)
private def box11395_1_gram23_right : Option (Grid 12) := box11395_1_gram23_rightRows.map Grid.ofRows
private theorem box11395_1_gram23_right_eq : splitChild? row11395Orientation.signs box11395_1_gram23_run0 0 0 3 6 (165516784780697) true = box11395_1_gram23_right := by decide +kernel

private def box11395_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram23_left.bind (run row11395Orientation.signs 32 0x60434031436063406430431064b840b88475745360434031b480431064b840b8b086b0847483865365324031b480431040b832b6b086b084b063b372b3624031b276768586537653653243818143658286737632))).map Grid.toRows)
private def box11395_1_gram24_run0 : Option (Grid 12) := box11395_1_gram24_run0Rows.map Grid.ofRows
private theorem box11395_1_gram24_run0_eq : (box11395_1_gram23_left.bind (run row11395Orientation.signs 32 0x60434031436063406430431064b840b88475745360434031b480431064b840b8b086b0847483865365324031b480431040b832b6b086b084b063b372b3624031b276768586537653653243818143658286737632)) = box11395_1_gram24_run0 := by decide +kernel

private def box11395_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram24_run0.bind (run row11395Orientation.signs 10 0x60434031436063406430431064b840b884757453))).map Grid.toRows)
private def box11395_1_gram24_run32 : Option (Grid 12) := box11395_1_gram24_run32Rows.map Grid.ofRows
private theorem box11395_1_gram24_run32_eq : (box11395_1_gram24_run0.bind (run row11395Orientation.signs 10 0x60434031436063406430431064b840b884757453)) = box11395_1_gram24_run32 := by decide +kernel

private theorem box11395_1_gram24_run : box11395_1_gram23_left.bind (run row11395Orientation.signs 42 0x60434031436063406430431064b840b88475745360434031b480431064b840b8b086b0847483865365324031b480431040b832b6b086b084b063b372b3624031b276768586537653653243818143658286737632) = box11395_1_gram24_run32 :=
  run_from_eq row11395Orientation.signs 32 10 0x60434031436063406430431064b840b88475745360434031b480431064b840b8b086b0847483865365324031b480431040b832b6b086b084b063b372b3624031b276768586537653653243818143658286737632 box11395_1_gram24_run0_eq (box11395_1_gram24_run32_eq)

def box11395_1_gram24 : Tree 12 := .close 42 0x60434031436063406430431064b840b88475745360434031b480431064b840b8b086b0847483865365324031b480431040b832b6b086b084b063b372b3624031b276768586537653653243818143658286737632
private theorem box11395_1_gram24_checked : box11395_1_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box11395_1_gram24_run (by decide +kernel)

private def box11395_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram23_right.bind (run row11395Orientation.signs 9 0x32b7b28672858265658386536582b3628630))).map Grid.toRows)
private def box11395_1_gram25_run0 : Option (Grid 12) := box11395_1_gram25_run0Rows.map Grid.ofRows
private theorem box11395_1_gram25_run0_eq : (box11395_1_gram23_right.bind (run row11395Orientation.signs 9 0x32b7b28672858265658386536582b3628630)) = box11395_1_gram25_run0 := by decide +kernel

private theorem box11395_1_gram25_run : box11395_1_gram23_right.bind (run row11395Orientation.signs 9 0x32b7b28672858265658386536582b3628630) = box11395_1_gram25_run0 :=
  box11395_1_gram25_run0_eq

def box11395_1_gram25 : Tree 12 := .close 9 0x32b7b28672858265658386536582b3628630
private theorem box11395_1_gram25_checked : box11395_1_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box11395_1_gram25_run (by decide +kernel)

def box11395_1_gram23 : Tree 12 := .split 5 0xb2767285825382736032 3 6 (165516784780697) box11395_1_gram24 box11395_1_gram25
private theorem box11395_1_gram23_checked : box11395_1_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box11395_1_gram23_run box11395_1_gram23_left_eq box11395_1_gram23_right_eq box11395_1_gram24_checked box11395_1_gram25_checked

private def box11395_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_1_gram22_right.bind (run row11395Orientation.signs 4 0x3041432140212130))).map Grid.toRows)
private def box11395_1_gram26_run0 : Option (Grid 12) := box11395_1_gram26_run0Rows.map Grid.ofRows
private theorem box11395_1_gram26_run0_eq : (box11395_1_gram22_right.bind (run row11395Orientation.signs 4 0x3041432140212130)) = box11395_1_gram26_run0 := by decide +kernel

private theorem box11395_1_gram26_run : box11395_1_gram22_right.bind (run row11395Orientation.signs 4 0x3041432140212130) = box11395_1_gram26_run0 :=
  box11395_1_gram26_run0_eq

def box11395_1_gram26 : Tree 12 := .close 4 0x3041432140212130
private theorem box11395_1_gram26_checked : box11395_1_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box11395_1_gram26_run (by decide +kernel)

def box11395_1_gram22 : Tree 12 := .split 1 0x6453 2 3 (77733354003060) box11395_1_gram23 box11395_1_gram26
private theorem box11395_1_gram22_checked : box11395_1_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box11395_1_gram22_run box11395_1_gram22_left_eq box11395_1_gram22_right_eq box11395_1_gram23_checked box11395_1_gram26_checked

def box11395_1_gram12 : Tree 12 := .split 0 0x0 3 6 (126506814609015) box11395_1_gram13 box11395_1_gram22
private theorem box11395_1_gram12_checked : box11395_1_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_1_gram12_run box11395_1_gram12_left_eq box11395_1_gram12_right_eq box11395_1_gram13_checked box11395_1_gram22_checked

def box11395_1_gram0 : Tree 12 := .split 7 0x4031a18442536372b07243813270 3 6 (48486874265651) box11395_1_gram1 box11395_1_gram12
private theorem box11395_1_gram0_checked : box11395_1_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_1_start = true :=
  Tree.checkToFrom_split_eq box11395_1_gram0_run box11395_1_gram0_left_eq box11395_1_gram0_right_eq box11395_1_gram1_checked box11395_1_gram12_checked

def box11395_1 : CoherenceTree 12 := .box box11395_1_gram0

theorem box11395_1_checked : box11395_1.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11395_1_gram0)
    box11395_1_start_eq box11395_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
