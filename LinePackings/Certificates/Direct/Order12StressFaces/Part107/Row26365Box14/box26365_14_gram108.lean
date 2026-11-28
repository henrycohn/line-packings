module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_14_gram108_run : box26365_14_gram58_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram58_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram58_right

private def box26365_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram58_right 0 0 2 4 (-121637103537784) false).map Grid.toRows)
private def box26365_14_gram108_left : Option (Grid 12) := box26365_14_gram108_leftRows.map Grid.ofRows
private theorem box26365_14_gram108_left_eq : splitChild? row26365Orientation.signs box26365_14_gram58_right 0 0 2 4 (-121637103537784) false = box26365_14_gram108_left := by decide +kernel

private def box26365_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram58_right 0 0 2 4 (-121637103537784) true).map Grid.toRows)
private def box26365_14_gram108_right : Option (Grid 12) := box26365_14_gram108_rightRows.map Grid.ofRows
private theorem box26365_14_gram108_right_eq : splitChild? row26365Orientation.signs box26365_14_gram58_right 0 0 2 4 (-121637103537784) true = box26365_14_gram108_right := by decide +kernel

private def box26365_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram108_left.bind (run row26365Orientation.signs 21 0xa186a261a8215321a186a165659352939041a82153216340a16563945293964260428432913232402140))).map Grid.toRows)
private def box26365_14_gram109_run0 : Option (Grid 12) := box26365_14_gram109_run0Rows.map Grid.ofRows
private theorem box26365_14_gram109_run0_eq : (box26365_14_gram108_left.bind (run row26365Orientation.signs 21 0xa186a261a8215321a186a165659352939041a82153216340a16563945293964260428432913232402140)) = box26365_14_gram109_run0 := by decide +kernel

private theorem box26365_14_gram109_run : box26365_14_gram108_left.bind (run row26365Orientation.signs 21 0xa186a261a8215321a186a165659352939041a82153216340a16563945293964260428432913232402140) = box26365_14_gram109_run0 :=
  box26365_14_gram109_run0_eq

private def box26365_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram109_run0 0 0 2 9 (-130338333218346) false).map Grid.toRows)
private def box26365_14_gram109_left : Option (Grid 12) := box26365_14_gram109_leftRows.map Grid.ofRows
private theorem box26365_14_gram109_left_eq : splitChild? row26365Orientation.signs box26365_14_gram109_run0 0 0 2 9 (-130338333218346) false = box26365_14_gram109_left := by decide +kernel

private def box26365_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram109_run0 0 0 2 9 (-130338333218346) true).map Grid.toRows)
private def box26365_14_gram109_right : Option (Grid 12) := box26365_14_gram109_rightRows.map Grid.ofRows
private theorem box26365_14_gram109_right_eq : splitChild? row26365Orientation.signs box26365_14_gram109_run0 0 0 2 9 (-130338333218346) true = box26365_14_gram109_right := by decide +kernel

private def box26365_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram109_left.bind (run row26365Orientation.signs 32 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251904153216340a29791a5a39560945293a953a96290415321a29791a5a395a953a962a251a321a195a962a29791a55293a953a962a251a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a951a251a821a3215321a297a386a186a16565935293a261a951a8219140a297a1656394659396429042))).map Grid.toRows)
private def box26365_14_gram110_run0 : Option (Grid 12) := box26365_14_gram110_run0Rows.map Grid.ofRows
private theorem box26365_14_gram110_run0_eq : (box26365_14_gram109_left.bind (run row26365Orientation.signs 32 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251904153216340a29791a5a39560945293a953a96290415321a29791a5a395a953a962a251a321a195a962a29791a55293a953a962a251a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a951a251a821a3215321a297a386a186a16565935293a261a951a8219140a297a1656394659396429042)) = box26365_14_gram110_run0 := by decide +kernel

private def box26365_14_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram110_run0.bind (run row26365Orientation.signs 32 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251904153216340a29791a5a39560945293a953a96290415321a29791a5a395a953a962a251a321a195a962a29791a55293a953a962a251a3215321a297a386a186))).map Grid.toRows)
private def box26365_14_gram110_run32 : Option (Grid 12) := box26365_14_gram110_run32Rows.map Grid.ofRows
private theorem box26365_14_gram110_run32_eq : (box26365_14_gram110_run0.bind (run row26365Orientation.signs 32 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251904153216340a29791a5a39560945293a953a96290415321a29791a5a395a953a962a251a321a195a962a29791a55293a953a962a251a3215321a297a386a186)) = box26365_14_gram110_run32 := by decide +kernel

private def box26365_14_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram110_run32.bind (run row26365Orientation.signs 32 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251))).map Grid.toRows)
private def box26365_14_gram110_run64 : Option (Grid 12) := box26365_14_gram110_run64Rows.map Grid.ofRows
private theorem box26365_14_gram110_run64_eq : (box26365_14_gram110_run32.bind (run row26365Orientation.signs 32 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251)) = box26365_14_gram110_run64 := by decide +kernel

private def box26365_14_gram110_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram110_run64.bind (run row26365Orientation.signs 5 0xa297a38691a5a395a953))).map Grid.toRows)
private def box26365_14_gram110_run96 : Option (Grid 12) := box26365_14_gram110_run96Rows.map Grid.ofRows
private theorem box26365_14_gram110_run96_eq : (box26365_14_gram110_run64.bind (run row26365Orientation.signs 5 0xa297a38691a5a395a953)) = box26365_14_gram110_run96 := by decide +kernel

private theorem box26365_14_gram110_run : box26365_14_gram109_left.bind (run row26365Orientation.signs 101 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251904153216340a29791a5a39560945293a953a96290415321a29791a5a395a953a962a251a321a195a962a29791a55293a953a962a251a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a951a251a821a3215321a297a386a186a16565935293a261a951a8219140a297a1656394659396429042) = box26365_14_gram110_run96 :=
  run_from_eq row26365Orientation.signs 32 69 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251904153216340a29791a5a39560945293a953a96290415321a29791a5a395a953a962a251a321a195a962a29791a55293a953a962a251a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a951a251a821a3215321a297a386a186a16565935293a261a951a8219140a297a1656394659396429042 box26365_14_gram110_run0_eq (run_from_eq row26365Orientation.signs 32 37 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251904153216340a29791a5a39560945293a953a96290415321a29791a5a395a953a962a251a321a195a962a29791a55293a953a962a251a3215321a297a386a186 box26365_14_gram110_run32_eq (run_from_eq row26365Orientation.signs 32 5 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251 box26365_14_gram110_run64_eq (box26365_14_gram110_run96_eq)))

private def box26365_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram110_run96 0 0 2 4 (-129134351804322) false).map Grid.toRows)
private def box26365_14_gram110_left : Option (Grid 12) := box26365_14_gram110_leftRows.map Grid.ofRows
private theorem box26365_14_gram110_left_eq : splitChild? row26365Orientation.signs box26365_14_gram110_run96 0 0 2 4 (-129134351804322) false = box26365_14_gram110_left := by decide +kernel

private def box26365_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram110_run96 0 0 2 4 (-129134351804322) true).map Grid.toRows)
private def box26365_14_gram110_right : Option (Grid 12) := box26365_14_gram110_rightRows.map Grid.ofRows
private theorem box26365_14_gram110_right_eq : splitChild? row26365Orientation.signs box26365_14_gram110_run96 0 0 2 4 (-129134351804322) true = box26365_14_gram110_right := by decide +kernel

private def box26365_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram110_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_14_gram111_run0 : Option (Grid 12) := box26365_14_gram111_run0Rows.map Grid.ofRows
private theorem box26365_14_gram111_run0_eq : (box26365_14_gram110_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_14_gram111_run0 := by decide +kernel

private theorem box26365_14_gram111_run : box26365_14_gram110_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_14_gram111_run0 :=
  box26365_14_gram111_run0_eq

def box26365_14_gram111 : Tree 12 := .close 1 0x4120
private theorem box26365_14_gram111_checked : box26365_14_gram111.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram111_run (by decide +kernel)

private def box26365_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram110_right.bind (run row26365Orientation.signs 29 0x8321321082a681a621a6a296a1956194a962a951a2519140a297a18691a5a195619421945293a953a96296429042a25190415321324091402140))).map Grid.toRows)
private def box26365_14_gram112_run0 : Option (Grid 12) := box26365_14_gram112_run0Rows.map Grid.ofRows
private theorem box26365_14_gram112_run0_eq : (box26365_14_gram110_right.bind (run row26365Orientation.signs 29 0x8321321082a681a621a6a296a1956194a962a951a2519140a297a18691a5a195619421945293a953a96296429042a25190415321324091402140)) = box26365_14_gram112_run0 := by decide +kernel

private theorem box26365_14_gram112_run : box26365_14_gram110_right.bind (run row26365Orientation.signs 29 0x8321321082a681a621a6a296a1956194a962a951a2519140a297a18691a5a195619421945293a953a96296429042a25190415321324091402140) = box26365_14_gram112_run0 :=
  box26365_14_gram112_run0_eq

def box26365_14_gram112 : Tree 12 := .close 29 0x8321321082a681a621a6a296a1956194a962a951a2519140a297a18691a5a195619421945293a953a96296429042a25190415321324091402140
private theorem box26365_14_gram112_checked : box26365_14_gram112.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram112_run (by decide +kernel)

def box26365_14_gram110 : Tree 12 := .split 101 0xa297a38691a5a395a953a96290416340a297a38691a5a3956094a953a96290416340a297a38691a5a3956094a953a962a251904153216340a297a38691a5a39560945293a953a962a251904153216340a29791a5a39560945293a953a96290415321a29791a5a395a953a962a251a321a195a962a29791a55293a953a962a251a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a951a251a821a3215321a297a386a186a16565935293a261a951a8219140a297a1656394659396429042 2 4 (-129134351804322) box26365_14_gram111 box26365_14_gram112
private theorem box26365_14_gram110_checked : box26365_14_gram110.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram110_run box26365_14_gram110_left_eq box26365_14_gram110_right_eq box26365_14_gram111_checked box26365_14_gram112_checked

private def box26365_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram109_right.bind (run row26365Orientation.signs 32 0x804380a1a0418431a03181a6a186a395a195a953a962a251a051a821a3215021a297a386a186a1955293a953a962a251a821a3215321a297a386a1865293a953a951a251a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821))).map Grid.toRows)
private def box26365_14_gram113_run0 : Option (Grid 12) := box26365_14_gram113_run0Rows.map Grid.ofRows
private theorem box26365_14_gram113_run0_eq : (box26365_14_gram109_right.bind (run row26365Orientation.signs 32 0x804380a1a0418431a03181a6a186a395a195a953a962a251a051a821a3215021a297a386a186a1955293a953a962a251a821a3215321a297a386a1865293a953a951a251a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821)) = box26365_14_gram113_run0 := by decide +kernel

private def box26365_14_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram113_run0.bind (run row26365Orientation.signs 27 0x804380a1a0418431a03181a6a186a395a195a953a962a251a051a821a3215021a297a386a186a1955293a953a962a251a821a3215321))).map Grid.toRows)
private def box26365_14_gram113_run32 : Option (Grid 12) := box26365_14_gram113_run32Rows.map Grid.ofRows
private theorem box26365_14_gram113_run32_eq : (box26365_14_gram113_run0.bind (run row26365Orientation.signs 27 0x804380a1a0418431a03181a6a186a395a195a953a962a251a051a821a3215021a297a386a186a1955293a953a962a251a821a3215321)) = box26365_14_gram113_run32 := by decide +kernel

private theorem box26365_14_gram113_run : box26365_14_gram109_right.bind (run row26365Orientation.signs 59 0x804380a1a0418431a03181a6a186a395a195a953a962a251a051a821a3215021a297a386a186a1955293a953a962a251a821a3215321a297a386a1865293a953a951a251a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821) = box26365_14_gram113_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0x804380a1a0418431a03181a6a186a395a195a953a962a251a051a821a3215021a297a386a186a1955293a953a962a251a821a3215321a297a386a1865293a953a951a251a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821 box26365_14_gram113_run0_eq (box26365_14_gram113_run32_eq)

def box26365_14_gram113 : Tree 12 := .close 59 0x804380a1a0418431a03181a6a186a395a195a953a962a251a051a821a3215021a297a386a186a1955293a953a962a251a821a3215321a297a386a1865293a953a951a251a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821
private theorem box26365_14_gram113_checked : box26365_14_gram113.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram113_run (by decide +kernel)

def box26365_14_gram109 : Tree 12 := .split 21 0xa186a261a8215321a186a165659352939041a82153216340a16563945293964260428432913232402140 2 9 (-130338333218346) box26365_14_gram110 box26365_14_gram113
private theorem box26365_14_gram109_checked : box26365_14_gram109.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram108_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram109_run box26365_14_gram109_left_eq box26365_14_gram109_right_eq box26365_14_gram110_checked box26365_14_gram113_checked

private theorem box26365_14_gram114_run : box26365_14_gram108_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram108_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram108_right

private def box26365_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram108_right 0 0 2 9 (-130338333218346) false).map Grid.toRows)
private def box26365_14_gram114_left : Option (Grid 12) := box26365_14_gram114_leftRows.map Grid.ofRows
private theorem box26365_14_gram114_left_eq : splitChild? row26365Orientation.signs box26365_14_gram108_right 0 0 2 9 (-130338333218346) false = box26365_14_gram114_left := by decide +kernel

private def box26365_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram108_right 0 0 2 9 (-130338333218346) true).map Grid.toRows)
private def box26365_14_gram114_right : Option (Grid 12) := box26365_14_gram114_rightRows.map Grid.ofRows
private theorem box26365_14_gram114_right_eq : splitChild? row26365Orientation.signs box26365_14_gram108_right 0 0 2 9 (-130338333218346) true = box26365_14_gram114_right := by decide +kernel

private def box26365_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram114_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_14_gram115_run0 : Option (Grid 12) := box26365_14_gram115_run0Rows.map Grid.ofRows
private theorem box26365_14_gram115_run0_eq : (box26365_14_gram114_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_14_gram115_run0 := by decide +kernel

private theorem box26365_14_gram115_run : box26365_14_gram114_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_14_gram115_run0 :=
  box26365_14_gram115_run0_eq

private def box26365_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram115_run0 0 0 2 4 (-114139855271246) false).map Grid.toRows)
private def box26365_14_gram115_left : Option (Grid 12) := box26365_14_gram115_leftRows.map Grid.ofRows
private theorem box26365_14_gram115_left_eq : splitChild? row26365Orientation.signs box26365_14_gram115_run0 0 0 2 4 (-114139855271246) false = box26365_14_gram115_left := by decide +kernel

private def box26365_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram115_run0 0 0 2 4 (-114139855271246) true).map Grid.toRows)
private def box26365_14_gram115_right : Option (Grid 12) := box26365_14_gram115_rightRows.map Grid.ofRows
private theorem box26365_14_gram115_right_eq : splitChild? row26365Orientation.signs box26365_14_gram115_run0 0 0 2 4 (-114139855271246) true = box26365_14_gram115_right := by decide +kernel

private def box26365_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram115_left.bind (run row26365Orientation.signs 32 0xa386a186a821a297a953a261a321a386a186a951a821a186a276a1656194659376429041a821532163409140a276a16563942194a264659352937692749263929072964270426042913232402140))).map Grid.toRows)
private def box26365_14_gram116_run0 : Option (Grid 12) := box26365_14_gram116_run0Rows.map Grid.ofRows
private theorem box26365_14_gram116_run0_eq : (box26365_14_gram115_left.bind (run row26365Orientation.signs 32 0xa386a186a821a297a953a261a321a386a186a951a821a186a276a1656194659376429041a821532163409140a276a16563942194a264659352937692749263929072964270426042913232402140)) = box26365_14_gram116_run0 := by decide +kernel

private def box26365_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram116_run0.bind (run row26365Orientation.signs 7 0xa386a186a821a297a953a261a321))).map Grid.toRows)
private def box26365_14_gram116_run32 : Option (Grid 12) := box26365_14_gram116_run32Rows.map Grid.ofRows
private theorem box26365_14_gram116_run32_eq : (box26365_14_gram116_run0.bind (run row26365Orientation.signs 7 0xa386a186a821a297a953a261a321)) = box26365_14_gram116_run32 := by decide +kernel

private theorem box26365_14_gram116_run : box26365_14_gram115_left.bind (run row26365Orientation.signs 39 0xa386a186a821a297a953a261a321a386a186a951a821a186a276a1656194659376429041a821532163409140a276a16563942194a264659352937692749263929072964270426042913232402140) = box26365_14_gram116_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0xa386a186a821a297a953a261a321a386a186a951a821a186a276a1656194659376429041a821532163409140a276a16563942194a264659352937692749263929072964270426042913232402140 box26365_14_gram116_run0_eq (box26365_14_gram116_run32_eq)

private def box26365_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram116_run32 0 0 2 9 (-135980553827215) false).map Grid.toRows)
private def box26365_14_gram116_left : Option (Grid 12) := box26365_14_gram116_leftRows.map Grid.ofRows
private theorem box26365_14_gram116_left_eq : splitChild? row26365Orientation.signs box26365_14_gram116_run32 0 0 2 9 (-135980553827215) false = box26365_14_gram116_left := by decide +kernel

private def box26365_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram116_run32 0 0 2 9 (-135980553827215) true).map Grid.toRows)
private def box26365_14_gram116_right : Option (Grid 12) := box26365_14_gram116_rightRows.map Grid.ofRows
private theorem box26365_14_gram116_right_eq : splitChild? row26365Orientation.signs box26365_14_gram116_run32 0 0 2 9 (-135980553827215) true = box26365_14_gram116_right := by decide +kernel

private def box26365_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram116_left.bind (run row26365Orientation.signs 32 0x52935321a2975293a953a962a251a3215321a297a1655293a953a96265a1a251a3215321a297a1655293a95365a1a251a3215321a386a18661945293a82153219140a297a1656394219465935293a953639290729642a261a321))).map Grid.toRows)
private def box26365_14_gram117_run0 : Option (Grid 12) := box26365_14_gram117_run0Rows.map Grid.ofRows
private theorem box26365_14_gram117_run0_eq : (box26365_14_gram116_left.bind (run row26365Orientation.signs 32 0x52935321a2975293a953a962a251a3215321a297a1655293a953a96265a1a251a3215321a297a1655293a95365a1a251a3215321a386a18661945293a82153219140a297a1656394219465935293a953639290729642a261a321)) = box26365_14_gram117_run0 := by decide +kernel

private def box26365_14_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram117_run0.bind (run row26365Orientation.signs 13 0x52935321a2975293a953a962a251a3215321a297a1655293a953))).map Grid.toRows)
private def box26365_14_gram117_run32 : Option (Grid 12) := box26365_14_gram117_run32Rows.map Grid.ofRows
private theorem box26365_14_gram117_run32_eq : (box26365_14_gram117_run0.bind (run row26365Orientation.signs 13 0x52935321a2975293a953a962a251a3215321a297a1655293a953)) = box26365_14_gram117_run32 := by decide +kernel

private theorem box26365_14_gram117_run : box26365_14_gram116_left.bind (run row26365Orientation.signs 45 0x52935321a2975293a953a962a251a3215321a297a1655293a953a96265a1a251a3215321a297a1655293a95365a1a251a3215321a386a18661945293a82153219140a297a1656394219465935293a953639290729642a261a321) = box26365_14_gram117_run32 :=
  run_from_eq row26365Orientation.signs 32 13 0x52935321a2975293a953a962a251a3215321a297a1655293a953a96265a1a251a3215321a297a1655293a95365a1a251a3215321a386a18661945293a82153219140a297a1656394219465935293a953639290729642a261a321 box26365_14_gram117_run0_eq (box26365_14_gram117_run32_eq)

private def box26365_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram117_run32 0 0 2 4 (-117888479404515) false).map Grid.toRows)
private def box26365_14_gram117_left : Option (Grid 12) := box26365_14_gram117_leftRows.map Grid.ofRows
private theorem box26365_14_gram117_left_eq : splitChild? row26365Orientation.signs box26365_14_gram117_run32 0 0 2 4 (-117888479404515) false = box26365_14_gram117_left := by decide +kernel

private def box26365_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram117_run32 0 0 2 4 (-117888479404515) true).map Grid.toRows)
private def box26365_14_gram117_right : Option (Grid 12) := box26365_14_gram117_rightRows.map Grid.ofRows
private theorem box26365_14_gram117_right_eq : splitChild? row26365Orientation.signs box26365_14_gram117_run32 0 0 2 4 (-117888479404515) true = box26365_14_gram117_right := by decide +kernel

private def box26365_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram117_left.bind (run row26365Orientation.signs 32 0x931091a691a5a19561949364a9536392a9629042a251934190415321a297a386a18691a5a39563946194219493645293a9536392a9629642a251a821a321532132402140))).map Grid.toRows)
private def box26365_14_gram118_run0 : Option (Grid 12) := box26365_14_gram118_run0Rows.map Grid.ofRows
private theorem box26365_14_gram118_run0_eq : (box26365_14_gram117_left.bind (run row26365Orientation.signs 32 0x931091a691a5a19561949364a9536392a9629042a251934190415321a297a386a18691a5a39563946194219493645293a9536392a9629642a251a821a321532132402140)) = box26365_14_gram118_run0 := by decide +kernel

private def box26365_14_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram118_run0.bind (run row26365Orientation.signs 2 0x931091a6))).map Grid.toRows)
private def box26365_14_gram118_run32 : Option (Grid 12) := box26365_14_gram118_run32Rows.map Grid.ofRows
private theorem box26365_14_gram118_run32_eq : (box26365_14_gram118_run0.bind (run row26365Orientation.signs 2 0x931091a6)) = box26365_14_gram118_run32 := by decide +kernel

private theorem box26365_14_gram118_run : box26365_14_gram117_left.bind (run row26365Orientation.signs 34 0x931091a691a5a19561949364a9536392a9629042a251934190415321a297a386a18691a5a39563946194219493645293a9536392a9629642a251a821a321532132402140) = box26365_14_gram118_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0x931091a691a5a19561949364a9536392a9629042a251934190415321a297a386a18691a5a39563946194219493645293a9536392a9629642a251a821a321532132402140 box26365_14_gram118_run0_eq (box26365_14_gram118_run32_eq)

def box26365_14_gram118 : Tree 12 := .close 34 0x931091a691a5a19561949364a9536392a9629042a251934190415321a297a386a18691a5a39563946194219493645293a9536392a9629642a251a821a321532132402140
private theorem box26365_14_gram118_checked : box26365_14_gram118.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram117_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram118_run (by decide +kernel)

private def box26365_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram117_right.bind (run row26365Orientation.signs 13 0xa195a962a25191402140a186619421949042904191a5a9629642))).map Grid.toRows)
private def box26365_14_gram119_run0 : Option (Grid 12) := box26365_14_gram119_run0Rows.map Grid.ofRows
private theorem box26365_14_gram119_run0_eq : (box26365_14_gram117_right.bind (run row26365Orientation.signs 13 0xa195a962a25191402140a186619421949042904191a5a9629642)) = box26365_14_gram119_run0 := by decide +kernel

private theorem box26365_14_gram119_run : box26365_14_gram117_right.bind (run row26365Orientation.signs 13 0xa195a962a25191402140a186619421949042904191a5a9629642) = box26365_14_gram119_run0 :=
  box26365_14_gram119_run0_eq

def box26365_14_gram119 : Tree 12 := .close 13 0xa195a962a25191402140a186619421949042904191a5a9629642
private theorem box26365_14_gram119_checked : box26365_14_gram119.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram117_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram119_run (by decide +kernel)

def box26365_14_gram117 : Tree 12 := .split 45 0x52935321a2975293a953a962a251a3215321a297a1655293a953a96265a1a251a3215321a297a1655293a95365a1a251a3215321a386a18661945293a82153219140a297a1656394219465935293a953639290729642a261a321 2 4 (-117888479404515) box26365_14_gram118 box26365_14_gram119
private theorem box26365_14_gram117_checked : box26365_14_gram117.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram116_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram117_run box26365_14_gram117_left_eq box26365_14_gram117_right_eq box26365_14_gram118_checked box26365_14_gram119_checked

private def box26365_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram116_right.bind (run row26365Orientation.signs 28 0xa195a962a25191402140a297a18661942194a9519041a82191a5a195a962a251a18661945293a82153219140a2762194769290729642a261))).map Grid.toRows)
private def box26365_14_gram120_run0 : Option (Grid 12) := box26365_14_gram120_run0Rows.map Grid.ofRows
private theorem box26365_14_gram120_run0_eq : (box26365_14_gram116_right.bind (run row26365Orientation.signs 28 0xa195a962a25191402140a297a18661942194a9519041a82191a5a195a962a251a18661945293a82153219140a2762194769290729642a261)) = box26365_14_gram120_run0 := by decide +kernel

private theorem box26365_14_gram120_run : box26365_14_gram116_right.bind (run row26365Orientation.signs 28 0xa195a962a25191402140a297a18661942194a9519041a82191a5a195a962a251a18661945293a82153219140a2762194769290729642a261) = box26365_14_gram120_run0 :=
  box26365_14_gram120_run0_eq

def box26365_14_gram120 : Tree 12 := .close 28 0xa195a962a25191402140a297a18661942194a9519041a82191a5a195a962a251a18661945293a82153219140a2762194769290729642a261
private theorem box26365_14_gram120_checked : box26365_14_gram120.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram120_run (by decide +kernel)

def box26365_14_gram116 : Tree 12 := .split 39 0xa386a186a821a297a953a261a321a386a186a951a821a186a276a1656194659376429041a821532163409140a276a16563942194a264659352937692749263929072964270426042913232402140 2 9 (-135980553827215) box26365_14_gram117 box26365_14_gram120
private theorem box26365_14_gram116_checked : box26365_14_gram116.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram115_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram116_run box26365_14_gram116_left_eq box26365_14_gram116_right_eq box26365_14_gram117_checked box26365_14_gram120_checked

private def box26365_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram115_right.bind (run row26365Orientation.signs 7 0x9041913090727092907270427492))).map Grid.toRows)
private def box26365_14_gram121_run0 : Option (Grid 12) := box26365_14_gram121_run0Rows.map Grid.ofRows
private theorem box26365_14_gram121_run0_eq : (box26365_14_gram115_right.bind (run row26365Orientation.signs 7 0x9041913090727092907270427492)) = box26365_14_gram121_run0 := by decide +kernel

private theorem box26365_14_gram121_run : box26365_14_gram115_right.bind (run row26365Orientation.signs 7 0x9041913090727092907270427492) = box26365_14_gram121_run0 :=
  box26365_14_gram121_run0_eq

private def box26365_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram121_run0 0 0 2 9 (-135980553827215) false).map Grid.toRows)
private def box26365_14_gram121_left : Option (Grid 12) := box26365_14_gram121_leftRows.map Grid.ofRows
private theorem box26365_14_gram121_left_eq : splitChild? row26365Orientation.signs box26365_14_gram121_run0 0 0 2 9 (-135980553827215) false = box26365_14_gram121_left := by decide +kernel

private def box26365_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram121_run0 0 0 2 9 (-135980553827215) true).map Grid.toRows)
private def box26365_14_gram121_right : Option (Grid 12) := box26365_14_gram121_rightRows.map Grid.ofRows
private theorem box26365_14_gram121_right_eq : splitChild? row26365Orientation.signs box26365_14_gram121_run0 0 0 2 9 (-135980553827215) true = box26365_14_gram121_right := by decide +kernel

private def box26365_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram121_left.bind (run row26365Orientation.signs 3 0x749270929072))).map Grid.toRows)
private def box26365_14_gram122_run0 : Option (Grid 12) := box26365_14_gram122_run0Rows.map Grid.ofRows
private theorem box26365_14_gram122_run0_eq : (box26365_14_gram121_left.bind (run row26365Orientation.signs 3 0x749270929072)) = box26365_14_gram122_run0 := by decide +kernel

private theorem box26365_14_gram122_run : box26365_14_gram121_left.bind (run row26365Orientation.signs 3 0x749270929072) = box26365_14_gram122_run0 :=
  box26365_14_gram122_run0_eq

private def box26365_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram122_run0 0 0 2 4 (-110391231137977) false).map Grid.toRows)
private def box26365_14_gram122_left : Option (Grid 12) := box26365_14_gram122_leftRows.map Grid.ofRows
private theorem box26365_14_gram122_left_eq : splitChild? row26365Orientation.signs box26365_14_gram122_run0 0 0 2 4 (-110391231137977) false = box26365_14_gram122_left := by decide +kernel

private def box26365_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram122_run0 0 0 2 4 (-110391231137977) true).map Grid.toRows)
private def box26365_14_gram122_right : Option (Grid 12) := box26365_14_gram122_rightRows.map Grid.ofRows
private theorem box26365_14_gram122_right_eq : splitChild? row26365Orientation.signs box26365_14_gram122_run0 0 0 2 4 (-110391231137977) true = box26365_14_gram122_right := by decide +kernel

private def box26365_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram122_left.bind (run row26365Orientation.signs 4 0x7290924070929042))).map Grid.toRows)
private def box26365_14_gram123_run0 : Option (Grid 12) := box26365_14_gram123_run0Rows.map Grid.ofRows
private theorem box26365_14_gram123_run0_eq : (box26365_14_gram122_left.bind (run row26365Orientation.signs 4 0x7290924070929042)) = box26365_14_gram123_run0 := by decide +kernel

private theorem box26365_14_gram123_run : box26365_14_gram122_left.bind (run row26365Orientation.signs 4 0x7290924070929042) = box26365_14_gram123_run0 :=
  box26365_14_gram123_run0_eq

def box26365_14_gram123 : Tree 12 := .close 4 0x7290924070929042
private theorem box26365_14_gram123_checked : box26365_14_gram123.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram122_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram123_run (by decide +kernel)

private def box26365_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram122_right.bind (run row26365Orientation.signs 1 0x7420))).map Grid.toRows)
private def box26365_14_gram124_run0 : Option (Grid 12) := box26365_14_gram124_run0Rows.map Grid.ofRows
private theorem box26365_14_gram124_run0_eq : (box26365_14_gram122_right.bind (run row26365Orientation.signs 1 0x7420)) = box26365_14_gram124_run0 := by decide +kernel

private theorem box26365_14_gram124_run : box26365_14_gram122_right.bind (run row26365Orientation.signs 1 0x7420) = box26365_14_gram124_run0 :=
  box26365_14_gram124_run0_eq

def box26365_14_gram124 : Tree 12 := .close 1 0x7420
private theorem box26365_14_gram124_checked : box26365_14_gram124.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram122_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram124_run (by decide +kernel)

def box26365_14_gram122 : Tree 12 := .split 3 0x749270929072 2 4 (-110391231137977) box26365_14_gram123 box26365_14_gram124
private theorem box26365_14_gram122_checked : box26365_14_gram122.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram121_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram122_run box26365_14_gram122_left_eq box26365_14_gram122_right_eq box26365_14_gram123_checked box26365_14_gram124_checked

private def box26365_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram121_right.bind (run row26365Orientation.signs 19 0xa186a19561948143a84284323290a960964093409140a074749270926092907296429042a061))).map Grid.toRows)
private def box26365_14_gram125_run0 : Option (Grid 12) := box26365_14_gram125_run0Rows.map Grid.ofRows
private theorem box26365_14_gram125_run0_eq : (box26365_14_gram121_right.bind (run row26365Orientation.signs 19 0xa186a19561948143a84284323290a960964093409140a074749270926092907296429042a061)) = box26365_14_gram125_run0 := by decide +kernel

private theorem box26365_14_gram125_run : box26365_14_gram121_right.bind (run row26365Orientation.signs 19 0xa186a19561948143a84284323290a960964093409140a074749270926092907296429042a061) = box26365_14_gram125_run0 :=
  box26365_14_gram125_run0_eq

def box26365_14_gram125 : Tree 12 := .close 19 0xa186a19561948143a84284323290a960964093409140a074749270926092907296429042a061
private theorem box26365_14_gram125_checked : box26365_14_gram125.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram121_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram125_run (by decide +kernel)

def box26365_14_gram121 : Tree 12 := .split 7 0x9041913090727092907270427492 2 9 (-135980553827215) box26365_14_gram122 box26365_14_gram125
private theorem box26365_14_gram121_checked : box26365_14_gram121.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram115_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram121_run box26365_14_gram121_left_eq box26365_14_gram121_right_eq box26365_14_gram122_checked box26365_14_gram125_checked

def box26365_14_gram115 : Tree 12 := .split 1 0x7492 2 4 (-114139855271246) box26365_14_gram116 box26365_14_gram121
private theorem box26365_14_gram115_checked : box26365_14_gram115.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram115_run box26365_14_gram115_left_eq box26365_14_gram115_right_eq box26365_14_gram116_checked box26365_14_gram121_checked

private def box26365_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram114_right.bind (run row26365Orientation.signs 11 0x91409072709290417096769274926092964290429132))).map Grid.toRows)
private def box26365_14_gram126_run0 : Option (Grid 12) := box26365_14_gram126_run0Rows.map Grid.ofRows
private theorem box26365_14_gram126_run0_eq : (box26365_14_gram114_right.bind (run row26365Orientation.signs 11 0x91409072709290417096769274926092964290429132)) = box26365_14_gram126_run0 := by decide +kernel

private theorem box26365_14_gram126_run : box26365_14_gram114_right.bind (run row26365Orientation.signs 11 0x91409072709290417096769274926092964290429132) = box26365_14_gram126_run0 :=
  box26365_14_gram126_run0_eq

private def box26365_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram126_run0 0 0 2 4 (-114139855271246) false).map Grid.toRows)
private def box26365_14_gram126_left : Option (Grid 12) := box26365_14_gram126_leftRows.map Grid.ofRows
private theorem box26365_14_gram126_left_eq : splitChild? row26365Orientation.signs box26365_14_gram126_run0 0 0 2 4 (-114139855271246) false = box26365_14_gram126_left := by decide +kernel

private def box26365_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram126_run0 0 0 2 4 (-114139855271246) true).map Grid.toRows)
private def box26365_14_gram126_right : Option (Grid 12) := box26365_14_gram126_rightRows.map Grid.ofRows
private theorem box26365_14_gram126_right_eq : splitChild? row26365Orientation.signs box26365_14_gram126_run0 0 0 2 4 (-114139855271246) true = box26365_14_gram126_right := by decide +kernel

private def box26365_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram126_left.bind (run row26365Orientation.signs 25 0xa251a186a821a2515321a1865293a8215321a276a165659352937642634063942194a2648043749260929642843232402140))).map Grid.toRows)
private def box26365_14_gram127_run0 : Option (Grid 12) := box26365_14_gram127_run0Rows.map Grid.ofRows
private theorem box26365_14_gram127_run0_eq : (box26365_14_gram126_left.bind (run row26365Orientation.signs 25 0xa251a186a821a2515321a1865293a8215321a276a165659352937642634063942194a2648043749260929642843232402140)) = box26365_14_gram127_run0 := by decide +kernel

private theorem box26365_14_gram127_run : box26365_14_gram126_left.bind (run row26365Orientation.signs 25 0xa251a186a821a2515321a1865293a8215321a276a165659352937642634063942194a2648043749260929642843232402140) = box26365_14_gram127_run0 :=
  box26365_14_gram127_run0_eq

private def box26365_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram127_run0 0 0 2 9 (-124696112609477) false).map Grid.toRows)
private def box26365_14_gram127_left : Option (Grid 12) := box26365_14_gram127_leftRows.map Grid.ofRows
private theorem box26365_14_gram127_left_eq : splitChild? row26365Orientation.signs box26365_14_gram127_run0 0 0 2 9 (-124696112609477) false = box26365_14_gram127_left := by decide +kernel

private def box26365_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram127_run0 0 0 2 9 (-124696112609477) true).map Grid.toRows)
private def box26365_14_gram127_right : Option (Grid 12) := box26365_14_gram127_rightRows.map Grid.ofRows
private theorem box26365_14_gram127_right_eq : splitChild? row26365Orientation.signs box26365_14_gram127_run0 0 0 2 9 (-124696112609477) true = box26365_14_gram127_right := by decide +kernel

private def box26365_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram127_left.bind (run row26365Orientation.signs 31 0x86a1a861614081a6a186a19561946092a9629042a2519041a18691a561945293a962a251a82153219140a186a27661942194936452937692639290729642))).map Grid.toRows)
private def box26365_14_gram128_run0 : Option (Grid 12) := box26365_14_gram128_run0Rows.map Grid.ofRows
private theorem box26365_14_gram128_run0_eq : (box26365_14_gram127_left.bind (run row26365Orientation.signs 31 0x86a1a861614081a6a186a19561946092a9629042a2519041a18691a561945293a962a251a82153219140a186a27661942194936452937692639290729642)) = box26365_14_gram128_run0 := by decide +kernel

private theorem box26365_14_gram128_run : box26365_14_gram127_left.bind (run row26365Orientation.signs 31 0x86a1a861614081a6a186a19561946092a9629042a2519041a18691a561945293a962a251a82153219140a186a27661942194936452937692639290729642) = box26365_14_gram128_run0 :=
  box26365_14_gram128_run0_eq

def box26365_14_gram128 : Tree 12 := .close 31 0x86a1a861614081a6a186a19561946092a9629042a2519041a18691a561945293a962a251a82153219140a186a27661942194936452937692639290729642
private theorem box26365_14_gram128_checked : box26365_14_gram128.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram127_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram128_run (by decide +kernel)

private def box26365_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram127_right.bind (run row26365Orientation.signs 18 0xa186a1958143a962a251a821846091406140a186a276219452937692609296429042a821))).map Grid.toRows)
private def box26365_14_gram129_run0 : Option (Grid 12) := box26365_14_gram129_run0Rows.map Grid.ofRows
private theorem box26365_14_gram129_run0_eq : (box26365_14_gram127_right.bind (run row26365Orientation.signs 18 0xa186a1958143a962a251a821846091406140a186a276219452937692609296429042a821)) = box26365_14_gram129_run0 := by decide +kernel

private theorem box26365_14_gram129_run : box26365_14_gram127_right.bind (run row26365Orientation.signs 18 0xa186a1958143a962a251a821846091406140a186a276219452937692609296429042a821) = box26365_14_gram129_run0 :=
  box26365_14_gram129_run0_eq

def box26365_14_gram129 : Tree 12 := .close 18 0xa186a1958143a962a251a821846091406140a186a276219452937692609296429042a821
private theorem box26365_14_gram129_checked : box26365_14_gram129.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram127_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram129_run (by decide +kernel)

def box26365_14_gram127 : Tree 12 := .split 25 0xa251a186a821a2515321a1865293a8215321a276a165659352937642634063942194a2648043749260929642843232402140 2 9 (-124696112609477) box26365_14_gram128 box26365_14_gram129
private theorem box26365_14_gram127_checked : box26365_14_gram127.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram127_run box26365_14_gram127_left_eq box26365_14_gram127_right_eq box26365_14_gram128_checked box26365_14_gram129_checked

private def box26365_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram126_right.bind (run row26365Orientation.signs 28 0xa953a962a352a251532196403240a386a186a27652938143a842764260428432329093406340614021406310219474926092964290427420))).map Grid.toRows)
private def box26365_14_gram130_run0 : Option (Grid 12) := box26365_14_gram130_run0Rows.map Grid.ofRows
private theorem box26365_14_gram130_run0_eq : (box26365_14_gram126_right.bind (run row26365Orientation.signs 28 0xa953a962a352a251532196403240a386a186a27652938143a842764260428432329093406340614021406310219474926092964290427420)) = box26365_14_gram130_run0 := by decide +kernel

private theorem box26365_14_gram130_run : box26365_14_gram126_right.bind (run row26365Orientation.signs 28 0xa953a962a352a251532196403240a386a186a27652938143a842764260428432329093406340614021406310219474926092964290427420) = box26365_14_gram130_run0 :=
  box26365_14_gram130_run0_eq

def box26365_14_gram130 : Tree 12 := .close 28 0xa953a962a352a251532196403240a386a186a27652938143a842764260428432329093406340614021406310219474926092964290427420
private theorem box26365_14_gram130_checked : box26365_14_gram130.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram126_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram130_run (by decide +kernel)

def box26365_14_gram126 : Tree 12 := .split 11 0x91409072709290417096769274926092964290429132 2 4 (-114139855271246) box26365_14_gram127 box26365_14_gram130
private theorem box26365_14_gram126_checked : box26365_14_gram126.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram126_run box26365_14_gram126_left_eq box26365_14_gram126_right_eq box26365_14_gram127_checked box26365_14_gram130_checked

def box26365_14_gram114 : Tree 12 := .split 0 0x0 2 9 (-130338333218346) box26365_14_gram115 box26365_14_gram126
private theorem box26365_14_gram114_checked : box26365_14_gram114.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram108_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram114_run box26365_14_gram114_left_eq box26365_14_gram114_right_eq box26365_14_gram115_checked box26365_14_gram126_checked

def box26365_14_gram108 : Tree 12 := .split 0 0x0 2 4 (-121637103537784) box26365_14_gram109 box26365_14_gram114
theorem box26365_14_gram108_checked : box26365_14_gram108.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram108_run box26365_14_gram108_left_eq box26365_14_gram108_right_eq box26365_14_gram109_checked box26365_14_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
