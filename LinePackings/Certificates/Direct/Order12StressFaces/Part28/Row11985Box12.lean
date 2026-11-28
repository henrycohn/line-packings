module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11985_12_start : Option (Grid 12) := box11985_12_startRows.map Grid.ofRows
private theorem box11985_12_start_eq : (some (angleStart row11985Pattern row11985Cuts (208221114021707, 208590549928640))) = box11985_12_start := by decide +kernel

private def box11985_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_start.bind (run row11985Orientation.signs 8 0x2130a3b892b6b276b372937263723270))).map Grid.toRows)
private def box11985_12_gram0_run0 : Option (Grid 12) := box11985_12_gram0_run0Rows.map Grid.ofRows
private theorem box11985_12_gram0_run0_eq : (box11985_12_start.bind (run row11985Orientation.signs 8 0x2130a3b892b6b276b372937263723270)) = box11985_12_gram0_run0 := by decide +kernel

private theorem box11985_12_gram0_run : box11985_12_start.bind (run row11985Orientation.signs 8 0x2130a3b892b6b276b372937263723270) = box11985_12_gram0_run0 :=
  box11985_12_gram0_run0_eq

private def box11985_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram0_run0 0 0 5 11 (-115134239152676) false).map Grid.toRows)
private def box11985_12_gram0_left : Option (Grid 12) := box11985_12_gram0_leftRows.map Grid.ofRows
private theorem box11985_12_gram0_left_eq : splitChild? row11985Orientation.signs box11985_12_gram0_run0 0 0 5 11 (-115134239152676) false = box11985_12_gram0_left := by decide +kernel

private def box11985_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram0_run0 0 0 5 11 (-115134239152676) true).map Grid.toRows)
private def box11985_12_gram0_right : Option (Grid 12) := box11985_12_gram0_rightRows.map Grid.ofRows
private theorem box11985_12_gram0_right_eq : splitChild? row11985Orientation.signs box11985_12_gram0_run0 0 0 5 11 (-115134239152676) true = box11985_12_gram0_right := by decide +kernel

private def box11985_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram0_left.bind (run row11985Orientation.signs 20 0x82b576b2937274ba54ba42b9a7b853b792b6b596b2964296875353b865b753b792b6b29692b5b495))).map Grid.toRows)
private def box11985_12_gram1_run0 : Option (Grid 12) := box11985_12_gram1_run0Rows.map Grid.ofRows
private theorem box11985_12_gram1_run0_eq : (box11985_12_gram0_left.bind (run row11985Orientation.signs 20 0x82b576b2937274ba54ba42b9a7b853b792b6b596b2964296875353b865b753b792b6b29692b5b495)) = box11985_12_gram1_run0 := by decide +kernel

private theorem box11985_12_gram1_run : box11985_12_gram0_left.bind (run row11985Orientation.signs 20 0x82b576b2937274ba54ba42b9a7b853b792b6b596b2964296875353b865b753b792b6b29692b5b495) = box11985_12_gram1_run0 :=
  box11985_12_gram1_run0_eq

private def box11985_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram1_run0 0 0 5 9 (-60880377984985) false).map Grid.toRows)
private def box11985_12_gram1_left : Option (Grid 12) := box11985_12_gram1_leftRows.map Grid.ofRows
private theorem box11985_12_gram1_left_eq : splitChild? row11985Orientation.signs box11985_12_gram1_run0 0 0 5 9 (-60880377984985) false = box11985_12_gram1_left := by decide +kernel

private def box11985_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram1_run0 0 0 5 9 (-60880377984985) true).map Grid.toRows)
private def box11985_12_gram1_right : Option (Grid 12) := box11985_12_gram1_rightRows.map Grid.ofRows
private theorem box11985_12_gram1_right_eq : splitChild? row11985Orientation.signs box11985_12_gram1_run0 0 0 5 9 (-60880377984985) true = box11985_12_gram1_right := by decide +kernel

private def box11985_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram1_left.bind (run row11985Orientation.signs 14 0x72417421213042b9329892b674a6b296a7b592b582b5b4957495b592))).map Grid.toRows)
private def box11985_12_gram2_run0 : Option (Grid 12) := box11985_12_gram2_run0Rows.map Grid.ofRows
private theorem box11985_12_gram2_run0_eq : (box11985_12_gram1_left.bind (run row11985Orientation.signs 14 0x72417421213042b9329892b674a6b296a7b592b582b5b4957495b592)) = box11985_12_gram2_run0 := by decide +kernel

private theorem box11985_12_gram2_run : box11985_12_gram1_left.bind (run row11985Orientation.signs 14 0x72417421213042b9329892b674a6b296a7b592b582b5b4957495b592) = box11985_12_gram2_run0 :=
  box11985_12_gram2_run0_eq

def box11985_12_gram2 : Tree 12 := .close 14 0x72417421213042b9329892b674a6b296a7b592b582b5b4957495b592
private theorem box11985_12_gram2_checked : box11985_12_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_12_gram2_run (by decide +kernel)

private def box11985_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram1_right.bind (run row11985Orientation.signs 9 0x405250323241423140312130439593853285))).map Grid.toRows)
private def box11985_12_gram3_run0 : Option (Grid 12) := box11985_12_gram3_run0Rows.map Grid.ofRows
private theorem box11985_12_gram3_run0_eq : (box11985_12_gram1_right.bind (run row11985Orientation.signs 9 0x405250323241423140312130439593853285)) = box11985_12_gram3_run0 := by decide +kernel

private theorem box11985_12_gram3_run : box11985_12_gram1_right.bind (run row11985Orientation.signs 9 0x405250323241423140312130439593853285) = box11985_12_gram3_run0 :=
  box11985_12_gram3_run0_eq

def box11985_12_gram3 : Tree 12 := .close 9 0x405250323241423140312130439593853285
private theorem box11985_12_gram3_checked : box11985_12_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram3_run (by decide +kernel)

def box11985_12_gram1 : Tree 12 := .split 20 0x82b576b2937274ba54ba42b9a7b853b792b6b596b2964296875353b865b753b792b6b29692b5b495 5 9 (-60880377984985) box11985_12_gram2 box11985_12_gram3
private theorem box11985_12_gram1_checked : box11985_12_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_12_gram1_run box11985_12_gram1_left_eq box11985_12_gram1_right_eq box11985_12_gram2_checked box11985_12_gram3_checked

private theorem box11985_12_gram4_run : box11985_12_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_12_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_12_gram0_right

private def box11985_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram0_right 0 0 5 9 (-104702738867983) false).map Grid.toRows)
private def box11985_12_gram4_left : Option (Grid 12) := box11985_12_gram4_leftRows.map Grid.ofRows
private theorem box11985_12_gram4_left_eq : splitChild? row11985Orientation.signs box11985_12_gram0_right 0 0 5 9 (-104702738867983) false = box11985_12_gram4_left := by decide +kernel

private def box11985_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram0_right 0 0 5 9 (-104702738867983) true).map Grid.toRows)
private def box11985_12_gram4_right : Option (Grid 12) := box11985_12_gram4_rightRows.map Grid.ofRows
private theorem box11985_12_gram4_right_eq : splitChild? row11985Orientation.signs box11985_12_gram0_right 0 0 5 9 (-104702738867983) true = box11985_12_gram4_right := by decide +kernel

private def box11985_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram4_left.bind (run row11985Orientation.signs 3 0x92b6b2969275))).map Grid.toRows)
private def box11985_12_gram5_run0 : Option (Grid 12) := box11985_12_gram5_run0Rows.map Grid.ofRows
private theorem box11985_12_gram5_run0_eq : (box11985_12_gram4_left.bind (run row11985Orientation.signs 3 0x92b6b2969275)) = box11985_12_gram5_run0 := by decide +kernel

private theorem box11985_12_gram5_run : box11985_12_gram4_left.bind (run row11985Orientation.signs 3 0x92b6b2969275) = box11985_12_gram5_run0 :=
  box11985_12_gram5_run0_eq

private def box11985_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram5_run0 0 0 5 11 (-70861200318567) false).map Grid.toRows)
private def box11985_12_gram5_left : Option (Grid 12) := box11985_12_gram5_leftRows.map Grid.ofRows
private theorem box11985_12_gram5_left_eq : splitChild? row11985Orientation.signs box11985_12_gram5_run0 0 0 5 11 (-70861200318567) false = box11985_12_gram5_left := by decide +kernel

private def box11985_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram5_run0 0 0 5 11 (-70861200318567) true).map Grid.toRows)
private def box11985_12_gram5_right : Option (Grid 12) := box11985_12_gram5_rightRows.map Grid.ofRows
private theorem box11985_12_gram5_right_eq : splitChild? row11985Orientation.signs box11985_12_gram5_run0 0 0 5 11 (-70861200318567) true = box11985_12_gram5_right := by decide +kernel

private def box11985_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram5_left.bind (run row11985Orientation.signs 23 0x904242712130321074ba42b921b892b6b296a7b58295b19495b2b592b1729172b14242b992b6b296429692b5b495))).map Grid.toRows)
private def box11985_12_gram6_run0 : Option (Grid 12) := box11985_12_gram6_run0Rows.map Grid.ofRows
private theorem box11985_12_gram6_run0_eq : (box11985_12_gram5_left.bind (run row11985Orientation.signs 23 0x904242712130321074ba42b921b892b6b296a7b58295b19495b2b592b1729172b14242b992b6b296429692b5b495)) = box11985_12_gram6_run0 := by decide +kernel

private theorem box11985_12_gram6_run : box11985_12_gram5_left.bind (run row11985Orientation.signs 23 0x904242712130321074ba42b921b892b6b296a7b58295b19495b2b592b1729172b14242b992b6b296429692b5b495) = box11985_12_gram6_run0 :=
  box11985_12_gram6_run0_eq

def box11985_12_gram6 : Tree 12 := .close 23 0x904242712130321074ba42b921b892b6b296a7b58295b19495b2b592b1729172b14242b992b6b296429692b5b495
private theorem box11985_12_gram6_checked : box11985_12_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11985_12_gram6_run (by decide +kernel)

private def box11985_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram5_right.bind (run row11985Orientation.signs 4 0xa5b7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_12_gram7_run0 : Option (Grid 12) := box11985_12_gram7_run0Rows.map Grid.ofRows
private theorem box11985_12_gram7_run0_eq : (box11985_12_gram5_right.bind (run row11985Orientation.signs 4 0xa5b7a7b5b5a7a7b5)) = box11985_12_gram7_run0 := by decide +kernel

private theorem box11985_12_gram7_run : box11985_12_gram5_right.bind (run row11985Orientation.signs 4 0xa5b7a7b5b5a7a7b5) = box11985_12_gram7_run0 :=
  box11985_12_gram7_run0_eq

def box11985_12_gram7 : Tree 12 := .close 4 0xa5b7a7b5b5a7a7b5
private theorem box11985_12_gram7_checked : box11985_12_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram7_run (by decide +kernel)

def box11985_12_gram5 : Tree 12 := .split 3 0x92b6b2969275 5 11 (-70861200318567) box11985_12_gram6 box11985_12_gram7
private theorem box11985_12_gram5_checked : box11985_12_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11985_12_gram5_run box11985_12_gram5_left_eq box11985_12_gram5_right_eq box11985_12_gram6_checked box11985_12_gram7_checked

private theorem box11985_12_gram8_run : box11985_12_gram4_right.bind (run row11985Orientation.signs 0 0x0) = box11985_12_gram4_right :=
  run_from_zero row11985Orientation.signs 0 box11985_12_gram4_right

private def box11985_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram4_right 0 0 5 11 (-70861200318567) false).map Grid.toRows)
private def box11985_12_gram8_left : Option (Grid 12) := box11985_12_gram8_leftRows.map Grid.ofRows
private theorem box11985_12_gram8_left_eq : splitChild? row11985Orientation.signs box11985_12_gram4_right 0 0 5 11 (-70861200318567) false = box11985_12_gram8_left := by decide +kernel

private def box11985_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram4_right 0 0 5 11 (-70861200318567) true).map Grid.toRows)
private def box11985_12_gram8_right : Option (Grid 12) := box11985_12_gram8_rightRows.map Grid.ofRows
private theorem box11985_12_gram8_right_eq : splitChild? row11985Orientation.signs box11985_12_gram4_right 0 0 5 11 (-70861200318567) true = box11985_12_gram8_right := by decide +kernel

private theorem box11985_12_gram9_run : box11985_12_gram8_left.bind (run row11985Orientation.signs 0 0x0) = box11985_12_gram8_left :=
  run_from_zero row11985Orientation.signs 0 box11985_12_gram8_left

private def box11985_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram8_left 0 0 5 9 (-65645450176221) false).map Grid.toRows)
private def box11985_12_gram9_left : Option (Grid 12) := box11985_12_gram9_leftRows.map Grid.ofRows
private theorem box11985_12_gram9_left_eq : splitChild? row11985Orientation.signs box11985_12_gram8_left 0 0 5 9 (-65645450176221) false = box11985_12_gram9_left := by decide +kernel

private def box11985_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram8_left 0 0 5 9 (-65645450176221) true).map Grid.toRows)
private def box11985_12_gram9_right : Option (Grid 12) := box11985_12_gram9_rightRows.map Grid.ofRows
private theorem box11985_12_gram9_right_eq : splitChild? row11985Orientation.signs box11985_12_gram8_left 0 0 5 9 (-65645450176221) true = box11985_12_gram9_right := by decide +kernel

private def box11985_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram9_left.bind (run row11985Orientation.signs 1 0x7495))).map Grid.toRows)
private def box11985_12_gram10_run0 : Option (Grid 12) := box11985_12_gram10_run0Rows.map Grid.ofRows
private theorem box11985_12_gram10_run0_eq : (box11985_12_gram9_left.bind (run row11985Orientation.signs 1 0x7495)) = box11985_12_gram10_run0 := by decide +kernel

private theorem box11985_12_gram10_run : box11985_12_gram9_left.bind (run row11985Orientation.signs 1 0x7495) = box11985_12_gram10_run0 :=
  box11985_12_gram10_run0_eq

private def box11985_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram10_run0 0 0 5 11 (-92997719735622) false).map Grid.toRows)
private def box11985_12_gram10_left : Option (Grid 12) := box11985_12_gram10_leftRows.map Grid.ofRows
private theorem box11985_12_gram10_left_eq : splitChild? row11985Orientation.signs box11985_12_gram10_run0 0 0 5 11 (-92997719735622) false = box11985_12_gram10_left := by decide +kernel

private def box11985_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram10_run0 0 0 5 11 (-92997719735622) true).map Grid.toRows)
private def box11985_12_gram10_right : Option (Grid 12) := box11985_12_gram10_rightRows.map Grid.ofRows
private theorem box11985_12_gram10_right_eq : splitChild? row11985Orientation.signs box11985_12_gram10_run0 0 0 5 11 (-92997719735622) true = box11985_12_gram10_right := by decide +kernel

private def box11985_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram10_left.bind (run row11985Orientation.signs 32 0x5194517454717451742151ba51b7b194a1947194518381b2b17291725142429792b6b296a97672a5b19497b276b29172a2b572a592b6b296a2b52130a2b892b6b2968295328574ba54ba53b853b792b642b6b296a7b592b582b5b495))).map Grid.toRows)
private def box11985_12_gram11_run0 : Option (Grid 12) := box11985_12_gram11_run0Rows.map Grid.ofRows
private theorem box11985_12_gram11_run0_eq : (box11985_12_gram10_left.bind (run row11985Orientation.signs 32 0x5194517454717451742151ba51b7b194a1947194518381b2b17291725142429792b6b296a97672a5b19497b276b29172a2b572a592b6b296a2b52130a2b892b6b2968295328574ba54ba53b853b792b642b6b296a7b592b582b5b495)) = box11985_12_gram11_run0 := by decide +kernel

private def box11985_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram11_run0.bind (run row11985Orientation.signs 14 0x5194517454717451742151ba51b7b194a1947194518381b2b1729172))).map Grid.toRows)
private def box11985_12_gram11_run32 : Option (Grid 12) := box11985_12_gram11_run32Rows.map Grid.ofRows
private theorem box11985_12_gram11_run32_eq : (box11985_12_gram11_run0.bind (run row11985Orientation.signs 14 0x5194517454717451742151ba51b7b194a1947194518381b2b1729172)) = box11985_12_gram11_run32 := by decide +kernel

private theorem box11985_12_gram11_run : box11985_12_gram10_left.bind (run row11985Orientation.signs 46 0x5194517454717451742151ba51b7b194a1947194518381b2b17291725142429792b6b296a97672a5b19497b276b29172a2b572a592b6b296a2b52130a2b892b6b2968295328574ba54ba53b853b792b642b6b296a7b592b582b5b495) = box11985_12_gram11_run32 :=
  run_from_eq row11985Orientation.signs 32 14 0x5194517454717451742151ba51b7b194a1947194518381b2b17291725142429792b6b296a97672a5b19497b276b29172a2b572a592b6b296a2b52130a2b892b6b2968295328574ba54ba53b853b792b642b6b296a7b592b582b5b495 box11985_12_gram11_run0_eq (box11985_12_gram11_run32_eq)

def box11985_12_gram11 : Tree 12 := .close 46 0x5194517454717451742151ba51b7b194a1947194518381b2b17291725142429792b6b296a97672a5b19497b276b29172a2b572a592b6b296a2b52130a2b892b6b2968295328574ba54ba53b853b792b642b6b296a7b592b582b5b495
private theorem box11985_12_gram11_checked : box11985_12_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box11985_12_gram11_run (by decide +kernel)

private def box11985_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram10_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_12_gram12_run0 : Option (Grid 12) := box11985_12_gram12_run0Rows.map Grid.ofRows
private theorem box11985_12_gram12_run0_eq : (box11985_12_gram10_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_12_gram12_run0 := by decide +kernel

private theorem box11985_12_gram12_run : box11985_12_gram10_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_12_gram12_run0 :=
  box11985_12_gram12_run0_eq

private def box11985_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram12_run0 0 0 5 9 (-85174094522102) false).map Grid.toRows)
private def box11985_12_gram12_left : Option (Grid 12) := box11985_12_gram12_leftRows.map Grid.ofRows
private theorem box11985_12_gram12_left_eq : splitChild? row11985Orientation.signs box11985_12_gram12_run0 0 0 5 9 (-85174094522102) false = box11985_12_gram12_left := by decide +kernel

private def box11985_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram12_run0 0 0 5 9 (-85174094522102) true).map Grid.toRows)
private def box11985_12_gram12_right : Option (Grid 12) := box11985_12_gram12_rightRows.map Grid.ofRows
private theorem box11985_12_gram12_right_eq : splitChild? row11985Orientation.signs box11985_12_gram12_run0 0 0 5 9 (-85174094522102) true = box11985_12_gram12_right := by decide +kernel

private def box11985_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram12_left.bind (run row11985Orientation.signs 11 0x72a5a2b5a285829592b6b29692b642a6b29692b5b495))).map Grid.toRows)
private def box11985_12_gram13_run0 : Option (Grid 12) := box11985_12_gram13_run0Rows.map Grid.ofRows
private theorem box11985_12_gram13_run0_eq : (box11985_12_gram12_left.bind (run row11985Orientation.signs 11 0x72a5a2b5a285829592b6b29692b642a6b29692b5b495)) = box11985_12_gram13_run0 := by decide +kernel

private theorem box11985_12_gram13_run : box11985_12_gram12_left.bind (run row11985Orientation.signs 11 0x72a5a2b5a285829592b6b29692b642a6b29692b5b495) = box11985_12_gram13_run0 :=
  box11985_12_gram13_run0_eq

private def box11985_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram13_run0 0 0 5 11 (-81929460027095) false).map Grid.toRows)
private def box11985_12_gram13_left : Option (Grid 12) := box11985_12_gram13_leftRows.map Grid.ofRows
private theorem box11985_12_gram13_left_eq : splitChild? row11985Orientation.signs box11985_12_gram13_run0 0 0 5 11 (-81929460027095) false = box11985_12_gram13_left := by decide +kernel

private def box11985_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram13_run0 0 0 5 11 (-81929460027095) true).map Grid.toRows)
private def box11985_12_gram13_right : Option (Grid 12) := box11985_12_gram13_rightRows.map Grid.ofRows
private theorem box11985_12_gram13_right_eq : splitChild? row11985Orientation.signs box11985_12_gram13_run0 0 0 5 11 (-81929460027095) true = box11985_12_gram13_right := by decide +kernel

private def box11985_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram13_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5))).map Grid.toRows)
private def box11985_12_gram14_run0 : Option (Grid 12) := box11985_12_gram14_run0Rows.map Grid.ofRows
private theorem box11985_12_gram14_run0_eq : (box11985_12_gram13_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5)) = box11985_12_gram14_run0 := by decide +kernel

private theorem box11985_12_gram14_run : box11985_12_gram13_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5) = box11985_12_gram14_run0 :=
  box11985_12_gram14_run0_eq

def box11985_12_gram14 : Tree 12 := .close 8 0x3120217474ba42b992b6b296a7b592b5
private theorem box11985_12_gram14_checked : box11985_12_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box11985_12_gram14_run (by decide +kernel)

private def box11985_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram13_right.bind (run row11985Orientation.signs 17 0x9174718391728172974192b6b29672a57194917274baa7b597b587b5a2b5b89587b2))).map Grid.toRows)
private def box11985_12_gram15_run0 : Option (Grid 12) := box11985_12_gram15_run0Rows.map Grid.ofRows
private theorem box11985_12_gram15_run0_eq : (box11985_12_gram13_right.bind (run row11985Orientation.signs 17 0x9174718391728172974192b6b29672a57194917274baa7b597b587b5a2b5b89587b2)) = box11985_12_gram15_run0 := by decide +kernel

private theorem box11985_12_gram15_run : box11985_12_gram13_right.bind (run row11985Orientation.signs 17 0x9174718391728172974192b6b29672a57194917274baa7b597b587b5a2b5b89587b2) = box11985_12_gram15_run0 :=
  box11985_12_gram15_run0_eq

def box11985_12_gram15 : Tree 12 := .close 17 0x9174718391728172974192b6b29672a57194917274baa7b597b587b5a2b5b89587b2
private theorem box11985_12_gram15_checked : box11985_12_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram15_run (by decide +kernel)

def box11985_12_gram13 : Tree 12 := .split 11 0x72a5a2b5a285829592b6b29692b642a6b29692b5b495 5 11 (-81929460027095) box11985_12_gram14 box11985_12_gram15
private theorem box11985_12_gram13_checked : box11985_12_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box11985_12_gram13_run box11985_12_gram13_left_eq box11985_12_gram13_right_eq box11985_12_gram14_checked box11985_12_gram15_checked

private def box11985_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram12_right.bind (run row11985Orientation.signs 5 0x92b6b2858295a97597b5))).map Grid.toRows)
private def box11985_12_gram16_run0 : Option (Grid 12) := box11985_12_gram16_run0Rows.map Grid.ofRows
private theorem box11985_12_gram16_run0_eq : (box11985_12_gram12_right.bind (run row11985Orientation.signs 5 0x92b6b2858295a97597b5)) = box11985_12_gram16_run0 := by decide +kernel

private theorem box11985_12_gram16_run : box11985_12_gram12_right.bind (run row11985Orientation.signs 5 0x92b6b2858295a97597b5) = box11985_12_gram16_run0 :=
  box11985_12_gram16_run0_eq

private def box11985_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram16_run0 0 0 5 11 (-81929460027095) false).map Grid.toRows)
private def box11985_12_gram16_left : Option (Grid 12) := box11985_12_gram16_leftRows.map Grid.ofRows
private theorem box11985_12_gram16_left_eq : splitChild? row11985Orientation.signs box11985_12_gram16_run0 0 0 5 11 (-81929460027095) false = box11985_12_gram16_left := by decide +kernel

private def box11985_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram16_run0 0 0 5 11 (-81929460027095) true).map Grid.toRows)
private def box11985_12_gram16_right : Option (Grid 12) := box11985_12_gram16_rightRows.map Grid.ofRows
private theorem box11985_12_gram16_right_eq : splitChild? row11985Orientation.signs box11985_12_gram16_run0 0 0 5 11 (-81929460027095) true = box11985_12_gram16_right := by decide +kernel

private def box11985_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram16_left.bind (run row11985Orientation.signs 14 0x31202197917491a4a197917274ba92b6b296a9b5a7b597b592b5b495))).map Grid.toRows)
private def box11985_12_gram17_run0 : Option (Grid 12) := box11985_12_gram17_run0Rows.map Grid.ofRows
private theorem box11985_12_gram17_run0_eq : (box11985_12_gram16_left.bind (run row11985Orientation.signs 14 0x31202197917491a4a197917274ba92b6b296a9b5a7b597b592b5b495)) = box11985_12_gram17_run0 := by decide +kernel

private theorem box11985_12_gram17_run : box11985_12_gram16_left.bind (run row11985Orientation.signs 14 0x31202197917491a4a197917274ba92b6b296a9b5a7b597b592b5b495) = box11985_12_gram17_run0 :=
  box11985_12_gram17_run0_eq

def box11985_12_gram17 : Tree 12 := .close 14 0x31202197917491a4a197917274ba92b6b296a9b5a7b597b592b5b495
private theorem box11985_12_gram17_checked : box11985_12_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box11985_12_gram17_run (by decide +kernel)

private def box11985_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram16_right.bind (run row11985Orientation.signs 3 0x87baa7b582b5))).map Grid.toRows)
private def box11985_12_gram18_run0 : Option (Grid 12) := box11985_12_gram18_run0Rows.map Grid.ofRows
private theorem box11985_12_gram18_run0_eq : (box11985_12_gram16_right.bind (run row11985Orientation.signs 3 0x87baa7b582b5)) = box11985_12_gram18_run0 := by decide +kernel

private theorem box11985_12_gram18_run : box11985_12_gram16_right.bind (run row11985Orientation.signs 3 0x87baa7b582b5) = box11985_12_gram18_run0 :=
  box11985_12_gram18_run0_eq

private def box11985_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram18_run0 0 0 5 9 (-75409772349162) false).map Grid.toRows)
private def box11985_12_gram18_left : Option (Grid 12) := box11985_12_gram18_leftRows.map Grid.ofRows
private theorem box11985_12_gram18_left_eq : splitChild? row11985Orientation.signs box11985_12_gram18_run0 0 0 5 9 (-75409772349162) false = box11985_12_gram18_left := by decide +kernel

private def box11985_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram18_run0 0 0 5 9 (-75409772349162) true).map Grid.toRows)
private def box11985_12_gram18_right : Option (Grid 12) := box11985_12_gram18_rightRows.map Grid.ofRows
private theorem box11985_12_gram18_right_eq : splitChild? row11985Orientation.signs box11985_12_gram18_run0 0 0 5 9 (-75409772349162) true = box11985_12_gram18_right := by decide +kernel

private def box11985_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram18_left.bind (run row11985Orientation.signs 12 0x219772859265917474ba65b9b4a9a9b597b587b5b895b495))).map Grid.toRows)
private def box11985_12_gram19_run0 : Option (Grid 12) := box11985_12_gram19_run0Rows.map Grid.ofRows
private theorem box11985_12_gram19_run0_eq : (box11985_12_gram18_left.bind (run row11985Orientation.signs 12 0x219772859265917474ba65b9b4a9a9b597b587b5b895b495)) = box11985_12_gram19_run0 := by decide +kernel

private theorem box11985_12_gram19_run : box11985_12_gram18_left.bind (run row11985Orientation.signs 12 0x219772859265917474ba65b9b4a9a9b597b587b5b895b495) = box11985_12_gram19_run0 :=
  box11985_12_gram19_run0_eq

def box11985_12_gram19 : Tree 12 := .close 12 0x219772859265917474ba65b9b4a9a9b597b587b5b895b495
private theorem box11985_12_gram19_checked : box11985_12_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box11985_12_gram19_run (by decide +kernel)

private def box11985_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram18_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_12_gram20_run0 : Option (Grid 12) := box11985_12_gram20_run0Rows.map Grid.ofRows
private theorem box11985_12_gram20_run0_eq : (box11985_12_gram18_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5)) = box11985_12_gram20_run0 := by decide +kernel

private theorem box11985_12_gram20_run : box11985_12_gram18_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5) = box11985_12_gram20_run0 :=
  box11985_12_gram20_run0_eq

def box11985_12_gram20 : Tree 12 := .close 8 0x21979265917474ba65b9b4a9a9b597b5
private theorem box11985_12_gram20_checked : box11985_12_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram20_run (by decide +kernel)

def box11985_12_gram18 : Tree 12 := .split 3 0x87baa7b582b5 5 9 (-75409772349162) box11985_12_gram19 box11985_12_gram20
private theorem box11985_12_gram18_checked : box11985_12_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box11985_12_gram18_run box11985_12_gram18_left_eq box11985_12_gram18_right_eq box11985_12_gram19_checked box11985_12_gram20_checked

def box11985_12_gram16 : Tree 12 := .split 5 0x92b6b2858295a97597b5 5 11 (-81929460027095) box11985_12_gram17 box11985_12_gram18
private theorem box11985_12_gram16_checked : box11985_12_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box11985_12_gram16_run box11985_12_gram16_left_eq box11985_12_gram16_right_eq box11985_12_gram17_checked box11985_12_gram18_checked

def box11985_12_gram12 : Tree 12 := .split 1 0xa7b5 5 9 (-85174094522102) box11985_12_gram13 box11985_12_gram16
private theorem box11985_12_gram12_checked : box11985_12_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_12_gram12_run box11985_12_gram12_left_eq box11985_12_gram12_right_eq box11985_12_gram13_checked box11985_12_gram16_checked

def box11985_12_gram10 : Tree 12 := .split 1 0x7495 5 11 (-92997719735622) box11985_12_gram11 box11985_12_gram12
private theorem box11985_12_gram10_checked : box11985_12_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box11985_12_gram10_run box11985_12_gram10_left_eq box11985_12_gram10_right_eq box11985_12_gram11_checked box11985_12_gram12_checked

private theorem box11985_12_gram21_run : box11985_12_gram9_right.bind (run row11985Orientation.signs 0 0x0) = box11985_12_gram9_right :=
  run_from_zero row11985Orientation.signs 0 box11985_12_gram9_right

private def box11985_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram9_right 0 0 5 11 (-92997719735622) false).map Grid.toRows)
private def box11985_12_gram21_left : Option (Grid 12) := box11985_12_gram21_leftRows.map Grid.ofRows
private theorem box11985_12_gram21_left_eq : splitChild? row11985Orientation.signs box11985_12_gram9_right 0 0 5 11 (-92997719735622) false = box11985_12_gram21_left := by decide +kernel

private def box11985_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram9_right 0 0 5 11 (-92997719735622) true).map Grid.toRows)
private def box11985_12_gram21_right : Option (Grid 12) := box11985_12_gram21_rightRows.map Grid.ofRows
private theorem box11985_12_gram21_right_eq : splitChild? row11985Orientation.signs box11985_12_gram9_right 0 0 5 11 (-92997719735622) true = box11985_12_gram21_right := by decide +kernel

private def box11985_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram21_left.bind (run row11985Orientation.signs 6 0xa37554ba53b853b7a7b5b495))).map Grid.toRows)
private def box11985_12_gram22_run0 : Option (Grid 12) := box11985_12_gram22_run0Rows.map Grid.ofRows
private theorem box11985_12_gram22_run0_eq : (box11985_12_gram21_left.bind (run row11985Orientation.signs 6 0xa37554ba53b853b7a7b5b495)) = box11985_12_gram22_run0 := by decide +kernel

private theorem box11985_12_gram22_run : box11985_12_gram21_left.bind (run row11985Orientation.signs 6 0xa37554ba53b853b7a7b5b495) = box11985_12_gram22_run0 :=
  box11985_12_gram22_run0_eq

private def box11985_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram22_run0 0 0 5 9 (-46116805830340) false).map Grid.toRows)
private def box11985_12_gram22_left : Option (Grid 12) := box11985_12_gram22_leftRows.map Grid.ofRows
private theorem box11985_12_gram22_left_eq : splitChild? row11985Orientation.signs box11985_12_gram22_run0 0 0 5 9 (-46116805830340) false = box11985_12_gram22_left := by decide +kernel

private def box11985_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram22_run0 0 0 5 9 (-46116805830340) true).map Grid.toRows)
private def box11985_12_gram22_right : Option (Grid 12) := box11985_12_gram22_rightRows.map Grid.ofRows
private theorem box11985_12_gram22_right_eq : splitChild? row11985Orientation.signs box11985_12_gram22_run0 0 0 5 9 (-46116805830340) true = box11985_12_gram22_right := by decide +kernel

private def box11985_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram22_left.bind (run row11985Orientation.signs 10 0x92b6b29621303295a97554ba92b6b29692b5b495))).map Grid.toRows)
private def box11985_12_gram23_run0 : Option (Grid 12) := box11985_12_gram23_run0Rows.map Grid.ofRows
private theorem box11985_12_gram23_run0_eq : (box11985_12_gram22_left.bind (run row11985Orientation.signs 10 0x92b6b29621303295a97554ba92b6b29692b5b495)) = box11985_12_gram23_run0 := by decide +kernel

private theorem box11985_12_gram23_run : box11985_12_gram22_left.bind (run row11985Orientation.signs 10 0x92b6b29621303295a97554ba92b6b29692b5b495) = box11985_12_gram23_run0 :=
  box11985_12_gram23_run0_eq

private def box11985_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram23_run0 0 0 5 11 (-104065979444149) false).map Grid.toRows)
private def box11985_12_gram23_left : Option (Grid 12) := box11985_12_gram23_leftRows.map Grid.ofRows
private theorem box11985_12_gram23_left_eq : splitChild? row11985Orientation.signs box11985_12_gram23_run0 0 0 5 11 (-104065979444149) false = box11985_12_gram23_left := by decide +kernel

private def box11985_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram23_run0 0 0 5 11 (-104065979444149) true).map Grid.toRows)
private def box11985_12_gram23_right : Option (Grid 12) := box11985_12_gram23_rightRows.map Grid.ofRows
private theorem box11985_12_gram23_right_eq : splitChild? row11985Orientation.signs box11985_12_gram23_run0 0 0 5 11 (-104065979444149) true = box11985_12_gram23_right := by decide +kernel

private def box11985_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram23_left.bind (run row11985Orientation.signs 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495))).map Grid.toRows)
private def box11985_12_gram24_run0 : Option (Grid 12) := box11985_12_gram24_run0Rows.map Grid.ofRows
private theorem box11985_12_gram24_run0_eq : (box11985_12_gram23_left.bind (run row11985Orientation.signs 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495)) = box11985_12_gram24_run0 := by decide +kernel

private theorem box11985_12_gram24_run : box11985_12_gram23_left.bind (run row11985Orientation.signs 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495) = box11985_12_gram24_run0 :=
  box11985_12_gram24_run0_eq

def box11985_12_gram24 : Tree 12 := .close 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495
private theorem box11985_12_gram24_checked : box11985_12_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box11985_12_gram24_run (by decide +kernel)

private def box11985_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram23_right.bind (run row11985Orientation.signs 10 0x917491a791a4a194917274baa9b5a7b597b5b495))).map Grid.toRows)
private def box11985_12_gram25_run0 : Option (Grid 12) := box11985_12_gram25_run0Rows.map Grid.ofRows
private theorem box11985_12_gram25_run0_eq : (box11985_12_gram23_right.bind (run row11985Orientation.signs 10 0x917491a791a4a194917274baa9b5a7b597b5b495)) = box11985_12_gram25_run0 := by decide +kernel

private theorem box11985_12_gram25_run : box11985_12_gram23_right.bind (run row11985Orientation.signs 10 0x917491a791a4a194917274baa9b5a7b597b5b495) = box11985_12_gram25_run0 :=
  box11985_12_gram25_run0_eq

def box11985_12_gram25 : Tree 12 := .close 10 0x917491a791a4a194917274baa9b5a7b597b5b495
private theorem box11985_12_gram25_checked : box11985_12_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram25_run (by decide +kernel)

def box11985_12_gram23 : Tree 12 := .split 10 0x92b6b29621303295a97554ba92b6b29692b5b495 5 11 (-104065979444149) box11985_12_gram24 box11985_12_gram25
private theorem box11985_12_gram23_checked : box11985_12_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box11985_12_gram23_run box11985_12_gram23_left_eq box11985_12_gram23_right_eq box11985_12_gram24_checked box11985_12_gram25_checked

private def box11985_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram22_right.bind (run row11985Orientation.signs 32 0x403143104095908590a45062a0414031431060544031431050b843a6a194b0849172b072403163a892b643a686956395b285a085a875708382738732213065b9a9b597b58795b4958495829532959385a975))).map Grid.toRows)
private def box11985_12_gram26_run0 : Option (Grid 12) := box11985_12_gram26_run0Rows.map Grid.ofRows
private theorem box11985_12_gram26_run0_eq : (box11985_12_gram22_right.bind (run row11985Orientation.signs 32 0x403143104095908590a45062a0414031431060544031431050b843a6a194b0849172b072403163a892b643a686956395b285a085a875708382738732213065b9a9b597b58795b4958495829532959385a975)) = box11985_12_gram26_run0 := by decide +kernel

private def box11985_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram26_run0.bind (run row11985Orientation.signs 9 0x403143104095908590a45062a04140314310))).map Grid.toRows)
private def box11985_12_gram26_run32 : Option (Grid 12) := box11985_12_gram26_run32Rows.map Grid.ofRows
private theorem box11985_12_gram26_run32_eq : (box11985_12_gram26_run0.bind (run row11985Orientation.signs 9 0x403143104095908590a45062a04140314310)) = box11985_12_gram26_run32 := by decide +kernel

private theorem box11985_12_gram26_run : box11985_12_gram22_right.bind (run row11985Orientation.signs 41 0x403143104095908590a45062a0414031431060544031431050b843a6a194b0849172b072403163a892b643a686956395b285a085a875708382738732213065b9a9b597b58795b4958495829532959385a975) = box11985_12_gram26_run32 :=
  run_from_eq row11985Orientation.signs 32 9 0x403143104095908590a45062a0414031431060544031431050b843a6a194b0849172b072403163a892b643a686956395b285a085a875708382738732213065b9a9b597b58795b4958495829532959385a975 box11985_12_gram26_run0_eq (box11985_12_gram26_run32_eq)

def box11985_12_gram26 : Tree 12 := .close 41 0x403143104095908590a45062a0414031431060544031431050b843a6a194b0849172b072403163a892b643a686956395b285a085a875708382738732213065b9a9b597b58795b4958495829532959385a975
private theorem box11985_12_gram26_checked : box11985_12_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram26_run (by decide +kernel)

def box11985_12_gram22 : Tree 12 := .split 6 0xa37554ba53b853b7a7b5b495 5 9 (-46116805830340) box11985_12_gram23 box11985_12_gram26
private theorem box11985_12_gram22_checked : box11985_12_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box11985_12_gram22_run box11985_12_gram22_left_eq box11985_12_gram22_right_eq box11985_12_gram23_checked box11985_12_gram26_checked

private def box11985_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram21_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_12_gram27_run0 : Option (Grid 12) := box11985_12_gram27_run0Rows.map Grid.ofRows
private theorem box11985_12_gram27_run0_eq : (box11985_12_gram21_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_12_gram27_run0 := by decide +kernel

private theorem box11985_12_gram27_run : box11985_12_gram21_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_12_gram27_run0 :=
  box11985_12_gram27_run0_eq

private def box11985_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram27_run0 0 0 5 9 (-46116805830340) false).map Grid.toRows)
private def box11985_12_gram27_left : Option (Grid 12) := box11985_12_gram27_leftRows.map Grid.ofRows
private theorem box11985_12_gram27_left_eq : splitChild? row11985Orientation.signs box11985_12_gram27_run0 0 0 5 9 (-46116805830340) false = box11985_12_gram27_left := by decide +kernel

private def box11985_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram27_run0 0 0 5 9 (-46116805830340) true).map Grid.toRows)
private def box11985_12_gram27_right : Option (Grid 12) := box11985_12_gram27_rightRows.map Grid.ofRows
private theorem box11985_12_gram27_right_eq : splitChild? row11985Orientation.signs box11985_12_gram27_run0 0 0 5 9 (-46116805830340) true = box11985_12_gram27_right := by decide +kernel

private def box11985_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram27_left.bind (run row11985Orientation.signs 2 0xb495a975))).map Grid.toRows)
private def box11985_12_gram28_run0 : Option (Grid 12) := box11985_12_gram28_run0Rows.map Grid.ofRows
private theorem box11985_12_gram28_run0_eq : (box11985_12_gram27_left.bind (run row11985Orientation.signs 2 0xb495a975)) = box11985_12_gram28_run0 := by decide +kernel

private theorem box11985_12_gram28_run : box11985_12_gram27_left.bind (run row11985Orientation.signs 2 0xb495a975) = box11985_12_gram28_run0 :=
  box11985_12_gram28_run0_eq

private def box11985_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram28_run0 0 0 5 11 (-81929460027095) false).map Grid.toRows)
private def box11985_12_gram28_left : Option (Grid 12) := box11985_12_gram28_leftRows.map Grid.ofRows
private theorem box11985_12_gram28_left_eq : splitChild? row11985Orientation.signs box11985_12_gram28_run0 0 0 5 11 (-81929460027095) false = box11985_12_gram28_left := by decide +kernel

private def box11985_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram28_run0 0 0 5 11 (-81929460027095) true).map Grid.toRows)
private def box11985_12_gram28_right : Option (Grid 12) := box11985_12_gram28_rightRows.map Grid.ofRows
private theorem box11985_12_gram28_right_eq : splitChild? row11985Orientation.signs box11985_12_gram28_run0 0 0 5 11 (-81929460027095) true = box11985_12_gram28_right := by decide +kernel

private def box11985_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram28_left.bind (run row11985Orientation.signs 2 0x91a4a9b5))).map Grid.toRows)
private def box11985_12_gram29_run0 : Option (Grid 12) := box11985_12_gram29_run0Rows.map Grid.ofRows
private theorem box11985_12_gram29_run0_eq : (box11985_12_gram28_left.bind (run row11985Orientation.signs 2 0x91a4a9b5)) = box11985_12_gram29_run0 := by decide +kernel

private theorem box11985_12_gram29_run : box11985_12_gram28_left.bind (run row11985Orientation.signs 2 0x91a4a9b5) = box11985_12_gram29_run0 :=
  box11985_12_gram29_run0_eq

private def box11985_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram29_run0 0 0 5 9 (-55881128003281) false).map Grid.toRows)
private def box11985_12_gram29_left : Option (Grid 12) := box11985_12_gram29_leftRows.map Grid.ofRows
private theorem box11985_12_gram29_left_eq : splitChild? row11985Orientation.signs box11985_12_gram29_run0 0 0 5 9 (-55881128003281) false = box11985_12_gram29_left := by decide +kernel

private def box11985_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram29_run0 0 0 5 9 (-55881128003281) true).map Grid.toRows)
private def box11985_12_gram29_right : Option (Grid 12) := box11985_12_gram29_rightRows.map Grid.ofRows
private theorem box11985_12_gram29_right_eq : splitChild? row11985Orientation.signs box11985_12_gram29_run0 0 0 5 9 (-55881128003281) true = box11985_12_gram29_right := by decide +kernel

private def box11985_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram29_left.bind (run row11985Orientation.signs 9 0x21979265917474ba65b9b4a9a9b597b5b495))).map Grid.toRows)
private def box11985_12_gram30_run0 : Option (Grid 12) := box11985_12_gram30_run0Rows.map Grid.ofRows
private theorem box11985_12_gram30_run0_eq : (box11985_12_gram29_left.bind (run row11985Orientation.signs 9 0x21979265917474ba65b9b4a9a9b597b5b495)) = box11985_12_gram30_run0 := by decide +kernel

private theorem box11985_12_gram30_run : box11985_12_gram29_left.bind (run row11985Orientation.signs 9 0x21979265917474ba65b9b4a9a9b597b5b495) = box11985_12_gram30_run0 :=
  box11985_12_gram30_run0_eq

def box11985_12_gram30 : Tree 12 := .close 9 0x21979265917474ba65b9b4a9a9b597b5b495
private theorem box11985_12_gram30_checked : box11985_12_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box11985_12_gram30_run (by decide +kernel)

private def box11985_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram29_right.bind (run row11985Orientation.signs 9 0x21979265917474ba65b9b4a9a9b597b5b495))).map Grid.toRows)
private def box11985_12_gram31_run0 : Option (Grid 12) := box11985_12_gram31_run0Rows.map Grid.ofRows
private theorem box11985_12_gram31_run0_eq : (box11985_12_gram29_right.bind (run row11985Orientation.signs 9 0x21979265917474ba65b9b4a9a9b597b5b495)) = box11985_12_gram31_run0 := by decide +kernel

private theorem box11985_12_gram31_run : box11985_12_gram29_right.bind (run row11985Orientation.signs 9 0x21979265917474ba65b9b4a9a9b597b5b495) = box11985_12_gram31_run0 :=
  box11985_12_gram31_run0_eq

def box11985_12_gram31 : Tree 12 := .close 9 0x21979265917474ba65b9b4a9a9b597b5b495
private theorem box11985_12_gram31_checked : box11985_12_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram31_run (by decide +kernel)

def box11985_12_gram29 : Tree 12 := .split 2 0x91a4a9b5 5 9 (-55881128003281) box11985_12_gram30 box11985_12_gram31
private theorem box11985_12_gram29_checked : box11985_12_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box11985_12_gram29_run box11985_12_gram29_left_eq box11985_12_gram29_right_eq box11985_12_gram30_checked box11985_12_gram31_checked

private def box11985_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram28_right.bind (run row11985Orientation.signs 27 0x219772a59174a27121303210219791a4a197a285a875a1947194917287b58295926591a487ba74ba65b9b4a9a9b5a7b597b5a2b5b895))).map Grid.toRows)
private def box11985_12_gram32_run0 : Option (Grid 12) := box11985_12_gram32_run0Rows.map Grid.ofRows
private theorem box11985_12_gram32_run0_eq : (box11985_12_gram28_right.bind (run row11985Orientation.signs 27 0x219772a59174a27121303210219791a4a197a285a875a1947194917287b58295926591a487ba74ba65b9b4a9a9b5a7b597b5a2b5b895)) = box11985_12_gram32_run0 := by decide +kernel

private theorem box11985_12_gram32_run : box11985_12_gram28_right.bind (run row11985Orientation.signs 27 0x219772a59174a27121303210219791a4a197a285a875a1947194917287b58295926591a487ba74ba65b9b4a9a9b5a7b597b5a2b5b895) = box11985_12_gram32_run0 :=
  box11985_12_gram32_run0_eq

def box11985_12_gram32 : Tree 12 := .close 27 0x219772a59174a27121303210219791a4a197a285a875a1947194917287b58295926591a487ba74ba65b9b4a9a9b5a7b597b5a2b5b895
private theorem box11985_12_gram32_checked : box11985_12_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram32_run (by decide +kernel)

def box11985_12_gram28 : Tree 12 := .split 2 0xb495a975 5 11 (-81929460027095) box11985_12_gram29 box11985_12_gram32
private theorem box11985_12_gram28_checked : box11985_12_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box11985_12_gram28_run box11985_12_gram28_left_eq box11985_12_gram28_right_eq box11985_12_gram29_checked box11985_12_gram32_checked

private def box11985_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram27_right.bind (run row11985Orientation.signs 1 0xa975))).map Grid.toRows)
private def box11985_12_gram33_run0 : Option (Grid 12) := box11985_12_gram33_run0Rows.map Grid.ofRows
private theorem box11985_12_gram33_run0_eq : (box11985_12_gram27_right.bind (run row11985Orientation.signs 1 0xa975)) = box11985_12_gram33_run0 := by decide +kernel

private theorem box11985_12_gram33_run : box11985_12_gram27_right.bind (run row11985Orientation.signs 1 0xa975) = box11985_12_gram33_run0 :=
  box11985_12_gram33_run0_eq

private def box11985_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram33_run0 0 0 5 11 (-81929460027095) false).map Grid.toRows)
private def box11985_12_gram33_left : Option (Grid 12) := box11985_12_gram33_leftRows.map Grid.ofRows
private theorem box11985_12_gram33_left_eq : splitChild? row11985Orientation.signs box11985_12_gram33_run0 0 0 5 11 (-81929460027095) false = box11985_12_gram33_left := by decide +kernel

private def box11985_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_12_gram33_run0 0 0 5 11 (-81929460027095) true).map Grid.toRows)
private def box11985_12_gram33_right : Option (Grid 12) := box11985_12_gram33_rightRows.map Grid.ofRows
private theorem box11985_12_gram33_right_eq : splitChild? row11985Orientation.signs box11985_12_gram33_run0 0 0 5 11 (-81929460027095) true = box11985_12_gram33_right := by decide +kernel

private def box11985_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram33_left.bind (run row11985Orientation.signs 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_12_gram34_run0 : Option (Grid 12) := box11985_12_gram34_run0Rows.map Grid.ofRows
private theorem box11985_12_gram34_run0_eq : (box11985_12_gram33_left.bind (run row11985Orientation.signs 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5)) = box11985_12_gram34_run0 := by decide +kernel

private theorem box11985_12_gram34_run : box11985_12_gram33_left.bind (run row11985Orientation.signs 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5) = box11985_12_gram34_run0 :=
  box11985_12_gram34_run0_eq

def box11985_12_gram34 : Tree 12 := .close 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5
private theorem box11985_12_gram34_checked : box11985_12_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box11985_12_gram34_run (by decide +kernel)

private def box11985_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram33_right.bind (run row11985Orientation.signs 14 0x9174917221303210219774a676957295926591a465b9a9b5a7b597b5))).map Grid.toRows)
private def box11985_12_gram35_run0 : Option (Grid 12) := box11985_12_gram35_run0Rows.map Grid.ofRows
private theorem box11985_12_gram35_run0_eq : (box11985_12_gram33_right.bind (run row11985Orientation.signs 14 0x9174917221303210219774a676957295926591a465b9a9b5a7b597b5)) = box11985_12_gram35_run0 := by decide +kernel

private theorem box11985_12_gram35_run : box11985_12_gram33_right.bind (run row11985Orientation.signs 14 0x9174917221303210219774a676957295926591a465b9a9b5a7b597b5) = box11985_12_gram35_run0 :=
  box11985_12_gram35_run0_eq

def box11985_12_gram35 : Tree 12 := .close 14 0x9174917221303210219774a676957295926591a465b9a9b5a7b597b5
private theorem box11985_12_gram35_checked : box11985_12_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram35_run (by decide +kernel)

def box11985_12_gram33 : Tree 12 := .split 1 0xa975 5 11 (-81929460027095) box11985_12_gram34 box11985_12_gram35
private theorem box11985_12_gram33_checked : box11985_12_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box11985_12_gram33_run box11985_12_gram33_left_eq box11985_12_gram33_right_eq box11985_12_gram34_checked box11985_12_gram35_checked

def box11985_12_gram27 : Tree 12 := .split 1 0xa7b5 5 9 (-46116805830340) box11985_12_gram28 box11985_12_gram33
private theorem box11985_12_gram27_checked : box11985_12_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box11985_12_gram27_run box11985_12_gram27_left_eq box11985_12_gram27_right_eq box11985_12_gram28_checked box11985_12_gram33_checked

def box11985_12_gram21 : Tree 12 := .split 0 0x0 5 11 (-92997719735622) box11985_12_gram22 box11985_12_gram27
private theorem box11985_12_gram21_checked : box11985_12_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box11985_12_gram21_run box11985_12_gram21_left_eq box11985_12_gram21_right_eq box11985_12_gram22_checked box11985_12_gram27_checked

def box11985_12_gram9 : Tree 12 := .split 0 0x0 5 9 (-65645450176221) box11985_12_gram10 box11985_12_gram21
private theorem box11985_12_gram9_checked : box11985_12_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box11985_12_gram9_run box11985_12_gram9_left_eq box11985_12_gram9_right_eq box11985_12_gram10_checked box11985_12_gram21_checked

private def box11985_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_12_gram8_right.bind (run row11985Orientation.signs 4 0xa5b7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_12_gram36_run0 : Option (Grid 12) := box11985_12_gram36_run0Rows.map Grid.ofRows
private theorem box11985_12_gram36_run0_eq : (box11985_12_gram8_right.bind (run row11985Orientation.signs 4 0xa5b7a7b5b5a7a7b5)) = box11985_12_gram36_run0 := by decide +kernel

private theorem box11985_12_gram36_run : box11985_12_gram8_right.bind (run row11985Orientation.signs 4 0xa5b7a7b5b5a7a7b5) = box11985_12_gram36_run0 :=
  box11985_12_gram36_run0_eq

def box11985_12_gram36 : Tree 12 := .close 4 0xa5b7a7b5b5a7a7b5
private theorem box11985_12_gram36_checked : box11985_12_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box11985_12_gram36_run (by decide +kernel)

def box11985_12_gram8 : Tree 12 := .split 0 0x0 5 11 (-70861200318567) box11985_12_gram9 box11985_12_gram36
private theorem box11985_12_gram8_checked : box11985_12_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11985_12_gram8_run box11985_12_gram8_left_eq box11985_12_gram8_right_eq box11985_12_gram9_checked box11985_12_gram36_checked

def box11985_12_gram4 : Tree 12 := .split 0 0x0 5 9 (-104702738867983) box11985_12_gram5 box11985_12_gram8
private theorem box11985_12_gram4_checked : box11985_12_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_12_gram4_run box11985_12_gram4_left_eq box11985_12_gram4_right_eq box11985_12_gram5_checked box11985_12_gram8_checked

def box11985_12_gram0 : Tree 12 := .split 8 0x2130a3b892b6b276b372937263723270 5 11 (-115134239152676) box11985_12_gram1 box11985_12_gram4
private theorem box11985_12_gram0_checked : box11985_12_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_12_start = true :=
  Tree.checkToFrom_split_eq box11985_12_gram0_run box11985_12_gram0_left_eq box11985_12_gram0_right_eq box11985_12_gram1_checked box11985_12_gram4_checked

def box11985_12 : CoherenceTree 12 := .box box11985_12_gram0

theorem box11985_12_checked : box11985_12.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11985_12_gram0)
    box11985_12_start_eq box11985_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
