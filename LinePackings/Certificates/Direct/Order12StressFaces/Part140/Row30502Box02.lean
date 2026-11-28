module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30502_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30502_2_start : Option (Grid 12) := box30502_2_startRows.map Grid.ofRows
private theorem box30502_2_start_eq : (some (angleStart row30502Pattern row30502Cuts (204526754952379, 204896190859312))) = box30502_2_start := by decide +kernel

private def box30502_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_start.bind (run row30502Orientation.signs 8 0x5086852050868520508685b250612160))).map Grid.toRows)
private def box30502_2_gram0_run0 : Option (Grid 12) := box30502_2_gram0_run0Rows.map Grid.ofRows
private theorem box30502_2_gram0_run0_eq : (box30502_2_start.bind (run row30502Orientation.signs 8 0x5086852050868520508685b250612160)) = box30502_2_gram0_run0 := by decide +kernel

private theorem box30502_2_gram0_run : box30502_2_start.bind (run row30502Orientation.signs 8 0x5086852050868520508685b250612160) = box30502_2_gram0_run0 :=
  box30502_2_gram0_run0_eq

private def box30502_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram0_run0 0 0 2 3 (110324860391599) false).map Grid.toRows)
private def box30502_2_gram0_left : Option (Grid 12) := box30502_2_gram0_leftRows.map Grid.ofRows
private theorem box30502_2_gram0_left_eq : splitChild? row30502Orientation.signs box30502_2_gram0_run0 0 0 2 3 (110324860391599) false = box30502_2_gram0_left := by decide +kernel

private def box30502_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram0_run0 0 0 2 3 (110324860391599) true).map Grid.toRows)
private def box30502_2_gram0_right : Option (Grid 12) := box30502_2_gram0_rightRows.map Grid.ofRows
private theorem box30502_2_gram0_right_eq : splitChild? row30502Orientation.signs box30502_2_gram0_run0 0 0 2 3 (110324860391599) true = box30502_2_gram0_right := by decide +kernel

private theorem box30502_2_gram1_run : box30502_2_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_2_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_2_gram0_left

private def box30502_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram0_left 0 0 0 5 (153440768071304) false).map Grid.toRows)
private def box30502_2_gram1_left : Option (Grid 12) := box30502_2_gram1_leftRows.map Grid.ofRows
private theorem box30502_2_gram1_left_eq : splitChild? row30502Orientation.signs box30502_2_gram0_left 0 0 0 5 (153440768071304) false = box30502_2_gram1_left := by decide +kernel

private def box30502_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram0_left 0 0 0 5 (153440768071304) true).map Grid.toRows)
private def box30502_2_gram1_right : Option (Grid 12) := box30502_2_gram1_rightRows.map Grid.ofRows
private theorem box30502_2_gram1_right_eq : splitChild? row30502Orientation.signs box30502_2_gram0_left 0 0 0 5 (153440768071304) true = box30502_2_gram1_right := by decide +kernel

private def box30502_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram1_left.bind (run row30502Orientation.signs 23 0xb820b21021b8b082b281b05121808260816081b5b182b1628062605221508120508681b5b6858152605285602150))).map Grid.toRows)
private def box30502_2_gram2_run0 : Option (Grid 12) := box30502_2_gram2_run0Rows.map Grid.ofRows
private theorem box30502_2_gram2_run0_eq : (box30502_2_gram1_left.bind (run row30502Orientation.signs 23 0xb820b21021b8b082b281b05121808260816081b5b182b1628062605221508120508681b5b6858152605285602150)) = box30502_2_gram2_run0 := by decide +kernel

private theorem box30502_2_gram2_run : box30502_2_gram1_left.bind (run row30502Orientation.signs 23 0xb820b21021b8b082b281b05121808260816081b5b182b1628062605221508120508681b5b6858152605285602150) = box30502_2_gram2_run0 :=
  box30502_2_gram2_run0_eq

def box30502_2_gram2 : Tree 12 := .close 23 0xb820b21021b8b082b281b05121808260816081b5b182b1628062605221508120508681b5b6858152605285602150
private theorem box30502_2_gram2_checked : box30502_2_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30502_2_gram2_run (by decide +kernel)

private def box30502_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram1_right.bind (run row30502Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30502_2_gram3_run0 : Option (Grid 12) := box30502_2_gram3_run0Rows.map Grid.ofRows
private theorem box30502_2_gram3_run0_eq : (box30502_2_gram1_right.bind (run row30502Orientation.signs 2 0x60522150)) = box30502_2_gram3_run0 := by decide +kernel

private theorem box30502_2_gram3_run : box30502_2_gram1_right.bind (run row30502Orientation.signs 2 0x60522150) = box30502_2_gram3_run0 :=
  box30502_2_gram3_run0_eq

private def box30502_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram3_run0 0 0 2 3 (63039195157742) false).map Grid.toRows)
private def box30502_2_gram3_left : Option (Grid 12) := box30502_2_gram3_leftRows.map Grid.ofRows
private theorem box30502_2_gram3_left_eq : splitChild? row30502Orientation.signs box30502_2_gram3_run0 0 0 2 3 (63039195157742) false = box30502_2_gram3_left := by decide +kernel

private def box30502_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram3_run0 0 0 2 3 (63039195157742) true).map Grid.toRows)
private def box30502_2_gram3_right : Option (Grid 12) := box30502_2_gram3_rightRows.map Grid.ofRows
private theorem box30502_2_gram3_right_eq : splitChild? row30502Orientation.signs box30502_2_gram3_run0 0 0 2 3 (63039195157742) true = box30502_2_gram3_right := by decide +kernel

private def box30502_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram3_left.bind (run row30502Orientation.signs 32 0xb031b32131b021b0b160b3203120b61061b821b860b8b265807381b231b2b382b0328761b061b680327081607160b1208120b61061758073b3828732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032))).map Grid.toRows)
private def box30502_2_gram4_run0 : Option (Grid 12) := box30502_2_gram4_run0Rows.map Grid.ofRows
private theorem box30502_2_gram4_run0_eq : (box30502_2_gram3_left.bind (run row30502Orientation.signs 32 0xb031b32131b021b0b160b3203120b61061b821b860b8b265807381b231b2b382b0328761b061b680327081607160b1208120b61061758073b3828732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032)) = box30502_2_gram4_run0 := by decide +kernel

private def box30502_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram4_run0.bind (run row30502Orientation.signs 18 0xb031b32131b021b0b160b3203120b61061b821b860b8b265807381b231b2b382b0328761))).map Grid.toRows)
private def box30502_2_gram4_run32 : Option (Grid 12) := box30502_2_gram4_run32Rows.map Grid.ofRows
private theorem box30502_2_gram4_run32_eq : (box30502_2_gram4_run0.bind (run row30502Orientation.signs 18 0xb031b32131b021b0b160b3203120b61061b821b860b8b265807381b231b2b382b0328761)) = box30502_2_gram4_run32 := by decide +kernel

private theorem box30502_2_gram4_run : box30502_2_gram3_left.bind (run row30502Orientation.signs 50 0xb031b32131b021b0b160b3203120b61061b821b860b8b265807381b231b2b382b0328761b061b680327081607160b1208120b61061758073b3828732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032) = box30502_2_gram4_run32 :=
  run_from_eq row30502Orientation.signs 32 18 0xb031b32131b021b0b160b3203120b61061b821b860b8b265807381b231b2b382b0328761b061b680327081607160b1208120b61061758073b3828732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032 box30502_2_gram4_run0_eq (box30502_2_gram4_run32_eq)

def box30502_2_gram4 : Tree 12 := .close 50 0xb031b32131b021b0b160b3203120b61061b821b860b8b265807381b231b2b382b0328761b061b680327081607160b1208120b61061758073b3828732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032
private theorem box30502_2_gram4_checked : box30502_2_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box30502_2_gram4_run (by decide +kernel)

private theorem box30502_2_gram5_run : box30502_2_gram3_right.bind (run row30502Orientation.signs 0 0x0) = box30502_2_gram3_right :=
  run_from_zero row30502Orientation.signs 0 box30502_2_gram3_right

private def box30502_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram3_right 0 0 0 5 (179168479465308) false).map Grid.toRows)
private def box30502_2_gram5_left : Option (Grid 12) := box30502_2_gram5_leftRows.map Grid.ofRows
private theorem box30502_2_gram5_left_eq : splitChild? row30502Orientation.signs box30502_2_gram3_right 0 0 0 5 (179168479465308) false = box30502_2_gram5_left := by decide +kernel

private def box30502_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram3_right 0 0 0 5 (179168479465308) true).map Grid.toRows)
private def box30502_2_gram5_right : Option (Grid 12) := box30502_2_gram5_rightRows.map Grid.ofRows
private theorem box30502_2_gram5_right_eq : splitChild? row30502Orientation.signs box30502_2_gram3_right 0 0 0 5 (179168479465308) true = box30502_2_gram5_right := by decide +kernel

private def box30502_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram5_left.bind (run row30502Orientation.signs 32 0x632161b0b68063803280318021808260316081b280b2b1823182b0826381b281b051618021808160312021b881b5b1826152856082608160216063208152605285602150))).map Grid.toRows)
private def box30502_2_gram6_run0 : Option (Grid 12) := box30502_2_gram6_run0Rows.map Grid.ofRows
private theorem box30502_2_gram6_run0_eq : (box30502_2_gram5_left.bind (run row30502Orientation.signs 32 0x632161b0b68063803280318021808260316081b280b2b1823182b0826381b281b051618021808160312021b881b5b1826152856082608160216063208152605285602150)) = box30502_2_gram6_run0 := by decide +kernel

private def box30502_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram6_run0.bind (run row30502Orientation.signs 2 0x632161b0))).map Grid.toRows)
private def box30502_2_gram6_run32 : Option (Grid 12) := box30502_2_gram6_run32Rows.map Grid.ofRows
private theorem box30502_2_gram6_run32_eq : (box30502_2_gram6_run0.bind (run row30502Orientation.signs 2 0x632161b0)) = box30502_2_gram6_run32 := by decide +kernel

private theorem box30502_2_gram6_run : box30502_2_gram5_left.bind (run row30502Orientation.signs 34 0x632161b0b68063803280318021808260316081b280b2b1823182b0826381b281b051618021808160312021b881b5b1826152856082608160216063208152605285602150) = box30502_2_gram6_run32 :=
  run_from_eq row30502Orientation.signs 32 2 0x632161b0b68063803280318021808260316081b280b2b1823182b0826381b281b051618021808160312021b881b5b1826152856082608160216063208152605285602150 box30502_2_gram6_run0_eq (box30502_2_gram6_run32_eq)

def box30502_2_gram6 : Tree 12 := .close 34 0x632161b0b68063803280318021808260316081b280b2b1823182b0826381b281b051618021808160312021b881b5b1826152856082608160216063208152605285602150
private theorem box30502_2_gram6_checked : box30502_2_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box30502_2_gram6_run (by decide +kernel)

private def box30502_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram5_right.bind (run row30502Orientation.signs 32 0xb08380b2b382b082b06182b032b0b680b160b32032b861b5b265b382b061b680b160b620b32061b5b265b182b082b061b680b051b621618081b2b1828160812081b5b1528152856060522150))).map Grid.toRows)
private def box30502_2_gram7_run0 : Option (Grid 12) := box30502_2_gram7_run0Rows.map Grid.ofRows
private theorem box30502_2_gram7_run0_eq : (box30502_2_gram5_right.bind (run row30502Orientation.signs 32 0xb08380b2b382b082b06182b032b0b680b160b32032b861b5b265b382b061b680b160b620b32061b5b265b182b082b061b680b051b621618081b2b1828160812081b5b1528152856060522150)) = box30502_2_gram7_run0 := by decide +kernel

private def box30502_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram7_run0.bind (run row30502Orientation.signs 6 0xb08380b2b382b082b06182b0))).map Grid.toRows)
private def box30502_2_gram7_run32 : Option (Grid 12) := box30502_2_gram7_run32Rows.map Grid.ofRows
private theorem box30502_2_gram7_run32_eq : (box30502_2_gram7_run0.bind (run row30502Orientation.signs 6 0xb08380b2b382b082b06182b0)) = box30502_2_gram7_run32 := by decide +kernel

private theorem box30502_2_gram7_run : box30502_2_gram5_right.bind (run row30502Orientation.signs 38 0xb08380b2b382b082b06182b032b0b680b160b32032b861b5b265b382b061b680b160b620b32061b5b265b182b082b061b680b051b621618081b2b1828160812081b5b1528152856060522150) = box30502_2_gram7_run32 :=
  run_from_eq row30502Orientation.signs 32 6 0xb08380b2b382b082b06182b032b0b680b160b32032b861b5b265b382b061b680b160b620b32061b5b265b182b082b061b680b051b621618081b2b1828160812081b5b1528152856060522150 box30502_2_gram7_run0_eq (box30502_2_gram7_run32_eq)

def box30502_2_gram7 : Tree 12 := .close 38 0xb08380b2b382b082b06182b032b0b680b160b32032b861b5b265b382b061b680b160b620b32061b5b265b182b082b061b680b051b621618081b2b1828160812081b5b1528152856060522150
private theorem box30502_2_gram7_checked : box30502_2_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box30502_2_gram7_run (by decide +kernel)

def box30502_2_gram5 : Tree 12 := .split 0 0x0 0 5 (179168479465308) box30502_2_gram6 box30502_2_gram7
private theorem box30502_2_gram5_checked : box30502_2_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box30502_2_gram5_run box30502_2_gram5_left_eq box30502_2_gram5_right_eq box30502_2_gram6_checked box30502_2_gram7_checked

def box30502_2_gram3 : Tree 12 := .split 2 0x60522150 2 3 (63039195157742) box30502_2_gram4 box30502_2_gram5
private theorem box30502_2_gram3_checked : box30502_2_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_2_gram3_run box30502_2_gram3_left_eq box30502_2_gram3_right_eq box30502_2_gram4_checked box30502_2_gram5_checked

def box30502_2_gram1 : Tree 12 := .split 0 0x0 0 5 (153440768071304) box30502_2_gram2 box30502_2_gram3
private theorem box30502_2_gram1_checked : box30502_2_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_2_gram1_run box30502_2_gram1_left_eq box30502_2_gram1_right_eq box30502_2_gram2_checked box30502_2_gram3_checked

private def box30502_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram0_right.bind (run row30502Orientation.signs 2 0x81303120))).map Grid.toRows)
private def box30502_2_gram8_run0 : Option (Grid 12) := box30502_2_gram8_run0Rows.map Grid.ofRows
private theorem box30502_2_gram8_run0_eq : (box30502_2_gram0_right.bind (run row30502Orientation.signs 2 0x81303120)) = box30502_2_gram8_run0 := by decide +kernel

private theorem box30502_2_gram8_run : box30502_2_gram0_right.bind (run row30502Orientation.signs 2 0x81303120) = box30502_2_gram8_run0 :=
  box30502_2_gram8_run0_eq

private def box30502_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram8_run0 0 0 0 5 (153440768071304) false).map Grid.toRows)
private def box30502_2_gram8_left : Option (Grid 12) := box30502_2_gram8_leftRows.map Grid.ofRows
private theorem box30502_2_gram8_left_eq : splitChild? row30502Orientation.signs box30502_2_gram8_run0 0 0 0 5 (153440768071304) false = box30502_2_gram8_left := by decide +kernel

private def box30502_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram8_run0 0 0 0 5 (153440768071304) true).map Grid.toRows)
private def box30502_2_gram8_right : Option (Grid 12) := box30502_2_gram8_rightRows.map Grid.ofRows
private theorem box30502_2_gram8_right_eq : splitChild? row30502Orientation.signs box30502_2_gram8_run0 0 0 0 5 (153440768071304) true = box30502_2_gram8_right := by decide +kernel

private def box30502_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram8_left.bind (run row30502Orientation.signs 22 0x9083986380b2b082b0516380b065b182b162806290526052215063208120508681b5b6859075605285602150))).map Grid.toRows)
private def box30502_2_gram9_run0 : Option (Grid 12) := box30502_2_gram9_run0Rows.map Grid.ofRows
private theorem box30502_2_gram9_run0_eq : (box30502_2_gram8_left.bind (run row30502Orientation.signs 22 0x9083986380b2b082b0516380b065b182b162806290526052215063208120508681b5b6859075605285602150)) = box30502_2_gram9_run0 := by decide +kernel

private theorem box30502_2_gram9_run : box30502_2_gram8_left.bind (run row30502Orientation.signs 22 0x9083986380b2b082b0516380b065b182b162806290526052215063208120508681b5b6859075605285602150) = box30502_2_gram9_run0 :=
  box30502_2_gram9_run0_eq

def box30502_2_gram9 : Tree 12 := .close 22 0x9083986380b2b082b0516380b065b182b162806290526052215063208120508681b5b6859075605285602150
private theorem box30502_2_gram9_checked : box30502_2_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box30502_2_gram9_run (by decide +kernel)

private def box30502_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram8_right.bind (run row30502Orientation.signs 5 0x81602160812060522150))).map Grid.toRows)
private def box30502_2_gram10_run0 : Option (Grid 12) := box30502_2_gram10_run0Rows.map Grid.ofRows
private theorem box30502_2_gram10_run0_eq : (box30502_2_gram8_right.bind (run row30502Orientation.signs 5 0x81602160812060522150)) = box30502_2_gram10_run0 := by decide +kernel

private theorem box30502_2_gram10_run : box30502_2_gram8_right.bind (run row30502Orientation.signs 5 0x81602160812060522150) = box30502_2_gram10_run0 :=
  box30502_2_gram10_run0_eq

private def box30502_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram10_run0 0 0 2 3 (157513536123219) false).map Grid.toRows)
private def box30502_2_gram10_left : Option (Grid 12) := box30502_2_gram10_leftRows.map Grid.ofRows
private theorem box30502_2_gram10_left_eq : splitChild? row30502Orientation.signs box30502_2_gram10_run0 0 0 2 3 (157513536123219) false = box30502_2_gram10_left := by decide +kernel

private def box30502_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram10_run0 0 0 2 3 (157513536123219) true).map Grid.toRows)
private def box30502_2_gram10_right : Option (Grid 12) := box30502_2_gram10_rightRows.map Grid.ofRows
private theorem box30502_2_gram10_right_eq : splitChild? row30502Orientation.signs box30502_2_gram10_run0 0 0 2 3 (157513536123219) true = box30502_2_gram10_right := by decide +kernel

private def box30502_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram10_left.bind (run row30502Orientation.signs 1 0x3120))).map Grid.toRows)
private def box30502_2_gram11_run0 : Option (Grid 12) := box30502_2_gram11_run0Rows.map Grid.ofRows
private theorem box30502_2_gram11_run0_eq : (box30502_2_gram10_left.bind (run row30502Orientation.signs 1 0x3120)) = box30502_2_gram11_run0 := by decide +kernel

private theorem box30502_2_gram11_run : box30502_2_gram10_left.bind (run row30502Orientation.signs 1 0x3120) = box30502_2_gram11_run0 :=
  box30502_2_gram11_run0_eq

private def box30502_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram11_run0 0 0 0 5 (179168479465308) false).map Grid.toRows)
private def box30502_2_gram11_left : Option (Grid 12) := box30502_2_gram11_leftRows.map Grid.ofRows
private theorem box30502_2_gram11_left_eq : splitChild? row30502Orientation.signs box30502_2_gram11_run0 0 0 0 5 (179168479465308) false = box30502_2_gram11_left := by decide +kernel

private def box30502_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_2_gram11_run0 0 0 0 5 (179168479465308) true).map Grid.toRows)
private def box30502_2_gram11_right : Option (Grid 12) := box30502_2_gram11_rightRows.map Grid.ofRows
private theorem box30502_2_gram11_right_eq : splitChild? row30502Orientation.signs box30502_2_gram11_run0 0 0 0 5 (179168479465308) true = box30502_2_gram11_right := by decide +kernel

private def box30502_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram11_left.bind (run row30502Orientation.signs 26 0x9083986390b280b29052b9326381b06182b061b0b6806380b2808160b320312080b2b182b082b051925381b2b182605221505320))).map Grid.toRows)
private def box30502_2_gram12_run0 : Option (Grid 12) := box30502_2_gram12_run0Rows.map Grid.ofRows
private theorem box30502_2_gram12_run0_eq : (box30502_2_gram11_left.bind (run row30502Orientation.signs 26 0x9083986390b280b29052b9326381b06182b061b0b6806380b2808160b320312080b2b182b082b051925381b2b182605221505320)) = box30502_2_gram12_run0 := by decide +kernel

private theorem box30502_2_gram12_run : box30502_2_gram11_left.bind (run row30502Orientation.signs 26 0x9083986390b280b29052b9326381b06182b061b0b6806380b2808160b320312080b2b182b082b051925381b2b182605221505320) = box30502_2_gram12_run0 :=
  box30502_2_gram12_run0_eq

def box30502_2_gram12 : Tree 12 := .close 26 0x9083986390b280b29052b9326381b06182b061b0b6806380b2808160b320312080b2b182b082b051925381b2b182605221505320
private theorem box30502_2_gram12_checked : box30502_2_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box30502_2_gram12_run (by decide +kernel)

private def box30502_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram11_right.bind (run row30502Orientation.signs 32 0x1096908380b2b061b6806180b26580939083986381b280b26381b061b6803160908661b5b265986381b263818061b051b621b6803160b1826381b051618081602160632081b2b18260522150))).map Grid.toRows)
private def box30502_2_gram13_run0 : Option (Grid 12) := box30502_2_gram13_run0Rows.map Grid.ofRows
private theorem box30502_2_gram13_run0_eq : (box30502_2_gram11_right.bind (run row30502Orientation.signs 32 0x1096908380b2b061b6806180b26580939083986381b280b26381b061b6803160908661b5b265986381b263818061b051b621b6803160b1826381b051618081602160632081b2b18260522150)) = box30502_2_gram13_run0 := by decide +kernel

private def box30502_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram13_run0.bind (run row30502Orientation.signs 6 0x1096908380b2b061b6806180))).map Grid.toRows)
private def box30502_2_gram13_run32 : Option (Grid 12) := box30502_2_gram13_run32Rows.map Grid.ofRows
private theorem box30502_2_gram13_run32_eq : (box30502_2_gram13_run0.bind (run row30502Orientation.signs 6 0x1096908380b2b061b6806180)) = box30502_2_gram13_run32 := by decide +kernel

private theorem box30502_2_gram13_run : box30502_2_gram11_right.bind (run row30502Orientation.signs 38 0x1096908380b2b061b6806180b26580939083986381b280b26381b061b6803160908661b5b265986381b263818061b051b621b6803160b1826381b051618081602160632081b2b18260522150) = box30502_2_gram13_run32 :=
  run_from_eq row30502Orientation.signs 32 6 0x1096908380b2b061b6806180b26580939083986381b280b26381b061b6803160908661b5b265986381b263818061b051b621b6803160b1826381b051618081602160632081b2b18260522150 box30502_2_gram13_run0_eq (box30502_2_gram13_run32_eq)

def box30502_2_gram13 : Tree 12 := .close 38 0x1096908380b2b061b6806180b26580939083986381b280b26381b061b6803160908661b5b265986381b263818061b051b621b6803160b1826381b051618081602160632081b2b18260522150
private theorem box30502_2_gram13_checked : box30502_2_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box30502_2_gram13_run (by decide +kernel)

def box30502_2_gram11 : Tree 12 := .split 1 0x3120 0 5 (179168479465308) box30502_2_gram12 box30502_2_gram13
private theorem box30502_2_gram11_checked : box30502_2_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box30502_2_gram11_run box30502_2_gram11_left_eq box30502_2_gram11_right_eq box30502_2_gram12_checked box30502_2_gram13_checked

private def box30502_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_2_gram10_right.bind (run row30502Orientation.signs 3 0x603263989832))).map Grid.toRows)
private def box30502_2_gram14_run0 : Option (Grid 12) := box30502_2_gram14_run0Rows.map Grid.ofRows
private theorem box30502_2_gram14_run0_eq : (box30502_2_gram10_right.bind (run row30502Orientation.signs 3 0x603263989832)) = box30502_2_gram14_run0 := by decide +kernel

private theorem box30502_2_gram14_run : box30502_2_gram10_right.bind (run row30502Orientation.signs 3 0x603263989832) = box30502_2_gram14_run0 :=
  box30502_2_gram14_run0_eq

def box30502_2_gram14 : Tree 12 := .close 3 0x603263989832
private theorem box30502_2_gram14_checked : box30502_2_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box30502_2_gram14_run (by decide +kernel)

def box30502_2_gram10 : Tree 12 := .split 5 0x81602160812060522150 2 3 (157513536123219) box30502_2_gram11 box30502_2_gram14
private theorem box30502_2_gram10_checked : box30502_2_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box30502_2_gram10_run box30502_2_gram10_left_eq box30502_2_gram10_right_eq box30502_2_gram11_checked box30502_2_gram14_checked

def box30502_2_gram8 : Tree 12 := .split 2 0x81303120 0 5 (153440768071304) box30502_2_gram9 box30502_2_gram10
private theorem box30502_2_gram8_checked : box30502_2_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_2_gram8_run box30502_2_gram8_left_eq box30502_2_gram8_right_eq box30502_2_gram9_checked box30502_2_gram10_checked

def box30502_2_gram0 : Tree 12 := .split 8 0x5086852050868520508685b250612160 2 3 (110324860391599) box30502_2_gram1 box30502_2_gram8
private theorem box30502_2_gram0_checked : box30502_2_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_2_start = true :=
  Tree.checkToFrom_split_eq box30502_2_gram0_run box30502_2_gram0_left_eq box30502_2_gram0_right_eq box30502_2_gram1_checked box30502_2_gram8_checked

def box30502_2 : CoherenceTree 12 := .box box30502_2_gram0

theorem box30502_2_checked : box30502_2.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30502_2_gram0)
    box30502_2_start_eq box30502_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
