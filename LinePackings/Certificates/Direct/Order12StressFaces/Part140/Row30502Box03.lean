module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30502_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30502_3_start : Option (Grid 12) := box30502_3_startRows.map Grid.ofRows
private theorem box30502_3_start_eq : (some (angleStart row30502Pattern row30502Cuts (204896190859312, 205265626766245))) = box30502_3_start := by decide +kernel

private def box30502_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_start.bind (run row30502Orientation.signs 6 0x92767692b682506181602160))).map Grid.toRows)
private def box30502_3_gram0_run0 : Option (Grid 12) := box30502_3_gram0_run0Rows.map Grid.ofRows
private theorem box30502_3_gram0_run0_eq : (box30502_3_start.bind (run row30502Orientation.signs 6 0x92767692b682506181602160)) = box30502_3_gram0_run0 := by decide +kernel

private theorem box30502_3_gram0_run : box30502_3_start.bind (run row30502Orientation.signs 6 0x92767692b682506181602160) = box30502_3_gram0_run0 :=
  box30502_3_gram0_run0_eq

private def box30502_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram0_run0 0 0 2 3 (111046945961443) false).map Grid.toRows)
private def box30502_3_gram0_left : Option (Grid 12) := box30502_3_gram0_leftRows.map Grid.ofRows
private theorem box30502_3_gram0_left_eq : splitChild? row30502Orientation.signs box30502_3_gram0_run0 0 0 2 3 (111046945961443) false = box30502_3_gram0_left := by decide +kernel

private def box30502_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram0_run0 0 0 2 3 (111046945961443) true).map Grid.toRows)
private def box30502_3_gram0_right : Option (Grid 12) := box30502_3_gram0_rightRows.map Grid.ofRows
private theorem box30502_3_gram0_right_eq : splitChild? row30502Orientation.signs box30502_3_gram0_run0 0 0 2 3 (111046945961443) true = box30502_3_gram0_right := by decide +kernel

private theorem box30502_3_gram1_run : box30502_3_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_3_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_3_gram0_left

private def box30502_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram0_left 0 0 0 5 (126192800193955) false).map Grid.toRows)
private def box30502_3_gram1_left : Option (Grid 12) := box30502_3_gram1_leftRows.map Grid.ofRows
private theorem box30502_3_gram1_left_eq : splitChild? row30502Orientation.signs box30502_3_gram0_left 0 0 0 5 (126192800193955) false = box30502_3_gram1_left := by decide +kernel

private def box30502_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram0_left 0 0 0 5 (126192800193955) true).map Grid.toRows)
private def box30502_3_gram1_right : Option (Grid 12) := box30502_3_gram1_rightRows.map Grid.ofRows
private theorem box30502_3_gram1_right_eq : splitChild? row30502Orientation.signs box30502_3_gram0_left 0 0 0 5 (126192800193955) true = box30502_3_gram1_right := by decide +kernel

private def box30502_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram1_left.bind (run row30502Orientation.signs 2 0xb0512150))).map Grid.toRows)
private def box30502_3_gram2_run0 : Option (Grid 12) := box30502_3_gram2_run0Rows.map Grid.ofRows
private theorem box30502_3_gram2_run0_eq : (box30502_3_gram1_left.bind (run row30502Orientation.signs 2 0xb0512150)) = box30502_3_gram2_run0 := by decide +kernel

private theorem box30502_3_gram2_run : box30502_3_gram1_left.bind (run row30502Orientation.signs 2 0xb0512150) = box30502_3_gram2_run0 :=
  box30502_3_gram2_run0_eq

private def box30502_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram2_run0 0 0 2 3 (63937605559042) false).map Grid.toRows)
private def box30502_3_gram2_left : Option (Grid 12) := box30502_3_gram2_leftRows.map Grid.ofRows
private theorem box30502_3_gram2_left_eq : splitChild? row30502Orientation.signs box30502_3_gram2_run0 0 0 2 3 (63937605559042) false = box30502_3_gram2_left := by decide +kernel

private def box30502_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram2_run0 0 0 2 3 (63937605559042) true).map Grid.toRows)
private def box30502_3_gram2_right : Option (Grid 12) := box30502_3_gram2_rightRows.map Grid.ofRows
private theorem box30502_3_gram2_right_eq : splitChild? row30502Orientation.signs box30502_3_gram2_run0 0 0 2 3 (63937605559042) true = box30502_3_gram2_right := by decide +kernel

private def box30502_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram2_left.bind (run row30502Orientation.signs 20 0x508660b5859380738732b032b051537032709860876076508720b12053b89075b083b38270325320))).map Grid.toRows)
private def box30502_3_gram3_run0 : Option (Grid 12) := box30502_3_gram3_run0Rows.map Grid.ofRows
private theorem box30502_3_gram3_run0_eq : (box30502_3_gram2_left.bind (run row30502Orientation.signs 20 0x508660b5859380738732b032b051537032709860876076508720b12053b89075b083b38270325320)) = box30502_3_gram3_run0 := by decide +kernel

private theorem box30502_3_gram3_run : box30502_3_gram2_left.bind (run row30502Orientation.signs 20 0x508660b5859380738732b032b051537032709860876076508720b12053b89075b083b38270325320) = box30502_3_gram3_run0 :=
  box30502_3_gram3_run0_eq

def box30502_3_gram3 : Tree 12 := .close 20 0x508660b5859380738732b032b051537032709860876076508720b12053b89075b083b38270325320
private theorem box30502_3_gram3_checked : box30502_3_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_3_gram3_run (by decide +kernel)

private def box30502_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram2_right.bind (run row30502Orientation.signs 12 0x825082305086806560528560852050868561812081303120))).map Grid.toRows)
private def box30502_3_gram4_run0 : Option (Grid 12) := box30502_3_gram4_run0Rows.map Grid.ofRows
private theorem box30502_3_gram4_run0_eq : (box30502_3_gram2_right.bind (run row30502Orientation.signs 12 0x825082305086806560528560852050868561812081303120)) = box30502_3_gram4_run0 := by decide +kernel

private theorem box30502_3_gram4_run : box30502_3_gram2_right.bind (run row30502Orientation.signs 12 0x825082305086806560528560852050868561812081303120) = box30502_3_gram4_run0 :=
  box30502_3_gram4_run0_eq

def box30502_3_gram4 : Tree 12 := .close 12 0x825082305086806560528560852050868561812081303120
private theorem box30502_3_gram4_checked : box30502_3_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box30502_3_gram4_run (by decide +kernel)

def box30502_3_gram2 : Tree 12 := .split 2 0xb0512150 2 3 (63937605559042) box30502_3_gram3 box30502_3_gram4
private theorem box30502_3_gram2_checked : box30502_3_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_3_gram2_run box30502_3_gram2_left_eq box30502_3_gram2_right_eq box30502_3_gram3_checked box30502_3_gram4_checked

private def box30502_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram1_right.bind (run row30502Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30502_3_gram5_run0 : Option (Grid 12) := box30502_3_gram5_run0Rows.map Grid.ofRows
private theorem box30502_3_gram5_run0_eq : (box30502_3_gram1_right.bind (run row30502Orientation.signs 1 0x8520)) = box30502_3_gram5_run0 := by decide +kernel

private theorem box30502_3_gram5_run : box30502_3_gram1_right.bind (run row30502Orientation.signs 1 0x8520) = box30502_3_gram5_run0 :=
  box30502_3_gram5_run0_eq

private def box30502_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram5_run0 0 0 2 3 (63937605559042) false).map Grid.toRows)
private def box30502_3_gram5_left : Option (Grid 12) := box30502_3_gram5_leftRows.map Grid.ofRows
private theorem box30502_3_gram5_left_eq : splitChild? row30502Orientation.signs box30502_3_gram5_run0 0 0 2 3 (63937605559042) false = box30502_3_gram5_left := by decide +kernel

private def box30502_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram5_run0 0 0 2 3 (63937605559042) true).map Grid.toRows)
private def box30502_3_gram5_right : Option (Grid 12) := box30502_3_gram5_rightRows.map Grid.ofRows
private theorem box30502_3_gram5_right_eq : splitChild? row30502Orientation.signs box30502_3_gram5_run0 0 0 2 3 (63937605559042) true = box30502_3_gram5_right := by decide +kernel

private def box30502_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram5_left.bind (run row30502Orientation.signs 32 0xb032b06161b0b6803270b160b265b032703260b1b061b6808073b3828732b0513270b160b610617576836352b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032))).map Grid.toRows)
private def box30502_3_gram6_run0 : Option (Grid 12) := box30502_3_gram6_run0Rows.map Grid.ofRows
private theorem box30502_3_gram6_run0_eq : (box30502_3_gram5_left.bind (run row30502Orientation.signs 32 0xb032b06161b0b6803270b160b265b032703260b1b061b6808073b3828732b0513270b160b610617576836352b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032)) = box30502_3_gram6_run0 := by decide +kernel

private def box30502_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram6_run0.bind (run row30502Orientation.signs 11 0xb032b06161b0b6803270b160b265b032703260b1b061))).map Grid.toRows)
private def box30502_3_gram6_run32 : Option (Grid 12) := box30502_3_gram6_run32Rows.map Grid.ofRows
private theorem box30502_3_gram6_run32_eq : (box30502_3_gram6_run0.bind (run row30502Orientation.signs 11 0xb032b06161b0b6803270b160b265b032703260b1b061)) = box30502_3_gram6_run32 := by decide +kernel

private theorem box30502_3_gram6_run : box30502_3_gram5_left.bind (run row30502Orientation.signs 43 0xb032b06161b0b6803270b160b265b032703260b1b061b6808073b3828732b0513270b160b610617576836352b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032) = box30502_3_gram6_run32 :=
  run_from_eq row30502Orientation.signs 32 11 0xb032b06161b0b6803270b160b265b032703260b1b061b6808073b3828732b0513270b160b610617576836352b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032 box30502_3_gram6_run0_eq (box30502_3_gram6_run32_eq)

def box30502_3_gram6 : Tree 12 := .close 43 0xb032b06161b0b6803270b160b265b032703260b1b061b6808073b3828732b0513270b160b610617576836352b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032
private theorem box30502_3_gram6_checked : box30502_3_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box30502_3_gram6_run (by decide +kernel)

private theorem box30502_3_gram7_run : box30502_3_gram5_right.bind (run row30502Orientation.signs 0 0x0) = box30502_3_gram5_right :=
  run_from_zero row30502Orientation.signs 0 box30502_3_gram5_right

private def box30502_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram5_right 0 0 0 5 (165729213480100) false).map Grid.toRows)
private def box30502_3_gram7_left : Option (Grid 12) := box30502_3_gram7_leftRows.map Grid.ofRows
private theorem box30502_3_gram7_left_eq : splitChild? row30502Orientation.signs box30502_3_gram5_right 0 0 0 5 (165729213480100) false = box30502_3_gram7_left := by decide +kernel

private def box30502_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram5_right 0 0 0 5 (165729213480100) true).map Grid.toRows)
private def box30502_3_gram7_right : Option (Grid 12) := box30502_3_gram7_rightRows.map Grid.ofRows
private theorem box30502_3_gram7_right_eq : splitChild? row30502Orientation.signs box30502_3_gram5_right 0 0 0 5 (165729213480100) true = box30502_3_gram7_right := by decide +kernel

private def box30502_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram7_left.bind (run row30502Orientation.signs 15 0x3280823080b2b082b051b160b086b685b06585608260b6856052b0518560))).map Grid.toRows)
private def box30502_3_gram8_run0 : Option (Grid 12) := box30502_3_gram8_run0Rows.map Grid.ofRows
private theorem box30502_3_gram8_run0_eq : (box30502_3_gram7_left.bind (run row30502Orientation.signs 15 0x3280823080b2b082b051b160b086b685b06585608260b6856052b0518560)) = box30502_3_gram8_run0 := by decide +kernel

private theorem box30502_3_gram8_run : box30502_3_gram7_left.bind (run row30502Orientation.signs 15 0x3280823080b2b082b051b160b086b685b06585608260b6856052b0518560) = box30502_3_gram8_run0 :=
  box30502_3_gram8_run0_eq

def box30502_3_gram8 : Tree 12 := .close 15 0x3280823080b2b082b051b160b086b685b06585608260b6856052b0518560
private theorem box30502_3_gram8_checked : box30502_3_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30502_3_gram8_run (by decide +kernel)

private def box30502_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram7_right.bind (run row30502Orientation.signs 3 0x216060522150))).map Grid.toRows)
private def box30502_3_gram9_run0 : Option (Grid 12) := box30502_3_gram9_run0Rows.map Grid.ofRows
private theorem box30502_3_gram9_run0_eq : (box30502_3_gram7_right.bind (run row30502Orientation.signs 3 0x216060522150)) = box30502_3_gram9_run0 := by decide +kernel

private theorem box30502_3_gram9_run : box30502_3_gram7_right.bind (run row30502Orientation.signs 3 0x216060522150) = box30502_3_gram9_run0 :=
  box30502_3_gram9_run0_eq

private def box30502_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram9_run0 0 0 2 3 (87492275760242) false).map Grid.toRows)
private def box30502_3_gram9_left : Option (Grid 12) := box30502_3_gram9_leftRows.map Grid.ofRows
private theorem box30502_3_gram9_left_eq : splitChild? row30502Orientation.signs box30502_3_gram9_run0 0 0 2 3 (87492275760242) false = box30502_3_gram9_left := by decide +kernel

private def box30502_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram9_run0 0 0 2 3 (87492275760242) true).map Grid.toRows)
private def box30502_3_gram9_right : Option (Grid 12) := box30502_3_gram9_rightRows.map Grid.ofRows
private theorem box30502_3_gram9_right_eq : splitChild? row30502Orientation.signs box30502_3_gram9_run0 0 0 2 3 (87492275760242) true = box30502_3_gram9_right := by decide +kernel

private def box30502_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram9_left.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_3_gram10_run0 : Option (Grid 12) := box30502_3_gram10_run0Rows.map Grid.ofRows
private theorem box30502_3_gram10_run0_eq : (box30502_3_gram9_left.bind (run row30502Orientation.signs 1 0x7032)) = box30502_3_gram10_run0 := by decide +kernel

private theorem box30502_3_gram10_run : box30502_3_gram9_left.bind (run row30502Orientation.signs 1 0x7032) = box30502_3_gram10_run0 :=
  box30502_3_gram10_run0_eq

private def box30502_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram10_run0 0 0 0 5 (185497420123172) false).map Grid.toRows)
private def box30502_3_gram10_left : Option (Grid 12) := box30502_3_gram10_leftRows.map Grid.ofRows
private theorem box30502_3_gram10_left_eq : splitChild? row30502Orientation.signs box30502_3_gram10_run0 0 0 0 5 (185497420123172) false = box30502_3_gram10_left := by decide +kernel

private def box30502_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram10_run0 0 0 0 5 (185497420123172) true).map Grid.toRows)
private def box30502_3_gram10_right : Option (Grid 12) := box30502_3_gram10_rightRows.map Grid.ofRows
private theorem box30502_3_gram10_right_eq : splitChild? row30502Orientation.signs box30502_3_gram10_run0 0 0 0 5 (185497420123172) true = box30502_3_gram10_right := by decide +kernel

private def box30502_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram10_left.bind (run row30502Orientation.signs 15 0xb230b382b281b05181b2b18281602160615081b5b1528152605285602150))).map Grid.toRows)
private def box30502_3_gram11_run0 : Option (Grid 12) := box30502_3_gram11_run0Rows.map Grid.ofRows
private theorem box30502_3_gram11_run0_eq : (box30502_3_gram10_left.bind (run row30502Orientation.signs 15 0xb230b382b281b05181b2b18281602160615081b5b1528152605285602150)) = box30502_3_gram11_run0 := by decide +kernel

private theorem box30502_3_gram11_run : box30502_3_gram10_left.bind (run row30502Orientation.signs 15 0xb230b382b281b05181b2b18281602160615081b5b1528152605285602150) = box30502_3_gram11_run0 :=
  box30502_3_gram11_run0_eq

def box30502_3_gram11 : Tree 12 := .close 15 0xb230b382b281b05181b2b18281602160615081b5b1528152605285602150
private theorem box30502_3_gram11_checked : box30502_3_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box30502_3_gram11_run (by decide +kernel)

private def box30502_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram10_right.bind (run row30502Orientation.signs 32 0xb08380b2b032b06182b032b0b680b1608230b32061b5b265b182b0618061b621b68061808160807381b2b1828732b0328761b051617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150))).map Grid.toRows)
private def box30502_3_gram12_run0 : Option (Grid 12) := box30502_3_gram12_run0Rows.map Grid.ofRows
private theorem box30502_3_gram12_run0_eq : (box30502_3_gram10_right.bind (run row30502Orientation.signs 32 0xb08380b2b032b06182b032b0b680b1608230b32061b5b265b182b0618061b621b68061808160807381b2b1828732b0328761b051617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150)) = box30502_3_gram12_run0 := by decide +kernel

private def box30502_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram12_run0.bind (run row30502Orientation.signs 11 0xb08380b2b032b06182b032b0b680b1608230b32061b5))).map Grid.toRows)
private def box30502_3_gram12_run32 : Option (Grid 12) := box30502_3_gram12_run32Rows.map Grid.ofRows
private theorem box30502_3_gram12_run32_eq : (box30502_3_gram12_run0.bind (run row30502Orientation.signs 11 0xb08380b2b032b06182b032b0b680b1608230b32061b5)) = box30502_3_gram12_run32 := by decide +kernel

private theorem box30502_3_gram12_run : box30502_3_gram10_right.bind (run row30502Orientation.signs 43 0xb08380b2b032b06182b032b0b680b1608230b32061b5b265b182b0618061b621b68061808160807381b2b1828732b0328761b051617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150) = box30502_3_gram12_run32 :=
  run_from_eq row30502Orientation.signs 32 11 0xb08380b2b032b06182b032b0b680b1608230b32061b5b265b182b0618061b621b68061808160807381b2b1828732b0328761b051617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150 box30502_3_gram12_run0_eq (box30502_3_gram12_run32_eq)

def box30502_3_gram12 : Tree 12 := .close 43 0xb08380b2b032b06182b032b0b680b1608230b32061b5b265b182b0618061b621b68061808160807381b2b1828732b0328761b051617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150
private theorem box30502_3_gram12_checked : box30502_3_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box30502_3_gram12_run (by decide +kernel)

def box30502_3_gram10 : Tree 12 := .split 1 0x7032 0 5 (185497420123172) box30502_3_gram11 box30502_3_gram12
private theorem box30502_3_gram10_checked : box30502_3_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box30502_3_gram10_run box30502_3_gram10_left_eq box30502_3_gram10_right_eq box30502_3_gram11_checked box30502_3_gram12_checked

private def box30502_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram9_right.bind (run row30502Orientation.signs 26 0xb382b32032b8b283b32032b8b32032b8b061b680b160b320b061b680b061b680b051b182b082b05181b2b1828160812081303120))).map Grid.toRows)
private def box30502_3_gram13_run0 : Option (Grid 12) := box30502_3_gram13_run0Rows.map Grid.ofRows
private theorem box30502_3_gram13_run0_eq : (box30502_3_gram9_right.bind (run row30502Orientation.signs 26 0xb382b32032b8b283b32032b8b32032b8b061b680b160b320b061b680b061b680b051b182b082b05181b2b1828160812081303120)) = box30502_3_gram13_run0 := by decide +kernel

private theorem box30502_3_gram13_run : box30502_3_gram9_right.bind (run row30502Orientation.signs 26 0xb382b32032b8b283b32032b8b32032b8b061b680b160b320b061b680b061b680b051b182b082b05181b2b1828160812081303120) = box30502_3_gram13_run0 :=
  box30502_3_gram13_run0_eq

def box30502_3_gram13 : Tree 12 := .close 26 0xb382b32032b8b283b32032b8b32032b8b061b680b160b320b061b680b061b680b051b182b082b05181b2b1828160812081303120
private theorem box30502_3_gram13_checked : box30502_3_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box30502_3_gram13_run (by decide +kernel)

def box30502_3_gram9 : Tree 12 := .split 3 0x216060522150 2 3 (87492275760242) box30502_3_gram10 box30502_3_gram13
private theorem box30502_3_gram9_checked : box30502_3_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_3_gram9_run box30502_3_gram9_left_eq box30502_3_gram9_right_eq box30502_3_gram10_checked box30502_3_gram13_checked

def box30502_3_gram7 : Tree 12 := .split 0 0x0 0 5 (165729213480100) box30502_3_gram8 box30502_3_gram9
private theorem box30502_3_gram7_checked : box30502_3_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box30502_3_gram7_run box30502_3_gram7_left_eq box30502_3_gram7_right_eq box30502_3_gram8_checked box30502_3_gram9_checked

def box30502_3_gram5 : Tree 12 := .split 1 0x8520 2 3 (63937605559042) box30502_3_gram6 box30502_3_gram7
private theorem box30502_3_gram5_checked : box30502_3_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_3_gram5_run box30502_3_gram5_left_eq box30502_3_gram5_right_eq box30502_3_gram6_checked box30502_3_gram7_checked

def box30502_3_gram1 : Tree 12 := .split 0 0x0 0 5 (126192800193955) box30502_3_gram2 box30502_3_gram5
private theorem box30502_3_gram1_checked : box30502_3_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_3_gram1_run box30502_3_gram1_left_eq box30502_3_gram1_right_eq box30502_3_gram2_checked box30502_3_gram5_checked

private def box30502_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120))).map Grid.toRows)
private def box30502_3_gram14_run0 : Option (Grid 12) := box30502_3_gram14_run0Rows.map Grid.ofRows
private theorem box30502_3_gram14_run0_eq : (box30502_3_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120)) = box30502_3_gram14_run0 := by decide +kernel

private theorem box30502_3_gram14_run : box30502_3_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120) = box30502_3_gram14_run0 :=
  box30502_3_gram14_run0_eq

private def box30502_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram14_run0 0 0 0 5 (126192800193955) false).map Grid.toRows)
private def box30502_3_gram14_left : Option (Grid 12) := box30502_3_gram14_leftRows.map Grid.ofRows
private theorem box30502_3_gram14_left_eq : splitChild? row30502Orientation.signs box30502_3_gram14_run0 0 0 0 5 (126192800193955) false = box30502_3_gram14_left := by decide +kernel

private def box30502_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram14_run0 0 0 0 5 (126192800193955) true).map Grid.toRows)
private def box30502_3_gram14_right : Option (Grid 12) := box30502_3_gram14_rightRows.map Grid.ofRows
private theorem box30502_3_gram14_right_eq : splitChild? row30502Orientation.signs box30502_3_gram14_run0 0 0 0 5 (126192800193955) true = box30502_3_gram14_right := by decide +kernel

private def box30502_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram14_left.bind (run row30502Orientation.signs 12 0x508660858065809390526052856085205086907585935310))).map Grid.toRows)
private def box30502_3_gram15_run0 : Option (Grid 12) := box30502_3_gram15_run0Rows.map Grid.ofRows
private theorem box30502_3_gram15_run0_eq : (box30502_3_gram14_left.bind (run row30502Orientation.signs 12 0x508660858065809390526052856085205086907585935310)) = box30502_3_gram15_run0 := by decide +kernel

private theorem box30502_3_gram15_run : box30502_3_gram14_left.bind (run row30502Orientation.signs 12 0x508660858065809390526052856085205086907585935310) = box30502_3_gram15_run0 :=
  box30502_3_gram15_run0_eq

def box30502_3_gram15 : Tree 12 := .close 12 0x508660858065809390526052856085205086907585935310
private theorem box30502_3_gram15_checked : box30502_3_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box30502_3_gram15_run (by decide +kernel)

private theorem box30502_3_gram16_run : box30502_3_gram14_right.bind (run row30502Orientation.signs 0 0x0) = box30502_3_gram14_right :=
  run_from_zero row30502Orientation.signs 0 box30502_3_gram14_right

private def box30502_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram14_right 0 0 2 3 (158156286363844) false).map Grid.toRows)
private def box30502_3_gram16_left : Option (Grid 12) := box30502_3_gram16_leftRows.map Grid.ofRows
private theorem box30502_3_gram16_left_eq : splitChild? row30502Orientation.signs box30502_3_gram14_right 0 0 2 3 (158156286363844) false = box30502_3_gram16_left := by decide +kernel

private def box30502_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram14_right 0 0 2 3 (158156286363844) true).map Grid.toRows)
private def box30502_3_gram16_right : Option (Grid 12) := box30502_3_gram16_rightRows.map Grid.ofRows
private theorem box30502_3_gram16_right_eq : splitChild? row30502Orientation.signs box30502_3_gram14_right 0 0 2 3 (158156286363844) true = box30502_3_gram16_right := by decide +kernel

private def box30502_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram16_left.bind (run row30502Orientation.signs 3 0x703281307130))).map Grid.toRows)
private def box30502_3_gram17_run0 : Option (Grid 12) := box30502_3_gram17_run0Rows.map Grid.ofRows
private theorem box30502_3_gram17_run0_eq : (box30502_3_gram16_left.bind (run row30502Orientation.signs 3 0x703281307130)) = box30502_3_gram17_run0 := by decide +kernel

private theorem box30502_3_gram17_run : box30502_3_gram16_left.bind (run row30502Orientation.signs 3 0x703281307130) = box30502_3_gram17_run0 :=
  box30502_3_gram17_run0_eq

private def box30502_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram17_run0 0 0 0 5 (165729213480100) false).map Grid.toRows)
private def box30502_3_gram17_left : Option (Grid 12) := box30502_3_gram17_leftRows.map Grid.ofRows
private theorem box30502_3_gram17_left_eq : splitChild? row30502Orientation.signs box30502_3_gram17_run0 0 0 0 5 (165729213480100) false = box30502_3_gram17_left := by decide +kernel

private def box30502_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram17_run0 0 0 0 5 (165729213480100) true).map Grid.toRows)
private def box30502_3_gram17_right : Option (Grid 12) := box30502_3_gram17_rightRows.map Grid.ofRows
private theorem box30502_3_gram17_right_eq : splitChild? row30502Orientation.signs box30502_3_gram17_run0 0 0 0 5 (165729213480100) true = box30502_3_gram17_right := by decide +kernel

private def box30502_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram17_left.bind (run row30502Orientation.signs 21 0xb680b610b082b0518260b160b0865086b685b06580939052983285608260b68590756052b05185608520))).map Grid.toRows)
private def box30502_3_gram18_run0 : Option (Grid 12) := box30502_3_gram18_run0Rows.map Grid.ofRows
private theorem box30502_3_gram18_run0_eq : (box30502_3_gram17_left.bind (run row30502Orientation.signs 21 0xb680b610b082b0518260b160b0865086b685b06580939052983285608260b68590756052b05185608520)) = box30502_3_gram18_run0 := by decide +kernel

private theorem box30502_3_gram18_run : box30502_3_gram17_left.bind (run row30502Orientation.signs 21 0xb680b610b082b0518260b160b0865086b685b06580939052983285608260b68590756052b05185608520) = box30502_3_gram18_run0 :=
  box30502_3_gram18_run0_eq

def box30502_3_gram18 : Tree 12 := .close 21 0xb680b610b082b0518260b160b0865086b685b06580939052983285608260b68590756052b05185608520
private theorem box30502_3_gram18_checked : box30502_3_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box30502_3_gram18_run (by decide +kernel)

private def box30502_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram17_right.bind (run row30502Orientation.signs 32 0xb265b08254b1b061b45182b0b680b160b620b061b680b160b620b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b051b680b182b082b05181b2b18281602160812060522150))).map Grid.toRows)
private def box30502_3_gram19_run0 : Option (Grid 12) := box30502_3_gram19_run0Rows.map Grid.ofRows
private theorem box30502_3_gram19_run0_eq : (box30502_3_gram17_right.bind (run row30502Orientation.signs 32 0xb265b08254b1b061b45182b0b680b160b620b061b680b160b620b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b051b680b182b082b05181b2b18281602160812060522150)) = box30502_3_gram19_run0 := by decide +kernel

private def box30502_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram19_run0.bind (run row30502Orientation.signs 11 0xb265b08254b1b061b45182b0b680b160b620b061b680))).map Grid.toRows)
private def box30502_3_gram19_run32 : Option (Grid 12) := box30502_3_gram19_run32Rows.map Grid.ofRows
private theorem box30502_3_gram19_run32_eq : (box30502_3_gram19_run0.bind (run row30502Orientation.signs 11 0xb265b08254b1b061b45182b0b680b160b620b061b680)) = box30502_3_gram19_run32 := by decide +kernel

private theorem box30502_3_gram19_run : box30502_3_gram17_right.bind (run row30502Orientation.signs 43 0xb265b08254b1b061b45182b0b680b160b620b061b680b160b620b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b051b680b182b082b05181b2b18281602160812060522150) = box30502_3_gram19_run32 :=
  run_from_eq row30502Orientation.signs 32 11 0xb265b08254b1b061b45182b0b680b160b620b061b680b160b620b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b051b680b182b082b05181b2b18281602160812060522150 box30502_3_gram19_run0_eq (box30502_3_gram19_run32_eq)

private def box30502_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram19_run32 0 0 2 3 (134601616162643) false).map Grid.toRows)
private def box30502_3_gram19_left : Option (Grid 12) := box30502_3_gram19_leftRows.map Grid.ofRows
private theorem box30502_3_gram19_left_eq : splitChild? row30502Orientation.signs box30502_3_gram19_run32 0 0 2 3 (134601616162643) false = box30502_3_gram19_left := by decide +kernel

private def box30502_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_3_gram19_run32 0 0 2 3 (134601616162643) true).map Grid.toRows)
private def box30502_3_gram19_right : Option (Grid 12) := box30502_3_gram19_rightRows.map Grid.ofRows
private theorem box30502_3_gram19_right_eq : splitChild? row30502Orientation.signs box30502_3_gram19_run32 0 0 2 3 (134601616162643) true = box30502_3_gram19_right := by decide +kernel

private def box30502_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram19_left.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253b08290727032b06182b0b680b160b620b3206320532063b832b89086b265986397539253b082b06182b0b680b160b620b3206320532063b832b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b320b265b983b082b06182b0b680b160b620b320))).map Grid.toRows)
private def box30502_3_gram20_run0 : Option (Grid 12) := box30502_3_gram20_run0Rows.map Grid.ofRows
private theorem box30502_3_gram20_run0_eq : (box30502_3_gram19_left.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253b08290727032b06182b0b680b160b620b3206320532063b832b89086b265986397539253b082b06182b0b680b160b620b3206320532063b832b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b320b265b983b082b06182b0b680b160b620b320)) = box30502_3_gram20_run0 := by decide +kernel

private def box30502_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram20_run0.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253b08290727032b06182b0b680b160b620b3206320532063b832b89086b265986397539253b082b06182b0b680b160b620b3206320532063b832b8b265b082b061))).map Grid.toRows)
private def box30502_3_gram20_run32 : Option (Grid 12) := box30502_3_gram20_run32Rows.map Grid.ofRows
private theorem box30502_3_gram20_run32_eq : (box30502_3_gram20_run0.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253b08290727032b06182b0b680b160b620b3206320532063b832b89086b265986397539253b082b06182b0b680b160b620b3206320532063b832b8b265b082b061)) = box30502_3_gram20_run32 := by decide +kernel

private def box30502_3_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram20_run32.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253))).map Grid.toRows)
private def box30502_3_gram20_run64 : Option (Grid 12) := box30502_3_gram20_run64Rows.map Grid.ofRows
private theorem box30502_3_gram20_run64_eq : (box30502_3_gram20_run32.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253)) = box30502_3_gram20_run64 := by decide +kernel

private def box30502_3_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram20_run64.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280))).map Grid.toRows)
private def box30502_3_gram20_run96 : Option (Grid 12) := box30502_3_gram20_run96Rows.map Grid.ofRows
private theorem box30502_3_gram20_run96_eq : (box30502_3_gram20_run64.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280)) = box30502_3_gram20_run96 := by decide +kernel

private def box30502_3_gram20_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram20_run96.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061))).map Grid.toRows)
private def box30502_3_gram20_run128 : Option (Grid 12) := box30502_3_gram20_run128Rows.map Grid.ofRows
private theorem box30502_3_gram20_run128_eq : (box30502_3_gram20_run96.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061)) = box30502_3_gram20_run128 := by decide +kernel

private def box30502_3_gram20_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram20_run128.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b932))).map Grid.toRows)
private def box30502_3_gram20_run160 : Option (Grid 12) := box30502_3_gram20_run160Rows.map Grid.ofRows
private theorem box30502_3_gram20_run160_eq : (box30502_3_gram20_run128.bind (run row30502Orientation.signs 32 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b932)) = box30502_3_gram20_run160 := by decide +kernel

private def box30502_3_gram20_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram20_run160.bind (run row30502Orientation.signs 5 0x40b9b4a74097b7957495))).map Grid.toRows)
private def box30502_3_gram20_run192 : Option (Grid 12) := box30502_3_gram20_run192Rows.map Grid.ofRows
private theorem box30502_3_gram20_run192_eq : (box30502_3_gram20_run160.bind (run row30502Orientation.signs 5 0x40b9b4a74097b7957495)) = box30502_3_gram20_run192 := by decide +kernel

private theorem box30502_3_gram20_run : box30502_3_gram19_left.bind (run row30502Orientation.signs 197 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253b08290727032b06182b0b680b160b620b3206320532063b832b89086b265986397539253b082b06182b0b680b160b620b3206320532063b832b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b320b265b983b082b06182b0b680b160b620b320) = box30502_3_gram20_run192 :=
  run_from_eq row30502Orientation.signs 32 165 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253b08290727032b06182b0b680b160b620b3206320532063b832b89086b265986397539253b082b06182b0b680b160b620b3206320532063b832b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b320b265b983b082b06182b0b680b160b620b320 box30502_3_gram20_run0_eq (run_from_eq row30502Orientation.signs 32 133 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253b08290727032b06182b0b680b160b620b3206320532063b832b89086b265986397539253b082b06182b0b680b160b620b3206320532063b832b8b265b082b061 box30502_3_gram20_run32_eq (run_from_eq row30502Orientation.signs 32 101 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253 box30502_3_gram20_run64_eq (run_from_eq row30502Orientation.signs 32 69 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280 box30502_3_gram20_run96_eq (run_from_eq row30502Orientation.signs 32 37 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061 box30502_3_gram20_run128_eq (run_from_eq row30502Orientation.signs 32 5 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b932 box30502_3_gram20_run160_eq (box30502_3_gram20_run192_eq))))))

def box30502_3_gram20 : Tree 12 := .close 197 0x40b9b4a74097b795749540759083975390b280b2b9829072b93275327032b061543182b0b680b280b160b3205320312074ba32b892b621b6b7954395809398639753b982b0829072b9327032b061b451543182b0b680b2802180b160b720b620b320632053203120431063b832b892b621b69086b2658093986381b280b2b0829072b932703254b1b061b451405182b0b680b2802180b160b620b3206320312063b832b892b621b69086b26580939863975381b280b2b0829072b932703254b1b061b45182b0b680b280b160b620b3206320532063b832b892b621b69086b265809398639753b0829072b9327032b06182b0b680b620b320532063b832b89086b2658093986397539253b08290727032b06182b0b680b160b620b3206320532063b832b89086b265986397539253b082b06182b0b680b160b620b3206320532063b832b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b32032b8b265b082b06182b0b680b160b620b320b265b983b082b06182b0b680b160b620b320
private theorem box30502_3_gram20_checked : box30502_3_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box30502_3_gram20_run (by decide +kernel)

private def box30502_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram19_right.bind (run row30502Orientation.signs 28 0x9741716074ba91b5b795b49571947692b98254313120431074ba92b621b691b5b795b295b98397539253b932983270324051b32053203120))).map Grid.toRows)
private def box30502_3_gram21_run0 : Option (Grid 12) := box30502_3_gram21_run0Rows.map Grid.ofRows
private theorem box30502_3_gram21_run0_eq : (box30502_3_gram19_right.bind (run row30502Orientation.signs 28 0x9741716074ba91b5b795b49571947692b98254313120431074ba92b621b691b5b795b295b98397539253b932983270324051b32053203120)) = box30502_3_gram21_run0 := by decide +kernel

private theorem box30502_3_gram21_run : box30502_3_gram19_right.bind (run row30502Orientation.signs 28 0x9741716074ba91b5b795b49571947692b98254313120431074ba92b621b691b5b795b295b98397539253b932983270324051b32053203120) = box30502_3_gram21_run0 :=
  box30502_3_gram21_run0_eq

def box30502_3_gram21 : Tree 12 := .close 28 0x9741716074ba91b5b795b49571947692b98254313120431074ba92b621b691b5b795b295b98397539253b932983270324051b32053203120
private theorem box30502_3_gram21_checked : box30502_3_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box30502_3_gram21_run (by decide +kernel)

def box30502_3_gram19 : Tree 12 := .split 43 0xb265b08254b1b061b45182b0b680b160b620b061b680b160b620b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b061b680b160b051b680b182b082b05181b2b18281602160812060522150 2 3 (134601616162643) box30502_3_gram20 box30502_3_gram21
private theorem box30502_3_gram19_checked : box30502_3_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box30502_3_gram19_run box30502_3_gram19_left_eq box30502_3_gram19_right_eq box30502_3_gram20_checked box30502_3_gram21_checked

def box30502_3_gram17 : Tree 12 := .split 3 0x703281307130 0 5 (165729213480100) box30502_3_gram18 box30502_3_gram19
private theorem box30502_3_gram17_checked : box30502_3_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box30502_3_gram17_run box30502_3_gram17_left_eq box30502_3_gram17_right_eq box30502_3_gram18_checked box30502_3_gram19_checked

private def box30502_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_3_gram16_right.bind (run row30502Orientation.signs 3 0x603263989832))).map Grid.toRows)
private def box30502_3_gram22_run0 : Option (Grid 12) := box30502_3_gram22_run0Rows.map Grid.ofRows
private theorem box30502_3_gram22_run0_eq : (box30502_3_gram16_right.bind (run row30502Orientation.signs 3 0x603263989832)) = box30502_3_gram22_run0 := by decide +kernel

private theorem box30502_3_gram22_run : box30502_3_gram16_right.bind (run row30502Orientation.signs 3 0x603263989832) = box30502_3_gram22_run0 :=
  box30502_3_gram22_run0_eq

def box30502_3_gram22 : Tree 12 := .close 3 0x603263989832
private theorem box30502_3_gram22_checked : box30502_3_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box30502_3_gram22_run (by decide +kernel)

def box30502_3_gram16 : Tree 12 := .split 0 0x0 2 3 (158156286363844) box30502_3_gram17 box30502_3_gram22
private theorem box30502_3_gram16_checked : box30502_3_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box30502_3_gram16_run box30502_3_gram16_left_eq box30502_3_gram16_right_eq box30502_3_gram17_checked box30502_3_gram22_checked

def box30502_3_gram14 : Tree 12 := .split 3 0x539298323120 0 5 (126192800193955) box30502_3_gram15 box30502_3_gram16
private theorem box30502_3_gram14_checked : box30502_3_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_3_gram14_run box30502_3_gram14_left_eq box30502_3_gram14_right_eq box30502_3_gram15_checked box30502_3_gram16_checked

def box30502_3_gram0 : Tree 12 := .split 6 0x92767692b682506181602160 2 3 (111046945961443) box30502_3_gram1 box30502_3_gram14
private theorem box30502_3_gram0_checked : box30502_3_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_3_start = true :=
  Tree.checkToFrom_split_eq box30502_3_gram0_run box30502_3_gram0_left_eq box30502_3_gram0_right_eq box30502_3_gram1_checked box30502_3_gram14_checked

def box30502_3 : CoherenceTree 12 := .box box30502_3_gram0

theorem box30502_3_checked : box30502_3.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30502_3_gram0)
    box30502_3_start_eq box30502_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
