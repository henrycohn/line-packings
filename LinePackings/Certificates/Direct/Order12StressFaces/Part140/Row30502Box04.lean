module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30502_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30502_4_start : Option (Grid 12) := box30502_4_startRows.map Grid.ofRows
private theorem box30502_4_start_eq : (some (angleStart row30502Pattern row30502Cuts (205265626766245, 205635062673177))) = box30502_4_start := by decide +kernel

private def box30502_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_start.bind (run row30502Orientation.signs 7 0x769292767692b682506181602160))).map Grid.toRows)
private def box30502_4_gram0_run0 : Option (Grid 12) := box30502_4_gram0_run0Rows.map Grid.ofRows
private theorem box30502_4_gram0_run0_eq : (box30502_4_start.bind (run row30502Orientation.signs 7 0x769292767692b682506181602160)) = box30502_4_gram0_run0 := by decide +kernel

private theorem box30502_4_gram0_run : box30502_4_start.bind (run row30502Orientation.signs 7 0x769292767692b682506181602160) = box30502_4_gram0_run0 :=
  box30502_4_gram0_run0_eq

private def box30502_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram0_run0 0 0 2 3 (111770001300543) false).map Grid.toRows)
private def box30502_4_gram0_left : Option (Grid 12) := box30502_4_gram0_leftRows.map Grid.ofRows
private theorem box30502_4_gram0_left_eq : splitChild? row30502Orientation.signs box30502_4_gram0_run0 0 0 2 3 (111770001300543) false = box30502_4_gram0_left := by decide +kernel

private def box30502_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram0_run0 0 0 2 3 (111770001300543) true).map Grid.toRows)
private def box30502_4_gram0_right : Option (Grid 12) := box30502_4_gram0_rightRows.map Grid.ofRows
private theorem box30502_4_gram0_right_eq : splitChild? row30502Orientation.signs box30502_4_gram0_run0 0 0 2 3 (111770001300543) true = box30502_4_gram0_right := by decide +kernel

private theorem box30502_4_gram1_run : box30502_4_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_4_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_4_gram0_left

private def box30502_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram0_left 0 0 0 5 (126825762067798) false).map Grid.toRows)
private def box30502_4_gram1_left : Option (Grid 12) := box30502_4_gram1_leftRows.map Grid.ofRows
private theorem box30502_4_gram1_left_eq : splitChild? row30502Orientation.signs box30502_4_gram0_left 0 0 0 5 (126825762067798) false = box30502_4_gram1_left := by decide +kernel

private def box30502_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram0_left 0 0 0 5 (126825762067798) true).map Grid.toRows)
private def box30502_4_gram1_right : Option (Grid 12) := box30502_4_gram1_rightRows.map Grid.ofRows
private theorem box30502_4_gram1_right_eq : splitChild? row30502Orientation.signs box30502_4_gram0_left 0 0 0 5 (126825762067798) true = box30502_4_gram1_right := by decide +kernel

private def box30502_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram1_left.bind (run row30502Orientation.signs 2 0xb0512150))).map Grid.toRows)
private def box30502_4_gram2_run0 : Option (Grid 12) := box30502_4_gram2_run0Rows.map Grid.ofRows
private theorem box30502_4_gram2_run0_eq : (box30502_4_gram1_left.bind (run row30502Orientation.signs 2 0xb0512150)) = box30502_4_gram2_run0 := by decide +kernel

private theorem box30502_4_gram2_run : box30502_4_gram1_left.bind (run row30502Orientation.signs 2 0xb0512150) = box30502_4_gram2_run0 :=
  box30502_4_gram2_run0_eq

private def box30502_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram2_run0 0 0 2 3 (64837470614226) false).map Grid.toRows)
private def box30502_4_gram2_left : Option (Grid 12) := box30502_4_gram2_leftRows.map Grid.ofRows
private theorem box30502_4_gram2_left_eq : splitChild? row30502Orientation.signs box30502_4_gram2_run0 0 0 2 3 (64837470614226) false = box30502_4_gram2_left := by decide +kernel

private def box30502_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram2_run0 0 0 2 3 (64837470614226) true).map Grid.toRows)
private def box30502_4_gram2_right : Option (Grid 12) := box30502_4_gram2_rightRows.map Grid.ofRows
private theorem box30502_4_gram2_right_eq : splitChild? row30502Orientation.signs box30502_4_gram2_run0 0 0 2 3 (64837470614226) true = box30502_4_gram2_right := by decide +kernel

private def box30502_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram2_left.bind (run row30502Orientation.signs 17 0xb650b610508660b58593b032b051537032709860b12053b89075b083b38270325320))).map Grid.toRows)
private def box30502_4_gram3_run0 : Option (Grid 12) := box30502_4_gram3_run0Rows.map Grid.ofRows
private theorem box30502_4_gram3_run0_eq : (box30502_4_gram2_left.bind (run row30502Orientation.signs 17 0xb650b610508660b58593b032b051537032709860b12053b89075b083b38270325320)) = box30502_4_gram3_run0 := by decide +kernel

private theorem box30502_4_gram3_run : box30502_4_gram2_left.bind (run row30502Orientation.signs 17 0xb650b610508660b58593b032b051537032709860b12053b89075b083b38270325320) = box30502_4_gram3_run0 :=
  box30502_4_gram3_run0_eq

def box30502_4_gram3 : Tree 12 := .close 17 0xb650b610508660b58593b032b051537032709860b12053b89075b083b38270325320
private theorem box30502_4_gram3_checked : box30502_4_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_4_gram3_run (by decide +kernel)

private def box30502_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram2_right.bind (run row30502Orientation.signs 10 0x8065605250866052852050868561812081303120))).map Grid.toRows)
private def box30502_4_gram4_run0 : Option (Grid 12) := box30502_4_gram4_run0Rows.map Grid.ofRows
private theorem box30502_4_gram4_run0_eq : (box30502_4_gram2_right.bind (run row30502Orientation.signs 10 0x8065605250866052852050868561812081303120)) = box30502_4_gram4_run0 := by decide +kernel

private theorem box30502_4_gram4_run : box30502_4_gram2_right.bind (run row30502Orientation.signs 10 0x8065605250866052852050868561812081303120) = box30502_4_gram4_run0 :=
  box30502_4_gram4_run0_eq

def box30502_4_gram4 : Tree 12 := .close 10 0x8065605250866052852050868561812081303120
private theorem box30502_4_gram4_checked : box30502_4_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box30502_4_gram4_run (by decide +kernel)

def box30502_4_gram2 : Tree 12 := .split 2 0xb0512150 2 3 (64837470614226) box30502_4_gram3 box30502_4_gram4
private theorem box30502_4_gram2_checked : box30502_4_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_4_gram2_run box30502_4_gram2_left_eq box30502_4_gram2_right_eq box30502_4_gram3_checked box30502_4_gram4_checked

private def box30502_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram1_right.bind (run row30502Orientation.signs 2 0x60528520))).map Grid.toRows)
private def box30502_4_gram5_run0 : Option (Grid 12) := box30502_4_gram5_run0Rows.map Grid.ofRows
private theorem box30502_4_gram5_run0_eq : (box30502_4_gram1_right.bind (run row30502Orientation.signs 2 0x60528520)) = box30502_4_gram5_run0 := by decide +kernel

private theorem box30502_4_gram5_run : box30502_4_gram1_right.bind (run row30502Orientation.signs 2 0x60528520) = box30502_4_gram5_run0 :=
  box30502_4_gram5_run0_eq

private def box30502_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram5_run0 0 0 2 3 (64837470614226) false).map Grid.toRows)
private def box30502_4_gram5_left : Option (Grid 12) := box30502_4_gram5_leftRows.map Grid.ofRows
private theorem box30502_4_gram5_left_eq : splitChild? row30502Orientation.signs box30502_4_gram5_run0 0 0 2 3 (64837470614226) false = box30502_4_gram5_left := by decide +kernel

private def box30502_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram5_run0 0 0 2 3 (64837470614226) true).map Grid.toRows)
private def box30502_4_gram5_right : Option (Grid 12) := box30502_4_gram5_rightRows.map Grid.ofRows
private theorem box30502_4_gram5_right_eq : splitChild? row30502Orientation.signs box30502_4_gram5_run0 0 0 2 3 (64837470614226) true = box30502_4_gram5_right := by decide +kernel

private def box30502_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram5_left.bind (run row30502Orientation.signs 32 0xb086807360b2873282b160b1b06161b021b0b6803270b16081602160b61060b861b5b265807381b28732b132b0327032b06121b0b68032702130b120b61031b5617576838073b38263528732b0327032b0513270b16071605320b61061757683b38263528732b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032))).map Grid.toRows)
private def box30502_4_gram6_run0 : Option (Grid 12) := box30502_4_gram6_run0Rows.map Grid.ofRows
private theorem box30502_4_gram6_run0_eq : (box30502_4_gram5_left.bind (run row30502Orientation.signs 32 0xb086807360b2873282b160b1b06161b021b0b6803270b16081602160b61060b861b5b265807381b28732b132b0327032b06121b0b68032702130b120b61031b5617576838073b38263528732b0327032b0513270b16071605320b61061757683b38263528732b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032)) = box30502_4_gram6_run0 := by decide +kernel

private def box30502_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram6_run0.bind (run row30502Orientation.signs 32 0xb086807360b2873282b160b1b06161b021b0b6803270b16081602160b61060b861b5b265807381b28732b132b0327032b06121b0b68032702130b120b61031b5617576838073b38263528732b0327032))).map Grid.toRows)
private def box30502_4_gram6_run32 : Option (Grid 12) := box30502_4_gram6_run32Rows.map Grid.ofRows
private theorem box30502_4_gram6_run32_eq : (box30502_4_gram6_run0.bind (run row30502Orientation.signs 32 0xb086807360b2873282b160b1b06161b021b0b6803270b16081602160b61060b861b5b265807381b28732b132b0327032b06121b0b68032702130b120b61031b5617576838073b38263528732b0327032)) = box30502_4_gram6_run32 := by decide +kernel

private def box30502_4_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram6_run32.bind (run row30502Orientation.signs 8 0xb086807360b2873282b160b1b06161b0))).map Grid.toRows)
private def box30502_4_gram6_run64 : Option (Grid 12) := box30502_4_gram6_run64Rows.map Grid.ofRows
private theorem box30502_4_gram6_run64_eq : (box30502_4_gram6_run32.bind (run row30502Orientation.signs 8 0xb086807360b2873282b160b1b06161b0)) = box30502_4_gram6_run64 := by decide +kernel

private theorem box30502_4_gram6_run : box30502_4_gram5_left.bind (run row30502Orientation.signs 72 0xb086807360b2873282b160b1b06161b021b0b6803270b16081602160b61060b861b5b265807381b28732b132b0327032b06121b0b68032702130b120b61031b5617576838073b38263528732b0327032b0513270b16071605320b61061757683b38263528732b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032) = box30502_4_gram6_run64 :=
  run_from_eq row30502Orientation.signs 32 40 0xb086807360b2873282b160b1b06161b021b0b6803270b16081602160b61060b861b5b265807381b28732b132b0327032b06121b0b68032702130b120b61031b5617576838073b38263528732b0327032b0513270b16071605320b61061757683b38263528732b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032 box30502_4_gram6_run0_eq (run_from_eq row30502Orientation.signs 32 8 0xb086807360b2873282b160b1b06161b021b0b6803270b16081602160b61060b861b5b265807381b28732b132b0327032b06121b0b68032702130b120b61031b5617576838073b38263528732b0327032 box30502_4_gram6_run32_eq (box30502_4_gram6_run64_eq))

def box30502_4_gram6 : Tree 12 := .close 72 0xb086807360b2873282b160b1b06161b021b0b6803270b16081602160b61060b861b5b265807381b28732b132b0327032b06121b0b68032702130b120b61031b5617576838073b38263528732b0327032b0513270b16071605320b61061757683b38263528732b132b032703232707160532031207683b38263528732703232705320703232708720b083b38253727032
private theorem box30502_4_gram6_checked : box30502_4_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box30502_4_gram6_run (by decide +kernel)

private theorem box30502_4_gram7_run : box30502_4_gram5_right.bind (run row30502Orientation.signs 0 0x0) = box30502_4_gram5_right :=
  run_from_zero row30502Orientation.signs 0 box30502_4_gram5_right

private def box30502_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram5_right 0 0 0 5 (166230412370487) false).map Grid.toRows)
private def box30502_4_gram7_left : Option (Grid 12) := box30502_4_gram7_leftRows.map Grid.ofRows
private theorem box30502_4_gram7_left_eq : splitChild? row30502Orientation.signs box30502_4_gram5_right 0 0 0 5 (166230412370487) false = box30502_4_gram7_left := by decide +kernel

private def box30502_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram5_right 0 0 0 5 (166230412370487) true).map Grid.toRows)
private def box30502_4_gram7_right : Option (Grid 12) := box30502_4_gram7_rightRows.map Grid.ofRows
private theorem box30502_4_gram7_right_eq : splitChild? row30502Orientation.signs box30502_4_gram5_right 0 0 0 5 (166230412370487) true = box30502_4_gram7_right := by decide +kernel

private def box30502_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram7_left.bind (run row30502Orientation.signs 17 0xb382b380b280b32080b2b082b051b160b086b685b06585608260b6856052b0518560))).map Grid.toRows)
private def box30502_4_gram8_run0 : Option (Grid 12) := box30502_4_gram8_run0Rows.map Grid.ofRows
private theorem box30502_4_gram8_run0_eq : (box30502_4_gram7_left.bind (run row30502Orientation.signs 17 0xb382b380b280b32080b2b082b051b160b086b685b06585608260b6856052b0518560)) = box30502_4_gram8_run0 := by decide +kernel

private theorem box30502_4_gram8_run : box30502_4_gram7_left.bind (run row30502Orientation.signs 17 0xb382b380b280b32080b2b082b051b160b086b685b06585608260b6856052b0518560) = box30502_4_gram8_run0 :=
  box30502_4_gram8_run0_eq

def box30502_4_gram8 : Tree 12 := .close 17 0xb382b380b280b32080b2b082b051b160b086b685b06585608260b6856052b0518560
private theorem box30502_4_gram8_checked : box30502_4_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box30502_4_gram8_run (by decide +kernel)

private def box30502_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram7_right.bind (run row30502Orientation.signs 3 0x216060522150))).map Grid.toRows)
private def box30502_4_gram9_run0 : Option (Grid 12) := box30502_4_gram9_run0Rows.map Grid.ofRows
private theorem box30502_4_gram9_run0_eq : (box30502_4_gram7_right.bind (run row30502Orientation.signs 3 0x216060522150)) = box30502_4_gram9_run0 := by decide +kernel

private theorem box30502_4_gram9_run : box30502_4_gram7_right.bind (run row30502Orientation.signs 3 0x216060522150) = box30502_4_gram9_run0 :=
  box30502_4_gram9_run0_eq

private def box30502_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram9_run0 0 0 2 3 (88303735957384) false).map Grid.toRows)
private def box30502_4_gram9_left : Option (Grid 12) := box30502_4_gram9_leftRows.map Grid.ofRows
private theorem box30502_4_gram9_left_eq : splitChild? row30502Orientation.signs box30502_4_gram9_run0 0 0 2 3 (88303735957384) false = box30502_4_gram9_left := by decide +kernel

private def box30502_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram9_run0 0 0 2 3 (88303735957384) true).map Grid.toRows)
private def box30502_4_gram9_right : Option (Grid 12) := box30502_4_gram9_rightRows.map Grid.ofRows
private theorem box30502_4_gram9_right_eq : splitChild? row30502Orientation.signs box30502_4_gram9_run0 0 0 2 3 (88303735957384) true = box30502_4_gram9_right := by decide +kernel

private def box30502_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram9_left.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_4_gram10_run0 : Option (Grid 12) := box30502_4_gram10_run0Rows.map Grid.ofRows
private theorem box30502_4_gram10_run0_eq : (box30502_4_gram9_left.bind (run row30502Orientation.signs 1 0x7032)) = box30502_4_gram10_run0 := by decide +kernel

private theorem box30502_4_gram10_run : box30502_4_gram9_left.bind (run row30502Orientation.signs 1 0x7032) = box30502_4_gram10_run0 :=
  box30502_4_gram10_run0_eq

private def box30502_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram10_run0 0 0 0 5 (185932737521832) false).map Grid.toRows)
private def box30502_4_gram10_left : Option (Grid 12) := box30502_4_gram10_leftRows.map Grid.ofRows
private theorem box30502_4_gram10_left_eq : splitChild? row30502Orientation.signs box30502_4_gram10_run0 0 0 0 5 (185932737521832) false = box30502_4_gram10_left := by decide +kernel

private def box30502_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram10_run0 0 0 0 5 (185932737521832) true).map Grid.toRows)
private def box30502_4_gram10_right : Option (Grid 12) := box30502_4_gram10_rightRows.map Grid.ofRows
private theorem box30502_4_gram10_right_eq : splitChild? row30502Orientation.signs box30502_4_gram10_run0 0 0 0 5 (185932737521832) true = box30502_4_gram10_right := by decide +kernel

private def box30502_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram10_left.bind (run row30502Orientation.signs 21 0xb83282b032b0b2308230b320b3828061b051b32081b2b182b082615281602160b0658152605285602150))).map Grid.toRows)
private def box30502_4_gram11_run0 : Option (Grid 12) := box30502_4_gram11_run0Rows.map Grid.ofRows
private theorem box30502_4_gram11_run0_eq : (box30502_4_gram10_left.bind (run row30502Orientation.signs 21 0xb83282b032b0b2308230b320b3828061b051b32081b2b182b082615281602160b0658152605285602150)) = box30502_4_gram11_run0 := by decide +kernel

private theorem box30502_4_gram11_run : box30502_4_gram10_left.bind (run row30502Orientation.signs 21 0xb83282b032b0b2308230b320b3828061b051b32081b2b182b082615281602160b0658152605285602150) = box30502_4_gram11_run0 :=
  box30502_4_gram11_run0_eq

def box30502_4_gram11 : Tree 12 := .close 21 0xb83282b032b0b2308230b320b3828061b051b32081b2b182b082615281602160b0658152605285602150
private theorem box30502_4_gram11_checked : box30502_4_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box30502_4_gram11_run (by decide +kernel)

private def box30502_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram10_right.bind (run row30502Orientation.signs 32 0x20b3b283b08380b2b382b0328261b06182b032b0b680b1608160b2302130b32061b5807381b231b2b382b182b0328761b061b621b680b160716061b5b2658073b1828761b061b6808160807381b2b1828732b0328761b051b621617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150))).map Grid.toRows)
private def box30502_4_gram12_run0 : Option (Grid 12) := box30502_4_gram12_run0Rows.map Grid.ofRows
private theorem box30502_4_gram12_run0_eq : (box30502_4_gram10_right.bind (run row30502Orientation.signs 32 0x20b3b283b08380b2b382b0328261b06182b032b0b680b1608160b2302130b32061b5807381b231b2b382b182b0328761b061b621b680b160716061b5b2658073b1828761b061b6808160807381b2b1828732b0328761b051b621617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150)) = box30502_4_gram12_run0 := by decide +kernel

private def box30502_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram12_run0.bind (run row30502Orientation.signs 30 0x20b3b283b08380b2b382b0328261b06182b032b0b680b1608160b2302130b32061b5807381b231b2b382b182b0328761b061b621b680b160716061b5))).map Grid.toRows)
private def box30502_4_gram12_run32 : Option (Grid 12) := box30502_4_gram12_run32Rows.map Grid.ofRows
private theorem box30502_4_gram12_run32_eq : (box30502_4_gram12_run0.bind (run row30502Orientation.signs 30 0x20b3b283b08380b2b382b0328261b06182b032b0b680b1608160b2302130b32061b5807381b231b2b382b182b0328761b061b621b680b160716061b5)) = box30502_4_gram12_run32 := by decide +kernel

private theorem box30502_4_gram12_run : box30502_4_gram10_right.bind (run row30502Orientation.signs 62 0x20b3b283b08380b2b382b0328261b06182b032b0b680b1608160b2302130b32061b5807381b231b2b382b182b0328761b061b621b680b160716061b5b2658073b1828761b061b6808160807381b2b1828732b0328761b051b621617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150) = box30502_4_gram12_run32 :=
  run_from_eq row30502Orientation.signs 32 30 0x20b3b283b08380b2b382b0328261b06182b032b0b680b1608160b2302130b32061b5807381b231b2b382b182b0328761b061b621b680b160716061b5b2658073b1828761b061b6808160807381b2b1828732b0328761b051b621617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150 box30502_4_gram12_run0_eq (box30502_4_gram12_run32_eq)

def box30502_4_gram12 : Tree 12 := .close 62 0x20b3b283b08380b2b382b0328261b06182b032b0b680b1608160b2302130b32061b5807381b231b2b382b182b0328761b061b621b680b160716061b5b2658073b1828761b061b6808160807381b2b1828732b0328761b051b621617581b2b382b1828160716021607620b320812081b5b082b1528152b05260522150
private theorem box30502_4_gram12_checked : box30502_4_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30502_4_gram12_run (by decide +kernel)

def box30502_4_gram10 : Tree 12 := .split 1 0x7032 0 5 (185932737521832) box30502_4_gram11 box30502_4_gram12
private theorem box30502_4_gram10_checked : box30502_4_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box30502_4_gram10_run box30502_4_gram10_left_eq box30502_4_gram10_right_eq box30502_4_gram11_checked box30502_4_gram12_checked

private def box30502_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram9_right.bind (run row30502Orientation.signs 13 0xb051b160b680b051b182b082b05181b5b1828160812081303120))).map Grid.toRows)
private def box30502_4_gram13_run0 : Option (Grid 12) := box30502_4_gram13_run0Rows.map Grid.ofRows
private theorem box30502_4_gram13_run0_eq : (box30502_4_gram9_right.bind (run row30502Orientation.signs 13 0xb051b160b680b051b182b082b05181b5b1828160812081303120)) = box30502_4_gram13_run0 := by decide +kernel

private theorem box30502_4_gram13_run : box30502_4_gram9_right.bind (run row30502Orientation.signs 13 0xb051b160b680b051b182b082b05181b5b1828160812081303120) = box30502_4_gram13_run0 :=
  box30502_4_gram13_run0_eq

private def box30502_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram13_run0 0 0 0 5 (185932737521832) false).map Grid.toRows)
private def box30502_4_gram13_left : Option (Grid 12) := box30502_4_gram13_leftRows.map Grid.ofRows
private theorem box30502_4_gram13_left_eq : splitChild? row30502Orientation.signs box30502_4_gram13_run0 0 0 0 5 (185932737521832) false = box30502_4_gram13_left := by decide +kernel

private def box30502_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram13_run0 0 0 0 5 (185932737521832) true).map Grid.toRows)
private def box30502_4_gram13_right : Option (Grid 12) := box30502_4_gram13_rightRows.map Grid.ofRows
private theorem box30502_4_gram13_right_eq : splitChild? row30502Orientation.signs box30502_4_gram13_run0 0 0 0 5 (185932737521832) true = box30502_4_gram13_right := by decide +kernel

private def box30502_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram13_left.bind (run row30502Orientation.signs 19 0x608380b26381b061b680b280b160816031606320312063b861b581b26052b051b6212150b320))).map Grid.toRows)
private def box30502_4_gram14_run0 : Option (Grid 12) := box30502_4_gram14_run0Rows.map Grid.ofRows
private theorem box30502_4_gram14_run0_eq : (box30502_4_gram13_left.bind (run row30502Orientation.signs 19 0x608380b26381b061b680b280b160816031606320312063b861b581b26052b051b6212150b320)) = box30502_4_gram14_run0 := by decide +kernel

private theorem box30502_4_gram14_run : box30502_4_gram13_left.bind (run row30502Orientation.signs 19 0x608380b26381b061b680b280b160816031606320312063b861b581b26052b051b6212150b320) = box30502_4_gram14_run0 :=
  box30502_4_gram14_run0_eq

def box30502_4_gram14 : Tree 12 := .close 19 0x608380b26381b061b680b280b160816031606320312063b861b581b26052b051b6212150b320
private theorem box30502_4_gram14_checked : box30502_4_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box30502_4_gram14_run (by decide +kernel)

private def box30502_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram13_right.bind (run row30502Orientation.signs 29 0x63b16381b351b631b68031606310318661b58063b653b15381b2b382b1826381316021606320312063b861b5b26581b26052b6212150b3205320))).map Grid.toRows)
private def box30502_4_gram15_run0 : Option (Grid 12) := box30502_4_gram15_run0Rows.map Grid.ofRows
private theorem box30502_4_gram15_run0_eq : (box30502_4_gram13_right.bind (run row30502Orientation.signs 29 0x63b16381b351b631b68031606310318661b58063b653b15381b2b382b1826381316021606320312063b861b5b26581b26052b6212150b3205320)) = box30502_4_gram15_run0 := by decide +kernel

private theorem box30502_4_gram15_run : box30502_4_gram13_right.bind (run row30502Orientation.signs 29 0x63b16381b351b631b68031606310318661b58063b653b15381b2b382b1826381316021606320312063b861b5b26581b26052b6212150b3205320) = box30502_4_gram15_run0 :=
  box30502_4_gram15_run0_eq

def box30502_4_gram15 : Tree 12 := .close 29 0x63b16381b351b631b68031606310318661b58063b653b15381b2b382b1826381316021606320312063b861b5b26581b26052b6212150b3205320
private theorem box30502_4_gram15_checked : box30502_4_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box30502_4_gram15_run (by decide +kernel)

def box30502_4_gram13 : Tree 12 := .split 13 0xb051b160b680b051b182b082b05181b5b1828160812081303120 0 5 (185932737521832) box30502_4_gram14 box30502_4_gram15
private theorem box30502_4_gram13_checked : box30502_4_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_4_gram13_run box30502_4_gram13_left_eq box30502_4_gram13_right_eq box30502_4_gram14_checked box30502_4_gram15_checked

def box30502_4_gram9 : Tree 12 := .split 3 0x216060522150 2 3 (88303735957384) box30502_4_gram10 box30502_4_gram13
private theorem box30502_4_gram9_checked : box30502_4_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_4_gram9_run box30502_4_gram9_left_eq box30502_4_gram9_right_eq box30502_4_gram10_checked box30502_4_gram13_checked

def box30502_4_gram7 : Tree 12 := .split 0 0x0 0 5 (166230412370487) box30502_4_gram8 box30502_4_gram9
private theorem box30502_4_gram7_checked : box30502_4_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box30502_4_gram7_run box30502_4_gram7_left_eq box30502_4_gram7_right_eq box30502_4_gram8_checked box30502_4_gram9_checked

def box30502_4_gram5 : Tree 12 := .split 2 0x60528520 2 3 (64837470614226) box30502_4_gram6 box30502_4_gram7
private theorem box30502_4_gram5_checked : box30502_4_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_4_gram5_run box30502_4_gram5_left_eq box30502_4_gram5_right_eq box30502_4_gram6_checked box30502_4_gram7_checked

def box30502_4_gram1 : Tree 12 := .split 0 0x0 0 5 (126825762067798) box30502_4_gram2 box30502_4_gram5
private theorem box30502_4_gram1_checked : box30502_4_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_4_gram1_run box30502_4_gram1_left_eq box30502_4_gram1_right_eq box30502_4_gram2_checked box30502_4_gram5_checked

private def box30502_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120))).map Grid.toRows)
private def box30502_4_gram16_run0 : Option (Grid 12) := box30502_4_gram16_run0Rows.map Grid.ofRows
private theorem box30502_4_gram16_run0_eq : (box30502_4_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120)) = box30502_4_gram16_run0 := by decide +kernel

private theorem box30502_4_gram16_run : box30502_4_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120) = box30502_4_gram16_run0 :=
  box30502_4_gram16_run0_eq

private def box30502_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram16_run0 0 0 0 5 (126825762067798) false).map Grid.toRows)
private def box30502_4_gram16_left : Option (Grid 12) := box30502_4_gram16_leftRows.map Grid.ofRows
private theorem box30502_4_gram16_left_eq : splitChild? row30502Orientation.signs box30502_4_gram16_run0 0 0 0 5 (126825762067798) false = box30502_4_gram16_left := by decide +kernel

private def box30502_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram16_run0 0 0 0 5 (126825762067798) true).map Grid.toRows)
private def box30502_4_gram16_right : Option (Grid 12) := box30502_4_gram16_rightRows.map Grid.ofRows
private theorem box30502_4_gram16_right_eq : splitChild? row30502Orientation.signs box30502_4_gram16_run0 0 0 0 5 (126825762067798) true = box30502_4_gram16_right := by decide +kernel

private def box30502_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram16_left.bind (run row30502Orientation.signs 20 0x51808160815061508120508681b56085806580939052605285602150852050869075706585935310))).map Grid.toRows)
private def box30502_4_gram17_run0 : Option (Grid 12) := box30502_4_gram17_run0Rows.map Grid.ofRows
private theorem box30502_4_gram17_run0_eq : (box30502_4_gram16_left.bind (run row30502Orientation.signs 20 0x51808160815061508120508681b56085806580939052605285602150852050869075706585935310)) = box30502_4_gram17_run0 := by decide +kernel

private theorem box30502_4_gram17_run : box30502_4_gram16_left.bind (run row30502Orientation.signs 20 0x51808160815061508120508681b56085806580939052605285602150852050869075706585935310) = box30502_4_gram17_run0 :=
  box30502_4_gram17_run0_eq

def box30502_4_gram17 : Tree 12 := .close 20 0x51808160815061508120508681b56085806580939052605285602150852050869075706585935310
private theorem box30502_4_gram17_checked : box30502_4_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box30502_4_gram17_run (by decide +kernel)

private theorem box30502_4_gram18_run : box30502_4_gram16_right.bind (run row30502Orientation.signs 0 0x0) = box30502_4_gram16_right :=
  run_from_zero row30502Orientation.signs 0 box30502_4_gram16_right

private def box30502_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram16_right 0 0 2 3 (158702531986860) false).map Grid.toRows)
private def box30502_4_gram18_left : Option (Grid 12) := box30502_4_gram18_leftRows.map Grid.ofRows
private theorem box30502_4_gram18_left_eq : splitChild? row30502Orientation.signs box30502_4_gram16_right 0 0 2 3 (158702531986860) false = box30502_4_gram18_left := by decide +kernel

private def box30502_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram16_right 0 0 2 3 (158702531986860) true).map Grid.toRows)
private def box30502_4_gram18_right : Option (Grid 12) := box30502_4_gram18_rightRows.map Grid.ofRows
private theorem box30502_4_gram18_right_eq : splitChild? row30502Orientation.signs box30502_4_gram16_right 0 0 2 3 (158702531986860) true = box30502_4_gram18_right := by decide +kernel

private def box30502_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram18_left.bind (run row30502Orientation.signs 3 0x703281307130))).map Grid.toRows)
private def box30502_4_gram19_run0 : Option (Grid 12) := box30502_4_gram19_run0Rows.map Grid.ofRows
private theorem box30502_4_gram19_run0_eq : (box30502_4_gram18_left.bind (run row30502Orientation.signs 3 0x703281307130)) = box30502_4_gram19_run0 := by decide +kernel

private theorem box30502_4_gram19_run : box30502_4_gram18_left.bind (run row30502Orientation.signs 3 0x703281307130) = box30502_4_gram19_run0 :=
  box30502_4_gram19_run0_eq

private def box30502_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram19_run0 0 0 0 5 (166230412370487) false).map Grid.toRows)
private def box30502_4_gram19_left : Option (Grid 12) := box30502_4_gram19_leftRows.map Grid.ofRows
private theorem box30502_4_gram19_left_eq : splitChild? row30502Orientation.signs box30502_4_gram19_run0 0 0 0 5 (166230412370487) false = box30502_4_gram19_left := by decide +kernel

private def box30502_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram19_run0 0 0 0 5 (166230412370487) true).map Grid.toRows)
private def box30502_4_gram19_right : Option (Grid 12) := box30502_4_gram19_rightRows.map Grid.ofRows
private theorem box30502_4_gram19_right_eq : splitChild? row30502Orientation.signs box30502_4_gram19_run0 0 0 0 5 (166230412370487) true = box30502_4_gram19_right := by decide +kernel

private def box30502_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram19_left.bind (run row30502Orientation.signs 32 0xb06260b1b06161b0b680b180816081b5809380b2b082b0518260b160b0869086b685b06580939863b68290528560826063206395b68590759253806270626052b051856085205320))).map Grid.toRows)
private def box30502_4_gram20_run0 : Option (Grid 12) := box30502_4_gram20_run0Rows.map Grid.ofRows
private theorem box30502_4_gram20_run0_eq : (box30502_4_gram19_left.bind (run row30502Orientation.signs 32 0xb06260b1b06161b0b680b180816081b5809380b2b082b0518260b160b0869086b685b06580939863b68290528560826063206395b68590759253806270626052b051856085205320)) = box30502_4_gram20_run0 := by decide +kernel

private def box30502_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram20_run0.bind (run row30502Orientation.signs 4 0xb06260b1b06161b0))).map Grid.toRows)
private def box30502_4_gram20_run32 : Option (Grid 12) := box30502_4_gram20_run32Rows.map Grid.ofRows
private theorem box30502_4_gram20_run32_eq : (box30502_4_gram20_run0.bind (run row30502Orientation.signs 4 0xb06260b1b06161b0)) = box30502_4_gram20_run32 := by decide +kernel

private theorem box30502_4_gram20_run : box30502_4_gram19_left.bind (run row30502Orientation.signs 36 0xb06260b1b06161b0b680b180816081b5809380b2b082b0518260b160b0869086b685b06580939863b68290528560826063206395b68590759253806270626052b051856085205320) = box30502_4_gram20_run32 :=
  run_from_eq row30502Orientation.signs 32 4 0xb06260b1b06161b0b680b180816081b5809380b2b082b0518260b160b0869086b685b06580939863b68290528560826063206395b68590759253806270626052b051856085205320 box30502_4_gram20_run0_eq (box30502_4_gram20_run32_eq)

def box30502_4_gram20 : Tree 12 := .close 36 0xb06260b1b06161b0b680b180816081b5809380b2b082b0518260b160b0869086b685b06580939863b68290528560826063206395b68590759253806270626052b051856085205320
private theorem box30502_4_gram20_checked : box30502_4_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box30502_4_gram20_run (by decide +kernel)

private def box30502_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram19_right.bind (run row30502Orientation.signs 18 0xb051b160b680b051b160b680b082b051b182405181602160812054979753605221505320))).map Grid.toRows)
private def box30502_4_gram21_run0 : Option (Grid 12) := box30502_4_gram21_run0Rows.map Grid.ofRows
private theorem box30502_4_gram21_run0_eq : (box30502_4_gram19_right.bind (run row30502Orientation.signs 18 0xb051b160b680b051b160b680b082b051b182405181602160812054979753605221505320)) = box30502_4_gram21_run0 := by decide +kernel

private theorem box30502_4_gram21_run : box30502_4_gram19_right.bind (run row30502Orientation.signs 18 0xb051b160b680b051b160b680b082b051b182405181602160812054979753605221505320) = box30502_4_gram21_run0 :=
  box30502_4_gram21_run0_eq

private def box30502_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram21_run0 0 0 2 3 (135236266643701) false).map Grid.toRows)
private def box30502_4_gram21_left : Option (Grid 12) := box30502_4_gram21_leftRows.map Grid.ofRows
private theorem box30502_4_gram21_left_eq : splitChild? row30502Orientation.signs box30502_4_gram21_run0 0 0 2 3 (135236266643701) false = box30502_4_gram21_left := by decide +kernel

private def box30502_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram21_run0 0 0 2 3 (135236266643701) true).map Grid.toRows)
private def box30502_4_gram21_right : Option (Grid 12) := box30502_4_gram21_rightRows.map Grid.ofRows
private theorem box30502_4_gram21_right_eq : splitChild? row30502Orientation.signs box30502_4_gram21_run0 0 0 2 3 (135236266643701) true = box30502_4_gram21_right := by decide +kernel

private theorem box30502_4_gram22_run : box30502_4_gram21_left.bind (run row30502Orientation.signs 0 0x0) = box30502_4_gram21_left :=
  run_from_zero row30502Orientation.signs 0 box30502_4_gram21_left

private def box30502_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram21_left 0 0 0 5 (185932737521832) false).map Grid.toRows)
private def box30502_4_gram22_left : Option (Grid 12) := box30502_4_gram22_leftRows.map Grid.ofRows
private theorem box30502_4_gram22_left_eq : splitChild? row30502Orientation.signs box30502_4_gram21_left 0 0 0 5 (185932737521832) false = box30502_4_gram22_left := by decide +kernel

private def box30502_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_4_gram21_left 0 0 0 5 (185932737521832) true).map Grid.toRows)
private def box30502_4_gram22_right : Option (Grid 12) := box30502_4_gram22_rightRows.map Grid.ofRows
private theorem box30502_4_gram22_right_eq : splitChild? row30502Orientation.signs box30502_4_gram21_left 0 0 0 5 (185932737521832) true = box30502_4_gram22_right := by decide +kernel

private def box30502_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram22_left.bind (run row30502Orientation.signs 18 0x10969083986380b290526381b061b680b280b16031606320925381b26052b05121505320))).map Grid.toRows)
private def box30502_4_gram23_run0 : Option (Grid 12) := box30502_4_gram23_run0Rows.map Grid.ofRows
private theorem box30502_4_gram23_run0_eq : (box30502_4_gram22_left.bind (run row30502Orientation.signs 18 0x10969083986380b290526381b061b680b280b16031606320925381b26052b05121505320)) = box30502_4_gram23_run0 := by decide +kernel

private theorem box30502_4_gram23_run : box30502_4_gram22_left.bind (run row30502Orientation.signs 18 0x10969083986380b290526381b061b680b280b16031606320925381b26052b05121505320) = box30502_4_gram23_run0 :=
  box30502_4_gram23_run0_eq

def box30502_4_gram23 : Tree 12 := .close 18 0x10969083986380b290526381b061b680b280b16031606320925381b26052b05121505320
private theorem box30502_4_gram23_checked : box30502_4_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box30502_4_gram23_run (by decide +kernel)

private def box30502_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram22_right.bind (run row30502Orientation.signs 32 0xb08282b18261b061b680618021808160809390839863906381b2b1826381b061806190318160316021606320312063b8918661b5b26581b26052b621b680b1602150b320))).map Grid.toRows)
private def box30502_4_gram24_run0 : Option (Grid 12) := box30502_4_gram24_run0Rows.map Grid.ofRows
private theorem box30502_4_gram24_run0_eq : (box30502_4_gram22_right.bind (run row30502Orientation.signs 32 0xb08282b18261b061b680618021808160809390839863906381b2b1826381b061806190318160316021606320312063b8918661b5b26581b26052b621b680b1602150b320)) = box30502_4_gram24_run0 := by decide +kernel

private def box30502_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram24_run0.bind (run row30502Orientation.signs 2 0xb08282b1))).map Grid.toRows)
private def box30502_4_gram24_run32 : Option (Grid 12) := box30502_4_gram24_run32Rows.map Grid.ofRows
private theorem box30502_4_gram24_run32_eq : (box30502_4_gram24_run0.bind (run row30502Orientation.signs 2 0xb08282b1)) = box30502_4_gram24_run32 := by decide +kernel

private theorem box30502_4_gram24_run : box30502_4_gram22_right.bind (run row30502Orientation.signs 34 0xb08282b18261b061b680618021808160809390839863906381b2b1826381b061806190318160316021606320312063b8918661b5b26581b26052b621b680b1602150b320) = box30502_4_gram24_run32 :=
  run_from_eq row30502Orientation.signs 32 2 0xb08282b18261b061b680618021808160809390839863906381b2b1826381b061806190318160316021606320312063b8918661b5b26581b26052b621b680b1602150b320 box30502_4_gram24_run0_eq (box30502_4_gram24_run32_eq)

def box30502_4_gram24 : Tree 12 := .close 34 0xb08282b18261b061b680618021808160809390839863906381b2b1826381b061806190318160316021606320312063b8918661b5b26581b26052b621b680b1602150b320
private theorem box30502_4_gram24_checked : box30502_4_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box30502_4_gram24_run (by decide +kernel)

def box30502_4_gram22 : Tree 12 := .split 0 0x0 0 5 (185932737521832) box30502_4_gram23 box30502_4_gram24
private theorem box30502_4_gram22_checked : box30502_4_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box30502_4_gram22_run box30502_4_gram22_left_eq box30502_4_gram22_right_eq box30502_4_gram23_checked box30502_4_gram24_checked

private def box30502_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram21_right.bind (run row30502Orientation.signs 32 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180b160816071609230b32074ba21b6908691b5b795809398b281b290b280b27692b492b982b682b182b082b932b061b6802180b16081609230b32042109086b2958093425398b281b2b982b682b082b932b0614051b680b160b320431054979086b295b9839863975392539072b9327032b0614031b680b160b320632053203120))).map Grid.toRows)
private def box30502_4_gram25_run0 : Option (Grid 12) := box30502_4_gram25_run0Rows.map Grid.ofRows
private theorem box30502_4_gram25_run0_eq : (box30502_4_gram21_right.bind (run row30502Orientation.signs 32 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180b160816071609230b32074ba21b6908691b5b795809398b281b290b280b27692b492b982b682b182b082b932b061b6802180b16081609230b32042109086b2958093425398b281b2b982b682b082b932b0614051b680b160b320431054979086b295b9839863975392539072b9327032b0614031b680b160b320632053203120)) = box30502_4_gram25_run0 := by decide +kernel

private def box30502_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram25_run0.bind (run row30502Orientation.signs 32 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180b160816071609230b32074ba21b6908691b5b795809398b281b290b280b27692b492b982b682b182b082b932b061b6802180b16081609230b32042109086b295))).map Grid.toRows)
private def box30502_4_gram25_run32 : Option (Grid 12) := box30502_4_gram25_run32Rows.map Grid.ofRows
private theorem box30502_4_gram25_run32_eq : (box30502_4_gram25_run0.bind (run row30502Orientation.signs 32 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180b160816071609230b32074ba21b6908691b5b795809398b281b290b280b27692b492b982b682b182b082b932b061b6802180b16081609230b32042109086b295)) = box30502_4_gram25_run32 := by decide +kernel

private def box30502_4_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram25_run32.bind (run row30502Orientation.signs 24 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180))).map Grid.toRows)
private def box30502_4_gram25_run64 : Option (Grid 12) := box30502_4_gram25_run64Rows.map Grid.ofRows
private theorem box30502_4_gram25_run64_eq : (box30502_4_gram25_run32.bind (run row30502Orientation.signs 24 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180)) = box30502_4_gram25_run64 := by decide +kernel

private theorem box30502_4_gram25_run : box30502_4_gram21_right.bind (run row30502Orientation.signs 88 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180b160816071609230b32074ba21b6908691b5b795809398b281b290b280b27692b492b982b682b182b082b932b061b6802180b16081609230b32042109086b2958093425398b281b2b982b682b082b932b0614051b680b160b320431054979086b295b9839863975392539072b9327032b0614031b680b160b320632053203120) = box30502_4_gram25_run64 :=
  run_from_eq row30502Orientation.signs 32 56 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180b160816071609230b32074ba21b6908691b5b795809398b281b290b280b27692b492b982b682b182b082b932b061b6802180b16081609230b32042109086b2958093425398b281b2b982b682b082b932b0614051b680b160b320431054979086b295b9839863975392539072b9327032b0614031b680b160b320632053203120 box30502_4_gram25_run0_eq (run_from_eq row30502Orientation.signs 32 24 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180b160816071609230b32074ba21b6908691b5b795809398b281b290b280b27692b492b982b682b182b082b932b061b6802180b16081609230b32042109086b295 box30502_4_gram25_run32_eq (box30502_4_gram25_run64_eq))

def box30502_4_gram25 : Tree 12 := .close 88 0x87208710821070b921b6b79571948093b783908381b280b28792b982b182b9329832b061b62182b0b680b28061802180b160816071609230b32074ba21b6908691b5b795809398b281b290b280b27692b492b982b682b182b082b932b061b6802180b16081609230b32042109086b2958093425398b281b2b982b682b082b932b0614051b680b160b320431054979086b295b9839863975392539072b9327032b0614031b680b160b320632053203120
private theorem box30502_4_gram25_checked : box30502_4_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box30502_4_gram25_run (by decide +kernel)

def box30502_4_gram21 : Tree 12 := .split 18 0xb051b160b680b051b160b680b082b051b182405181602160812054979753605221505320 2 3 (135236266643701) box30502_4_gram22 box30502_4_gram25
private theorem box30502_4_gram21_checked : box30502_4_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box30502_4_gram21_run box30502_4_gram21_left_eq box30502_4_gram21_right_eq box30502_4_gram22_checked box30502_4_gram25_checked

def box30502_4_gram19 : Tree 12 := .split 3 0x703281307130 0 5 (166230412370487) box30502_4_gram20 box30502_4_gram21
private theorem box30502_4_gram19_checked : box30502_4_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box30502_4_gram19_run box30502_4_gram19_left_eq box30502_4_gram19_right_eq box30502_4_gram20_checked box30502_4_gram21_checked

private def box30502_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_4_gram18_right.bind (run row30502Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30502_4_gram26_run0 : Option (Grid 12) := box30502_4_gram26_run0Rows.map Grid.ofRows
private theorem box30502_4_gram26_run0_eq : (box30502_4_gram18_right.bind (run row30502Orientation.signs 1 0x9832)) = box30502_4_gram26_run0 := by decide +kernel

private theorem box30502_4_gram26_run : box30502_4_gram18_right.bind (run row30502Orientation.signs 1 0x9832) = box30502_4_gram26_run0 :=
  box30502_4_gram26_run0_eq

def box30502_4_gram26 : Tree 12 := .close 1 0x9832
private theorem box30502_4_gram26_checked : box30502_4_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box30502_4_gram26_run (by decide +kernel)

def box30502_4_gram18 : Tree 12 := .split 0 0x0 2 3 (158702531986860) box30502_4_gram19 box30502_4_gram26
private theorem box30502_4_gram18_checked : box30502_4_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box30502_4_gram18_run box30502_4_gram18_left_eq box30502_4_gram18_right_eq box30502_4_gram19_checked box30502_4_gram26_checked

def box30502_4_gram16 : Tree 12 := .split 3 0x539298323120 0 5 (126825762067798) box30502_4_gram17 box30502_4_gram18
private theorem box30502_4_gram16_checked : box30502_4_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_4_gram16_run box30502_4_gram16_left_eq box30502_4_gram16_right_eq box30502_4_gram17_checked box30502_4_gram18_checked

def box30502_4_gram0 : Tree 12 := .split 7 0x769292767692b682506181602160 2 3 (111770001300543) box30502_4_gram1 box30502_4_gram16
private theorem box30502_4_gram0_checked : box30502_4_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_4_start = true :=
  Tree.checkToFrom_split_eq box30502_4_gram0_run box30502_4_gram0_left_eq box30502_4_gram0_right_eq box30502_4_gram1_checked box30502_4_gram16_checked

def box30502_4 : CoherenceTree 12 := .box box30502_4_gram0

theorem box30502_4_checked : box30502_4.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30502_4_gram0)
    box30502_4_start_eq box30502_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
