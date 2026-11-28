module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30502_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30502_6_start : Option (Grid 12) := box30502_6_startRows.map Grid.ofRows
private theorem box30502_6_start_eq : (some (angleStart row30502Pattern row30502Cuts (206004498580110, 206373934487043))) = box30502_6_start := by decide +kernel

private def box30502_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_start.bind (run row30502Orientation.signs 3 0x927676922160))).map Grid.toRows)
private def box30502_6_gram0_run0 : Option (Grid 12) := box30502_6_gram0_run0Rows.map Grid.ofRows
private theorem box30502_6_gram0_run0_eq : (box30502_6_start.bind (run row30502Orientation.signs 3 0x927676922160)) = box30502_6_gram0_run0 := by decide +kernel

private theorem box30502_6_gram0_run : box30502_6_start.bind (run row30502Orientation.signs 3 0x927676922160) = box30502_6_gram0_run0 :=
  box30502_6_gram0_run0_eq

private def box30502_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram0_run0 0 0 2 3 (113065928756824) false).map Grid.toRows)
private def box30502_6_gram0_left : Option (Grid 12) := box30502_6_gram0_leftRows.map Grid.ofRows
private theorem box30502_6_gram0_left_eq : splitChild? row30502Orientation.signs box30502_6_gram0_run0 0 0 2 3 (113065928756824) false = box30502_6_gram0_left := by decide +kernel

private def box30502_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram0_run0 0 0 2 3 (113065928756824) true).map Grid.toRows)
private def box30502_6_gram0_right : Option (Grid 12) := box30502_6_gram0_rightRows.map Grid.ofRows
private theorem box30502_6_gram0_right_eq : splitChild? row30502Orientation.signs box30502_6_gram0_run0 0 0 2 3 (113065928756824) true = box30502_6_gram0_right := by decide +kernel

private theorem box30502_6_gram1_run : box30502_6_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_6_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_6_gram0_left

private def box30502_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram0_left 0 0 0 5 (128094201590957) false).map Grid.toRows)
private def box30502_6_gram1_left : Option (Grid 12) := box30502_6_gram1_leftRows.map Grid.ofRows
private theorem box30502_6_gram1_left_eq : splitChild? row30502Orientation.signs box30502_6_gram0_left 0 0 0 5 (128094201590957) false = box30502_6_gram1_left := by decide +kernel

private def box30502_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram0_left 0 0 0 5 (128094201590957) true).map Grid.toRows)
private def box30502_6_gram1_right : Option (Grid 12) := box30502_6_gram1_rightRows.map Grid.ofRows
private theorem box30502_6_gram1_right_eq : splitChild? row30502Orientation.signs box30502_6_gram0_left 0 0 0 5 (128094201590957) true = box30502_6_gram1_right := by decide +kernel

private def box30502_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram1_left.bind (run row30502Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30502_6_gram2_run0 : Option (Grid 12) := box30502_6_gram2_run0Rows.map Grid.ofRows
private theorem box30502_6_gram2_run0_eq : (box30502_6_gram1_left.bind (run row30502Orientation.signs 1 0x2150)) = box30502_6_gram2_run0 := by decide +kernel

private theorem box30502_6_gram2_run : box30502_6_gram1_left.bind (run row30502Orientation.signs 1 0x2150) = box30502_6_gram2_run0 :=
  box30502_6_gram2_run0_eq

private def box30502_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram2_run0 0 0 2 3 (66565018421401) false).map Grid.toRows)
private def box30502_6_gram2_left : Option (Grid 12) := box30502_6_gram2_leftRows.map Grid.ofRows
private theorem box30502_6_gram2_left_eq : splitChild? row30502Orientation.signs box30502_6_gram2_run0 0 0 2 3 (66565018421401) false = box30502_6_gram2_left := by decide +kernel

private def box30502_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram2_run0 0 0 2 3 (66565018421401) true).map Grid.toRows)
private def box30502_6_gram2_right : Option (Grid 12) := box30502_6_gram2_rightRows.map Grid.ofRows
private theorem box30502_6_gram2_right_eq : splitChild? row30502Orientation.signs box30502_6_gram2_run0 0 0 2 3 (66565018421401) true = box30502_6_gram2_right := by decide +kernel

private def box30502_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram2_left.bind (run row30502Orientation.signs 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320))).map Grid.toRows)
private def box30502_6_gram3_run0 : Option (Grid 12) := box30502_6_gram3_run0Rows.map Grid.ofRows
private theorem box30502_6_gram3_run0_eq : (box30502_6_gram2_left.bind (run row30502Orientation.signs 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320)) = box30502_6_gram3_run0 := by decide +kernel

private theorem box30502_6_gram3_run : box30502_6_gram2_left.bind (run row30502Orientation.signs 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320) = box30502_6_gram3_run0 :=
  box30502_6_gram3_run0_eq

def box30502_6_gram3 : Tree 12 := .close 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320
private theorem box30502_6_gram3_checked : box30502_6_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_6_gram3_run (by decide +kernel)

private def box30502_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram2_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_6_gram4_run0 : Option (Grid 12) := box30502_6_gram4_run0Rows.map Grid.ofRows
private theorem box30502_6_gram4_run0_eq : (box30502_6_gram2_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_6_gram4_run0 := by decide +kernel

private theorem box30502_6_gram4_run : box30502_6_gram2_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_6_gram4_run0 :=
  box30502_6_gram4_run0_eq

private def box30502_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram4_run0 0 0 0 5 (88954335142914) false).map Grid.toRows)
private def box30502_6_gram4_left : Option (Grid 12) := box30502_6_gram4_leftRows.map Grid.ofRows
private theorem box30502_6_gram4_left_eq : splitChild? row30502Orientation.signs box30502_6_gram4_run0 0 0 0 5 (88954335142914) false = box30502_6_gram4_left := by decide +kernel

private def box30502_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram4_run0 0 0 0 5 (88954335142914) true).map Grid.toRows)
private def box30502_6_gram4_right : Option (Grid 12) := box30502_6_gram4_rightRows.map Grid.ofRows
private theorem box30502_6_gram4_right_eq : splitChild? row30502Orientation.signs box30502_6_gram4_run0 0 0 0 5 (88954335142914) true = box30502_6_gram4_right := by decide +kernel

private def box30502_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram4_left.bind (run row30502Orientation.signs 8 0x85608597876597627562605250617650))).map Grid.toRows)
private def box30502_6_gram5_run0 : Option (Grid 12) := box30502_6_gram5_run0Rows.map Grid.ofRows
private theorem box30502_6_gram5_run0_eq : (box30502_6_gram4_left.bind (run row30502Orientation.signs 8 0x85608597876597627562605250617650)) = box30502_6_gram5_run0 := by decide +kernel

private theorem box30502_6_gram5_run : box30502_6_gram4_left.bind (run row30502Orientation.signs 8 0x85608597876597627562605250617650) = box30502_6_gram5_run0 :=
  box30502_6_gram5_run0_eq

def box30502_6_gram5 : Tree 12 := .close 8 0x85608597876597627562605250617650
private theorem box30502_6_gram5_checked : box30502_6_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30502_6_gram5_run (by decide +kernel)

private def box30502_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram4_right.bind (run row30502Orientation.signs 7 0x8250823050868065605285608520))).map Grid.toRows)
private def box30502_6_gram6_run0 : Option (Grid 12) := box30502_6_gram6_run0Rows.map Grid.ofRows
private theorem box30502_6_gram6_run0_eq : (box30502_6_gram4_right.bind (run row30502Orientation.signs 7 0x8250823050868065605285608520)) = box30502_6_gram6_run0 := by decide +kernel

private theorem box30502_6_gram6_run : box30502_6_gram4_right.bind (run row30502Orientation.signs 7 0x8250823050868065605285608520) = box30502_6_gram6_run0 :=
  box30502_6_gram6_run0_eq

def box30502_6_gram6 : Tree 12 := .close 7 0x8250823050868065605285608520
private theorem box30502_6_gram6_checked : box30502_6_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30502_6_gram6_run (by decide +kernel)

def box30502_6_gram4 : Tree 12 := .split 1 0x7032 0 5 (88954335142914) box30502_6_gram5 box30502_6_gram6
private theorem box30502_6_gram4_checked : box30502_6_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30502_6_gram4_run box30502_6_gram4_left_eq box30502_6_gram4_right_eq box30502_6_gram5_checked box30502_6_gram6_checked

def box30502_6_gram2 : Tree 12 := .split 1 0x2150 2 3 (66565018421401) box30502_6_gram3 box30502_6_gram4
private theorem box30502_6_gram2_checked : box30502_6_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_6_gram2_run box30502_6_gram2_left_eq box30502_6_gram2_right_eq box30502_6_gram3_checked box30502_6_gram4_checked

private theorem box30502_6_gram7_run : box30502_6_gram1_right.bind (run row30502Orientation.signs 0 0x0) = box30502_6_gram1_right :=
  run_from_zero row30502Orientation.signs 0 box30502_6_gram1_right

private def box30502_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram1_right 0 0 2 3 (66565018421401) false).map Grid.toRows)
private def box30502_6_gram7_left : Option (Grid 12) := box30502_6_gram7_leftRows.map Grid.ofRows
private theorem box30502_6_gram7_left_eq : splitChild? row30502Orientation.signs box30502_6_gram1_right 0 0 2 3 (66565018421401) false = box30502_6_gram7_left := by decide +kernel

private def box30502_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram1_right 0 0 2 3 (66565018421401) true).map Grid.toRows)
private def box30502_6_gram7_right : Option (Grid 12) := box30502_6_gram7_rightRows.map Grid.ofRows
private theorem box30502_6_gram7_right_eq : splitChild? row30502Orientation.signs box30502_6_gram1_right 0 0 2 3 (66565018421401) true = box30502_6_gram7_right := by decide +kernel

private def box30502_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram7_left.bind (run row30502Orientation.signs 32 0xb032b261b06161b021b0b6803270b160b2302130b3826052b032703250b1b061b6803270b160b6106175b265b061b680768031b561758073b3828732b0327032b05176803270b1607160b61061758732b132b0327032768032707160312076838073b3826352873270323270703232705320703232708720b083b38253727032))).map Grid.toRows)
private def box30502_6_gram8_run0 : Option (Grid 12) := box30502_6_gram8_run0Rows.map Grid.ofRows
private theorem box30502_6_gram8_run0_eq : (box30502_6_gram7_left.bind (run row30502Orientation.signs 32 0xb032b261b06161b021b0b6803270b160b2302130b3826052b032703250b1b061b6803270b160b6106175b265b061b680768031b561758073b3828732b0327032b05176803270b1607160b61061758732b132b0327032768032707160312076838073b3826352873270323270703232705320703232708720b083b38253727032)) = box30502_6_gram8_run0 := by decide +kernel

private def box30502_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram8_run0.bind (run row30502Orientation.signs 32 0xb032b261b06161b021b0b6803270b160b2302130b3826052b032703250b1b061b6803270b160b6106175b265b061b680768031b561758073b3828732b0327032))).map Grid.toRows)
private def box30502_6_gram8_run32 : Option (Grid 12) := box30502_6_gram8_run32Rows.map Grid.ofRows
private theorem box30502_6_gram8_run32_eq : (box30502_6_gram8_run0.bind (run row30502Orientation.signs 32 0xb032b261b06161b021b0b6803270b160b2302130b3826052b032703250b1b061b6803270b160b6106175b265b061b680768031b561758073b3828732b0327032)) = box30502_6_gram8_run32 := by decide +kernel

private theorem box30502_6_gram8_run : box30502_6_gram7_left.bind (run row30502Orientation.signs 64 0xb032b261b06161b021b0b6803270b160b2302130b3826052b032703250b1b061b6803270b160b6106175b265b061b680768031b561758073b3828732b0327032b05176803270b1607160b61061758732b132b0327032768032707160312076838073b3826352873270323270703232705320703232708720b083b38253727032) = box30502_6_gram8_run32 :=
  run_from_eq row30502Orientation.signs 32 32 0xb032b261b06161b021b0b6803270b160b2302130b3826052b032703250b1b061b6803270b160b6106175b265b061b680768031b561758073b3828732b0327032b05176803270b1607160b61061758732b132b0327032768032707160312076838073b3826352873270323270703232705320703232708720b083b38253727032 box30502_6_gram8_run0_eq (box30502_6_gram8_run32_eq)

def box30502_6_gram8 : Tree 12 := .close 64 0xb032b261b06161b021b0b6803270b160b2302130b3826052b032703250b1b061b6803270b160b6106175b265b061b680768031b561758073b3828732b0327032b05176803270b1607160b61061758732b132b0327032768032707160312076838073b3826352873270323270703232705320703232708720b083b38253727032
private theorem box30502_6_gram8_checked : box30502_6_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30502_6_gram8_run (by decide +kernel)

private def box30502_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram7_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_6_gram9_run0 : Option (Grid 12) := box30502_6_gram9_run0Rows.map Grid.ofRows
private theorem box30502_6_gram9_run0_eq : (box30502_6_gram7_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_6_gram9_run0 := by decide +kernel

private theorem box30502_6_gram9_run : box30502_6_gram7_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_6_gram9_run0 :=
  box30502_6_gram9_run0_eq

private def box30502_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram9_run0 0 0 0 5 (167234068039000) false).map Grid.toRows)
private def box30502_6_gram9_left : Option (Grid 12) := box30502_6_gram9_leftRows.map Grid.ofRows
private theorem box30502_6_gram9_left_eq : splitChild? row30502Orientation.signs box30502_6_gram9_run0 0 0 0 5 (167234068039000) false = box30502_6_gram9_left := by decide +kernel

private def box30502_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram9_run0 0 0 0 5 (167234068039000) true).map Grid.toRows)
private def box30502_6_gram9_right : Option (Grid 12) := box30502_6_gram9_rightRows.map Grid.ofRows
private theorem box30502_6_gram9_right_eq : splitChild? row30502Orientation.signs box30502_6_gram9_run0 0 0 0 5 (167234068039000) true = box30502_6_gram9_right := by decide +kernel

private def box30502_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram9_left.bind (run row30502Orientation.signs 28 0x80323280823032b880b2b082b280b320b051b086b065b182b160b685b065b68285608260816021608120b68581526052b051856021508520))).map Grid.toRows)
private def box30502_6_gram10_run0 : Option (Grid 12) := box30502_6_gram10_run0Rows.map Grid.ofRows
private theorem box30502_6_gram10_run0_eq : (box30502_6_gram9_left.bind (run row30502Orientation.signs 28 0x80323280823032b880b2b082b280b320b051b086b065b182b160b685b065b68285608260816021608120b68581526052b051856021508520)) = box30502_6_gram10_run0 := by decide +kernel

private theorem box30502_6_gram10_run : box30502_6_gram9_left.bind (run row30502Orientation.signs 28 0x80323280823032b880b2b082b280b320b051b086b065b182b160b685b065b68285608260816021608120b68581526052b051856021508520) = box30502_6_gram10_run0 :=
  box30502_6_gram10_run0_eq

def box30502_6_gram10 : Tree 12 := .close 28 0x80323280823032b880b2b082b280b320b051b086b065b182b160b685b065b68285608260816021608120b68581526052b051856021508520
private theorem box30502_6_gram10_checked : box30502_6_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box30502_6_gram10_run (by decide +kernel)

private def box30502_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram9_right.bind (run row30502Orientation.signs 4 0x7120216060522150))).map Grid.toRows)
private def box30502_6_gram11_run0 : Option (Grid 12) := box30502_6_gram11_run0Rows.map Grid.ofRows
private theorem box30502_6_gram11_run0_eq : (box30502_6_gram9_right.bind (run row30502Orientation.signs 4 0x7120216060522150)) = box30502_6_gram11_run0 := by decide +kernel

private theorem box30502_6_gram11_run : box30502_6_gram9_right.bind (run row30502Orientation.signs 4 0x7120216060522150) = box30502_6_gram11_run0 :=
  box30502_6_gram11_run0_eq

private def box30502_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram11_run0 0 0 2 3 (89815473589112) false).map Grid.toRows)
private def box30502_6_gram11_left : Option (Grid 12) := box30502_6_gram11_leftRows.map Grid.ofRows
private theorem box30502_6_gram11_left_eq : splitChild? row30502Orientation.signs box30502_6_gram11_run0 0 0 2 3 (89815473589112) false = box30502_6_gram11_left := by decide +kernel

private def box30502_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram11_run0 0 0 2 3 (89815473589112) true).map Grid.toRows)
private def box30502_6_gram11_right : Option (Grid 12) := box30502_6_gram11_rightRows.map Grid.ofRows
private theorem box30502_6_gram11_right_eq : splitChild? row30502Orientation.signs box30502_6_gram11_run0 0 0 2 3 (89815473589112) true = box30502_6_gram11_right := by decide +kernel

private def box30502_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120))).map Grid.toRows)
private def box30502_6_gram12_run0 : Option (Grid 12) := box30502_6_gram12_run0Rows.map Grid.ofRows
private theorem box30502_6_gram12_run0_eq : (box30502_6_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120)) = box30502_6_gram12_run0 := by decide +kernel

private theorem box30502_6_gram12_run : box30502_6_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120) = box30502_6_gram12_run0 :=
  box30502_6_gram12_run0_eq

private def box30502_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram12_run0 0 0 0 5 (186804001263021) false).map Grid.toRows)
private def box30502_6_gram12_left : Option (Grid 12) := box30502_6_gram12_leftRows.map Grid.ofRows
private theorem box30502_6_gram12_left_eq : splitChild? row30502Orientation.signs box30502_6_gram12_run0 0 0 0 5 (186804001263021) false = box30502_6_gram12_left := by decide +kernel

private def box30502_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram12_run0 0 0 0 5 (186804001263021) true).map Grid.toRows)
private def box30502_6_gram12_right : Option (Grid 12) := box30502_6_gram12_rightRows.map Grid.ofRows
private theorem box30502_6_gram12_right_eq : splitChild? row30502Orientation.signs box30502_6_gram12_run0 0 0 0 5 (186804001263021) true = box30502_6_gram12_right := by decide +kernel

private def box30502_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram12_left.bind (run row30502Orientation.signs 27 0xb08380b2b032b06132b0b680b230b320b382b182b051b32081b2b182b082615281602160615081b5b065b15281526052856021508520))).map Grid.toRows)
private def box30502_6_gram13_run0 : Option (Grid 12) := box30502_6_gram13_run0Rows.map Grid.ofRows
private theorem box30502_6_gram13_run0_eq : (box30502_6_gram12_left.bind (run row30502Orientation.signs 27 0xb08380b2b032b06132b0b680b230b320b382b182b051b32081b2b182b082615281602160615081b5b065b15281526052856021508520)) = box30502_6_gram13_run0 := by decide +kernel

private theorem box30502_6_gram13_run : box30502_6_gram12_left.bind (run row30502Orientation.signs 27 0xb08380b2b032b06132b0b680b230b320b382b182b051b32081b2b182b082615281602160615081b5b065b15281526052856021508520) = box30502_6_gram13_run0 :=
  box30502_6_gram13_run0_eq

def box30502_6_gram13 : Tree 12 := .close 27 0xb08380b2b032b06132b0b680b230b320b382b182b051b32081b2b182b082615281602160615081b5b065b15281526052856021508520
private theorem box30502_6_gram13_checked : box30502_6_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box30502_6_gram13_run (by decide +kernel)

private def box30502_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram12_right.bind (run row30502Orientation.signs 32 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b061b621b680b160b720b3208073b382b732b0328761b061b68061b5b265807381b2b382b1828761b061b621b6808160716061b5b265807381b2b1828761b051b621b6808160b320807381b2b1828732b0328761b051617581b2b382b1828160716021607620b3208120a597819398639753b0826352b052605221505320))).map Grid.toRows)
private def box30502_6_gram14_run0 : Option (Grid 12) := box30502_6_gram14_run0Rows.map Grid.ofRows
private theorem box30502_6_gram14_run0_eq : (box30502_6_gram12_right.bind (run row30502Orientation.signs 32 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b061b621b680b160b720b3208073b382b732b0328761b061b68061b5b265807381b2b382b1828761b061b621b6808160716061b5b265807381b2b1828761b051b621b6808160b320807381b2b1828732b0328761b051617581b2b382b1828160716021607620b3208120a597819398639753b0826352b052605221505320)) = box30502_6_gram14_run0 := by decide +kernel

private def box30502_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram14_run0.bind (run row30502Orientation.signs 32 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b061b621b680b160b720b3208073b382b732b0328761b061b68061b5b265807381b2b382b1828761b061b621b6808160716061b5b265807381b2b1828761))).map Grid.toRows)
private def box30502_6_gram14_run32 : Option (Grid 12) := box30502_6_gram14_run32Rows.map Grid.ofRows
private theorem box30502_6_gram14_run32_eq : (box30502_6_gram14_run0.bind (run row30502Orientation.signs 32 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b061b621b680b160b720b3208073b382b732b0328761b061b68061b5b265807381b2b382b1828761b061b621b6808160716061b5b265807381b2b1828761)) = box30502_6_gram14_run32 := by decide +kernel

private def box30502_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram14_run32.bind (run row30502Orientation.signs 32 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320))).map Grid.toRows)
private def box30502_6_gram14_run64 : Option (Grid 12) := box30502_6_gram14_run64Rows.map Grid.ofRows
private theorem box30502_6_gram14_run64_eq : (box30502_6_gram14_run32.bind (run row30502Orientation.signs 32 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320)) = box30502_6_gram14_run64 := by decide +kernel

private def box30502_6_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram14_run64.bind (run row30502Orientation.signs 3 0x319661757194))).map Grid.toRows)
private def box30502_6_gram14_run96 : Option (Grid 12) := box30502_6_gram14_run96Rows.map Grid.ofRows
private theorem box30502_6_gram14_run96_eq : (box30502_6_gram14_run64.bind (run row30502Orientation.signs 3 0x319661757194)) = box30502_6_gram14_run96 := by decide +kernel

private theorem box30502_6_gram14_run : box30502_6_gram12_right.bind (run row30502Orientation.signs 99 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b061b621b680b160b720b3208073b382b732b0328761b061b68061b5b265807381b2b382b1828761b061b621b6808160716061b5b265807381b2b1828761b051b621b6808160b320807381b2b1828732b0328761b051617581b2b382b1828160716021607620b3208120a597819398639753b0826352b052605221505320) = box30502_6_gram14_run96 :=
  run_from_eq row30502Orientation.signs 32 67 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b061b621b680b160b720b3208073b382b732b0328761b061b68061b5b265807381b2b382b1828761b061b621b6808160716061b5b265807381b2b1828761b051b621b6808160b320807381b2b1828732b0328761b051617581b2b382b1828160716021607620b3208120a597819398639753b0826352b052605221505320 box30502_6_gram14_run0_eq (run_from_eq row30502Orientation.signs 32 35 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b061b621b680b160b720b3208073b382b732b0328761b061b68061b5b265807381b2b382b1828761b061b621b6808160716061b5b265807381b2b1828761 box30502_6_gram14_run32_eq (run_from_eq row30502Orientation.signs 32 3 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320 box30502_6_gram14_run64_eq (box30502_6_gram14_run96_eq)))

def box30502_6_gram14 : Tree 12 := .close 99 0x319661757194917471606310918661b574a5a5b3986381b231b2b3825471b16081607160b620b32074ba63b861b5a375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b061b621b680b160b720b3208073b382b732b0328761b061b68061b5b265807381b2b382b1828761b061b621b6808160716061b5b265807381b2b1828761b051b621b6808160b320807381b2b1828732b0328761b051617581b2b382b1828160716021607620b3208120a597819398639753b0826352b052605221505320
private theorem box30502_6_gram14_checked : box30502_6_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box30502_6_gram14_run (by decide +kernel)

def box30502_6_gram12 : Tree 12 := .split 5 0x91757160762070323120 0 5 (186804001263021) box30502_6_gram13 box30502_6_gram14
private theorem box30502_6_gram12_checked : box30502_6_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box30502_6_gram12_run box30502_6_gram12_left_eq box30502_6_gram12_right_eq box30502_6_gram13_checked box30502_6_gram14_checked

private def box30502_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram11_right.bind (run row30502Orientation.signs 24 0x81b2b051b680b160b051b680b160b051b680b160b051b160b680b082b051b18281608120819391759753983253203120))).map Grid.toRows)
private def box30502_6_gram15_run0 : Option (Grid 12) := box30502_6_gram15_run0Rows.map Grid.ofRows
private theorem box30502_6_gram15_run0_eq : (box30502_6_gram11_right.bind (run row30502Orientation.signs 24 0x81b2b051b680b160b051b680b160b051b680b160b051b160b680b082b051b18281608120819391759753983253203120)) = box30502_6_gram15_run0 := by decide +kernel

private theorem box30502_6_gram15_run : box30502_6_gram11_right.bind (run row30502Orientation.signs 24 0x81b2b051b680b160b051b680b160b051b680b160b051b160b680b082b051b18281608120819391759753983253203120) = box30502_6_gram15_run0 :=
  box30502_6_gram15_run0_eq

private def box30502_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram15_run0 0 0 0 5 (186804001263021) false).map Grid.toRows)
private def box30502_6_gram15_left : Option (Grid 12) := box30502_6_gram15_leftRows.map Grid.ofRows
private theorem box30502_6_gram15_left_eq : splitChild? row30502Orientation.signs box30502_6_gram15_run0 0 0 0 5 (186804001263021) false = box30502_6_gram15_left := by decide +kernel

private def box30502_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram15_run0 0 0 0 5 (186804001263021) true).map Grid.toRows)
private def box30502_6_gram15_right : Option (Grid 12) := box30502_6_gram15_rightRows.map Grid.ofRows
private theorem box30502_6_gram15_right_eq : splitChild? row30502Orientation.signs box30502_6_gram15_run0 0 0 0 5 (186804001263021) true = box30502_6_gram15_right := by decide +kernel

private def box30502_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram15_left.bind (run row30502Orientation.signs 15 0xb3828230b32032b8b26580b2b061b621b680b1606150b3206052b0512150))).map Grid.toRows)
private def box30502_6_gram16_run0 : Option (Grid 12) := box30502_6_gram16_run0Rows.map Grid.ofRows
private theorem box30502_6_gram16_run0_eq : (box30502_6_gram15_left.bind (run row30502Orientation.signs 15 0xb3828230b32032b8b26580b2b061b621b680b1606150b3206052b0512150)) = box30502_6_gram16_run0 := by decide +kernel

private theorem box30502_6_gram16_run : box30502_6_gram15_left.bind (run row30502Orientation.signs 15 0xb3828230b32032b8b26580b2b061b621b680b1606150b3206052b0512150) = box30502_6_gram16_run0 :=
  box30502_6_gram16_run0_eq

def box30502_6_gram16 : Tree 12 := .close 15 0xb3828230b32032b8b26580b2b061b621b680b1606150b3206052b0512150
private theorem box30502_6_gram16_checked : box30502_6_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box30502_6_gram16_run (by decide +kernel)

private def box30502_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram15_right.bind (run row30502Orientation.signs 32 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2b3826381b051b6803160318661b5b265b15381b26381b051b621b6803160318661b5b265b15381b2b382b1826381b051b621b680316063b861b531b5b26581b2b382b182b051b621b680b320b265b182b051b621b680b386b26581b2b182b051b621b68081602160632061b5b26581b2b1826052b051b621b680b16021505320))).map Grid.toRows)
private def box30502_6_gram17_run0 : Option (Grid 12) := box30502_6_gram17_run0Rows.map Grid.ofRows
private theorem box30502_6_gram17_run0_eq : (box30502_6_gram15_right.bind (run row30502Orientation.signs 32 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2b3826381b051b6803160318661b5b265b15381b26381b051b621b6803160318661b5b265b15381b2b382b1826381b051b621b680316063b861b531b5b26581b2b382b182b051b621b680b320b265b182b051b621b680b386b26581b2b182b051b621b68081602160632061b5b26581b2b1826052b051b621b680b16021505320)) = box30502_6_gram17_run0 := by decide +kernel

private def box30502_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram17_run0.bind (run row30502Orientation.signs 32 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2b3826381b051b6803160318661b5b265b15381b26381b051b621b6803160318661b5b265b15381b2b382b1826381b051b621b680316063b861b531b5b26581b2))).map Grid.toRows)
private def box30502_6_gram17_run32 : Option (Grid 12) := box30502_6_gram17_run32Rows.map Grid.ofRows
private theorem box30502_6_gram17_run32_eq : (box30502_6_gram17_run0.bind (run row30502Orientation.signs 32 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2b3826381b051b6803160318661b5b265b15381b26381b051b621b6803160318661b5b265b15381b2b382b1826381b051b621b680316063b861b531b5b26581b2)) = box30502_6_gram17_run32 := by decide +kernel

private def box30502_6_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram17_run32.bind (run row30502Orientation.signs 32 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2))).map Grid.toRows)
private def box30502_6_gram17_run64 : Option (Grid 12) := box30502_6_gram17_run64Rows.map Grid.ofRows
private theorem box30502_6_gram17_run64_eq : (box30502_6_gram17_run32.bind (run row30502Orientation.signs 32 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2)) = box30502_6_gram17_run64 := by decide +kernel

private def box30502_6_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram17_run64.bind (run row30502Orientation.signs 19 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b265))).map Grid.toRows)
private def box30502_6_gram17_run96 : Option (Grid 12) := box30502_6_gram17_run96Rows.map Grid.ofRows
private theorem box30502_6_gram17_run96_eq : (box30502_6_gram17_run64.bind (run row30502Orientation.signs 19 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b265)) = box30502_6_gram17_run96 := by decide +kernel

private theorem box30502_6_gram17_run : box30502_6_gram15_right.bind (run row30502Orientation.signs 115 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2b3826381b051b6803160318661b5b265b15381b26381b051b621b6803160318661b5b265b15381b2b382b1826381b051b621b680316063b861b531b5b26581b2b382b182b051b621b680b320b265b182b051b621b680b386b26581b2b182b051b621b68081602160632061b5b26581b2b1826052b051b621b680b16021505320) = box30502_6_gram17_run96 :=
  run_from_eq row30502Orientation.signs 32 83 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2b3826381b051b6803160318661b5b265b15381b26381b051b621b6803160318661b5b265b15381b2b382b1826381b051b621b680316063b861b531b5b26581b2b382b182b051b621b680b320b265b182b051b621b680b386b26581b2b182b051b621b68081602160632061b5b26581b2b1826052b051b621b680b16021505320 box30502_6_gram17_run0_eq (run_from_eq row30502Orientation.signs 32 51 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2b3826381b051b6803160318661b5b265b15381b26381b051b621b6803160318661b5b265b15381b2b382b1826381b051b621b680316063b861b531b5b26581b2 box30502_6_gram17_run32_eq (run_from_eq row30502Orientation.signs 32 19 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2 box30502_6_gram17_run64_eq (box30502_6_gram17_run96_eq)))

def box30502_6_gram17 : Tree 12 := .close 115 0xb630b610b083608380b2b382b0626381b06182b0b6806180326081603160b320318661b5b26580939063b15381b2b3826381b061b621b68081603160318661b5b2658093b6839063b15381b2b0326381b051b6213160b3203186908661b5b2659863b15381b2b3826381b051b6803160318661b5b265b15381b26381b051b621b6803160318661b5b265b15381b2b382b1826381b051b621b680316063b861b531b5b26581b2b382b182b051b621b680b320b265b182b051b621b680b386b26581b2b182b051b621b68081602160632061b5b26581b2b1826052b051b621b680b16021505320
private theorem box30502_6_gram17_checked : box30502_6_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box30502_6_gram17_run (by decide +kernel)

def box30502_6_gram15 : Tree 12 := .split 24 0x81b2b051b680b160b051b680b160b051b680b160b051b160b680b082b051b18281608120819391759753983253203120 0 5 (186804001263021) box30502_6_gram16 box30502_6_gram17
private theorem box30502_6_gram15_checked : box30502_6_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box30502_6_gram15_run box30502_6_gram15_left_eq box30502_6_gram15_right_eq box30502_6_gram16_checked box30502_6_gram17_checked

def box30502_6_gram11 : Tree 12 := .split 4 0x7120216060522150 2 3 (89815473589112) box30502_6_gram12 box30502_6_gram15
private theorem box30502_6_gram11_checked : box30502_6_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_6_gram11_run box30502_6_gram11_left_eq box30502_6_gram11_right_eq box30502_6_gram12_checked box30502_6_gram15_checked

def box30502_6_gram9 : Tree 12 := .split 1 0x7032 0 5 (167234068039000) box30502_6_gram10 box30502_6_gram11
private theorem box30502_6_gram9_checked : box30502_6_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_6_gram9_run box30502_6_gram9_left_eq box30502_6_gram9_right_eq box30502_6_gram10_checked box30502_6_gram11_checked

def box30502_6_gram7 : Tree 12 := .split 0 0x0 2 3 (66565018421401) box30502_6_gram8 box30502_6_gram9
private theorem box30502_6_gram7_checked : box30502_6_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_6_gram7_run box30502_6_gram7_left_eq box30502_6_gram7_right_eq box30502_6_gram8_checked box30502_6_gram9_checked

def box30502_6_gram1 : Tree 12 := .split 0 0x0 0 5 (128094201590957) box30502_6_gram2 box30502_6_gram7
private theorem box30502_6_gram1_checked : box30502_6_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_6_gram1_run box30502_6_gram1_left_eq box30502_6_gram1_right_eq box30502_6_gram2_checked box30502_6_gram7_checked

private def box30502_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120))).map Grid.toRows)
private def box30502_6_gram18_run0 : Option (Grid 12) := box30502_6_gram18_run0Rows.map Grid.ofRows
private theorem box30502_6_gram18_run0_eq : (box30502_6_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120)) = box30502_6_gram18_run0 := by decide +kernel

private theorem box30502_6_gram18_run : box30502_6_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120) = box30502_6_gram18_run0 :=
  box30502_6_gram18_run0_eq

private def box30502_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram18_run0 0 0 0 5 (128094201590957) false).map Grid.toRows)
private def box30502_6_gram18_left : Option (Grid 12) := box30502_6_gram18_leftRows.map Grid.ofRows
private theorem box30502_6_gram18_left_eq : splitChild? row30502Orientation.signs box30502_6_gram18_run0 0 0 0 5 (128094201590957) false = box30502_6_gram18_left := by decide +kernel

private def box30502_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram18_run0 0 0 0 5 (128094201590957) true).map Grid.toRows)
private def box30502_6_gram18_right : Option (Grid 12) := box30502_6_gram18_rightRows.map Grid.ofRows
private theorem box30502_6_gram18_right_eq : splitChild? row30502Orientation.signs box30502_6_gram18_run0 0 0 0 5 (128094201590957) true = box30502_6_gram18_right := by decide +kernel

private def box30502_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram18_left.bind (run row30502Orientation.signs 12 0x908380629052605250869075605285205086706585935310))).map Grid.toRows)
private def box30502_6_gram19_run0 : Option (Grid 12) := box30502_6_gram19_run0Rows.map Grid.ofRows
private theorem box30502_6_gram19_run0_eq : (box30502_6_gram18_left.bind (run row30502Orientation.signs 12 0x908380629052605250869075605285205086706585935310)) = box30502_6_gram19_run0 := by decide +kernel

private theorem box30502_6_gram19_run : box30502_6_gram18_left.bind (run row30502Orientation.signs 12 0x908380629052605250869075605285205086706585935310) = box30502_6_gram19_run0 :=
  box30502_6_gram19_run0_eq

def box30502_6_gram19 : Tree 12 := .close 12 0x908380629052605250869075605285205086706585935310
private theorem box30502_6_gram19_checked : box30502_6_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box30502_6_gram19_run (by decide +kernel)

private theorem box30502_6_gram20_run : box30502_6_gram18_right.bind (run row30502Orientation.signs 0 0x0) = box30502_6_gram18_right :=
  run_from_zero row30502Orientation.signs 0 box30502_6_gram18_right

private def box30502_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram18_right 0 0 2 3 (159566839092247) false).map Grid.toRows)
private def box30502_6_gram20_left : Option (Grid 12) := box30502_6_gram20_leftRows.map Grid.ofRows
private theorem box30502_6_gram20_left_eq : splitChild? row30502Orientation.signs box30502_6_gram18_right 0 0 2 3 (159566839092247) false = box30502_6_gram20_left := by decide +kernel

private def box30502_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram18_right 0 0 2 3 (159566839092247) true).map Grid.toRows)
private def box30502_6_gram20_right : Option (Grid 12) := box30502_6_gram20_rightRows.map Grid.ofRows
private theorem box30502_6_gram20_right_eq : splitChild? row30502Orientation.signs box30502_6_gram18_right 0 0 2 3 (159566839092247) true = box30502_6_gram20_right := by decide +kernel

private def box30502_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram20_left.bind (run row30502Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30502_6_gram21_run0 : Option (Grid 12) := box30502_6_gram21_run0Rows.map Grid.ofRows
private theorem box30502_6_gram21_run0_eq : (box30502_6_gram20_left.bind (run row30502Orientation.signs 1 0x8130)) = box30502_6_gram21_run0 := by decide +kernel

private theorem box30502_6_gram21_run : box30502_6_gram20_left.bind (run row30502Orientation.signs 1 0x8130) = box30502_6_gram21_run0 :=
  box30502_6_gram21_run0_eq

private def box30502_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram21_run0 0 0 0 5 (167234068039000) false).map Grid.toRows)
private def box30502_6_gram21_left : Option (Grid 12) := box30502_6_gram21_leftRows.map Grid.ofRows
private theorem box30502_6_gram21_left_eq : splitChild? row30502Orientation.signs box30502_6_gram21_run0 0 0 0 5 (167234068039000) false = box30502_6_gram21_left := by decide +kernel

private def box30502_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram21_run0 0 0 0 5 (167234068039000) true).map Grid.toRows)
private def box30502_6_gram21_right : Option (Grid 12) := box30502_6_gram21_rightRows.map Grid.ofRows
private theorem box30502_6_gram21_right_eq : splitChild? row30502Orientation.signs box30502_6_gram21_run0 0 0 0 5 (167234068039000) true = box30502_6_gram21_right := by decide +kernel

private def box30502_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram21_left.bind (run row30502Orientation.signs 32 0xb082b061b680618080939083986363818061b051908681b58093b1828260b160816031209086b685b065986390528560216063208120b6856052b051856021508520))).map Grid.toRows)
private def box30502_6_gram22_run0 : Option (Grid 12) := box30502_6_gram22_run0Rows.map Grid.ofRows
private theorem box30502_6_gram22_run0_eq : (box30502_6_gram21_left.bind (run row30502Orientation.signs 32 0xb082b061b680618080939083986363818061b051908681b58093b1828260b160816031209086b685b065986390528560216063208120b6856052b051856021508520)) = box30502_6_gram22_run0 := by decide +kernel

private def box30502_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram22_run0.bind (run row30502Orientation.signs 1 0xb082))).map Grid.toRows)
private def box30502_6_gram22_run32 : Option (Grid 12) := box30502_6_gram22_run32Rows.map Grid.ofRows
private theorem box30502_6_gram22_run32_eq : (box30502_6_gram22_run0.bind (run row30502Orientation.signs 1 0xb082)) = box30502_6_gram22_run32 := by decide +kernel

private theorem box30502_6_gram22_run : box30502_6_gram21_left.bind (run row30502Orientation.signs 33 0xb082b061b680618080939083986363818061b051908681b58093b1828260b160816031209086b685b065986390528560216063208120b6856052b051856021508520) = box30502_6_gram22_run32 :=
  run_from_eq row30502Orientation.signs 32 1 0xb082b061b680618080939083986363818061b051908681b58093b1828260b160816031209086b685b065986390528560216063208120b6856052b051856021508520 box30502_6_gram22_run0_eq (box30502_6_gram22_run32_eq)

def box30502_6_gram22 : Tree 12 := .close 33 0xb082b061b680618080939083986363818061b051908681b58093b1828260b160816031209086b685b065986390528560216063208120b6856052b051856021508520
private theorem box30502_6_gram22_checked : box30502_6_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box30502_6_gram22_run (by decide +kernel)

private def box30502_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram21_right.bind (run row30502Orientation.signs 18 0xb051b680b160b051b160b680b983b082b351b0513120b182816021608120605221505320))).map Grid.toRows)
private def box30502_6_gram23_run0 : Option (Grid 12) := box30502_6_gram23_run0Rows.map Grid.ofRows
private theorem box30502_6_gram23_run0_eq : (box30502_6_gram21_right.bind (run row30502Orientation.signs 18 0xb051b680b160b051b160b680b983b082b351b0513120b182816021608120605221505320)) = box30502_6_gram23_run0 := by decide +kernel

private theorem box30502_6_gram23_run : box30502_6_gram21_right.bind (run row30502Orientation.signs 18 0xb051b680b160b051b160b680b983b082b351b0513120b182816021608120605221505320) = box30502_6_gram23_run0 :=
  box30502_6_gram23_run0_eq

private def box30502_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram23_run0 0 0 2 3 (136316383924535) false).map Grid.toRows)
private def box30502_6_gram23_left : Option (Grid 12) := box30502_6_gram23_leftRows.map Grid.ofRows
private theorem box30502_6_gram23_left_eq : splitChild? row30502Orientation.signs box30502_6_gram23_run0 0 0 2 3 (136316383924535) false = box30502_6_gram23_left := by decide +kernel

private def box30502_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram23_run0 0 0 2 3 (136316383924535) true).map Grid.toRows)
private def box30502_6_gram23_right : Option (Grid 12) := box30502_6_gram23_rightRows.map Grid.ofRows
private theorem box30502_6_gram23_right_eq : splitChild? row30502Orientation.signs box30502_6_gram23_run0 0 0 2 3 (136316383924535) true = box30502_6_gram23_right := by decide +kernel

private def box30502_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram23_left.bind (run row30502Orientation.signs 4 0x81b27032b051b160))).map Grid.toRows)
private def box30502_6_gram24_run0 : Option (Grid 12) := box30502_6_gram24_run0Rows.map Grid.ofRows
private theorem box30502_6_gram24_run0_eq : (box30502_6_gram23_left.bind (run row30502Orientation.signs 4 0x81b27032b051b160)) = box30502_6_gram24_run0 := by decide +kernel

private theorem box30502_6_gram24_run : box30502_6_gram23_left.bind (run row30502Orientation.signs 4 0x81b27032b051b160) = box30502_6_gram24_run0 :=
  box30502_6_gram24_run0_eq

private def box30502_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram24_run0 0 0 0 5 (186804001263021) false).map Grid.toRows)
private def box30502_6_gram24_left : Option (Grid 12) := box30502_6_gram24_leftRows.map Grid.ofRows
private theorem box30502_6_gram24_left_eq : splitChild? row30502Orientation.signs box30502_6_gram24_run0 0 0 0 5 (186804001263021) false = box30502_6_gram24_left := by decide +kernel

private def box30502_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_6_gram24_run0 0 0 0 5 (186804001263021) true).map Grid.toRows)
private def box30502_6_gram24_right : Option (Grid 12) := box30502_6_gram24_rightRows.map Grid.ofRows
private theorem box30502_6_gram24_right_eq : splitChild? row30502Orientation.signs box30502_6_gram24_run0 0 0 0 5 (186804001263021) true = box30502_6_gram24_right := by decide +kernel

private def box30502_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram24_left.bind (run row30502Orientation.signs 30 0x1096908398b290b280b2b982b932b06182b0b680b160b320b26580939863907261529052b051b621b680b16021606320975392536052b05121505320))).map Grid.toRows)
private def box30502_6_gram25_run0 : Option (Grid 12) := box30502_6_gram25_run0Rows.map Grid.ofRows
private theorem box30502_6_gram25_run0_eq : (box30502_6_gram24_left.bind (run row30502Orientation.signs 30 0x1096908398b290b280b2b982b932b06182b0b680b160b320b26580939863907261529052b051b621b680b16021606320975392536052b05121505320)) = box30502_6_gram25_run0 := by decide +kernel

private theorem box30502_6_gram25_run : box30502_6_gram24_left.bind (run row30502Orientation.signs 30 0x1096908398b290b280b2b982b932b06182b0b680b160b320b26580939863907261529052b051b621b680b16021606320975392536052b05121505320) = box30502_6_gram25_run0 :=
  box30502_6_gram25_run0_eq

def box30502_6_gram25 : Tree 12 := .close 30 0x1096908398b290b280b2b982b932b06182b0b680b160b320b26580939863907261529052b051b621b680b16021606320975392536052b05121505320
private theorem box30502_6_gram25_checked : box30502_6_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box30502_6_gram25_run (by decide +kernel)

private def box30502_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram24_right.bind (run row30502Orientation.signs 32 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061b6808160316061b58093906381b2b1826381b061b621b6808160316061b5b2658093906381b2b1826381b051b621b6808160316063b861b5b265809381b2b182b680b3209086b265986363818061b051b621b6803160312063b881b2b1829072b051b62181602160b320632061b5b2659753925381b2b1826052b62121505320))).map Grid.toRows)
private def box30502_6_gram26_run0 : Option (Grid 12) := box30502_6_gram26_run0Rows.map Grid.ofRows
private theorem box30502_6_gram26_run0_eq : (box30502_6_gram24_right.bind (run row30502Orientation.signs 32 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061b6808160316061b58093906381b2b1826381b061b621b6808160316061b5b2658093906381b2b1826381b051b621b6808160316063b861b5b265809381b2b182b680b3209086b265986363818061b051b621b6803160312063b881b2b1829072b051b62181602160b320632061b5b2659753925381b2b1826052b62121505320)) = box30502_6_gram26_run0 := by decide +kernel

private def box30502_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram26_run0.bind (run row30502Orientation.signs 32 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061b6808160316061b58093906381b2b1826381b061b621b6808160316061b5b2658093906381b2b1826381b051b621b6808160316063b861b5b265809381b2b182))).map Grid.toRows)
private def box30502_6_gram26_run32 : Option (Grid 12) := box30502_6_gram26_run32Rows.map Grid.ofRows
private theorem box30502_6_gram26_run32_eq : (box30502_6_gram26_run0.bind (run row30502Orientation.signs 32 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061b6808160316061b58093906381b2b1826381b061b621b6808160316061b5b2658093906381b2b1826381b051b621b6808160316063b861b5b265809381b2b182)) = box30502_6_gram26_run32 := by decide +kernel

private def box30502_6_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram26_run32.bind (run row30502Orientation.signs 16 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061))).map Grid.toRows)
private def box30502_6_gram26_run64 : Option (Grid 12) := box30502_6_gram26_run64Rows.map Grid.ofRows
private theorem box30502_6_gram26_run64_eq : (box30502_6_gram26_run32.bind (run row30502Orientation.signs 16 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061)) = box30502_6_gram26_run64 := by decide +kernel

private theorem box30502_6_gram26_run : box30502_6_gram24_right.bind (run row30502Orientation.signs 80 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061b6808160316061b58093906381b2b1826381b061b621b6808160316061b5b2658093906381b2b1826381b051b621b6808160316063b861b5b265809381b2b182b680b3209086b265986363818061b051b621b6803160312063b881b2b1829072b051b62181602160b320632061b5b2659753925381b2b1826052b62121505320) = box30502_6_gram26_run64 :=
  run_from_eq row30502Orientation.signs 32 48 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061b6808160316061b58093906381b2b1826381b061b621b6808160316061b5b2658093906381b2b1826381b051b621b6808160316063b861b5b265809381b2b182b680b3209086b265986363818061b051b621b6803160312063b881b2b1829072b051b62181602160b320632061b5b2659753925381b2b1826052b62121505320 box30502_6_gram26_run0_eq (run_from_eq row30502Orientation.signs 32 16 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061b6808160316061b58093906381b2b1826381b061b621b6808160316061b5b2658093906381b2b1826381b051b621b6808160316063b861b5b265809381b2b182 box30502_6_gram26_run32_eq (box30502_6_gram26_run64_eq))

def box30502_6_gram26 : Tree 12 := .close 80 0x1096908380b2b2618261b06182b0b680618080939083986390636381b0618061b6808160316061b58093906381b2b1826381b061b621b6808160316061b5b2658093906381b2b1826381b051b621b6808160316063b861b5b265809381b2b182b680b3209086b265986363818061b051b621b6803160312063b881b2b1829072b051b62181602160b320632061b5b2659753925381b2b1826052b62121505320
private theorem box30502_6_gram26_checked : box30502_6_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box30502_6_gram26_run (by decide +kernel)

def box30502_6_gram24 : Tree 12 := .split 4 0x81b27032b051b160 0 5 (186804001263021) box30502_6_gram25 box30502_6_gram26
private theorem box30502_6_gram24_checked : box30502_6_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box30502_6_gram24_run box30502_6_gram24_left_eq box30502_6_gram24_right_eq box30502_6_gram25_checked box30502_6_gram26_checked

private def box30502_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram23_right.bind (run row30502Orientation.signs 32 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b6802180b1609230b320b61021b69086b295809398b281b290b2b982b682b082b932b061b6802180b1609230b3209086b295809381b2b982b682b182b082b932b061b680b16081609230b3209086b295809381b2b982b682b082b932b051b680b160b3209086b2959253b9829072b93298327032b0519231b680b160b32053203120))).map Grid.toRows)
private def box30502_6_gram27_run0 : Option (Grid 12) := box30502_6_gram27_run0Rows.map Grid.ofRows
private theorem box30502_6_gram27_run0_eq : (box30502_6_gram23_right.bind (run row30502Orientation.signs 32 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b6802180b1609230b320b61021b69086b295809398b281b290b2b982b682b082b932b061b6802180b1609230b3209086b295809381b2b982b682b182b082b932b061b680b16081609230b3209086b295809381b2b982b682b082b932b051b680b160b3209086b2959253b9829072b93298327032b0519231b680b160b32053203120)) = box30502_6_gram27_run0 := by decide +kernel

private def box30502_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram27_run0.bind (run row30502Orientation.signs 32 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b6802180b1609230b320b61021b69086b295809398b281b290b2b982b682b082b932b061b6802180b1609230b3209086b295809381b2b982b682b182b082b932b061))).map Grid.toRows)
private def box30502_6_gram27_run32 : Option (Grid 12) := box30502_6_gram27_run32Rows.map Grid.ofRows
private theorem box30502_6_gram27_run32_eq : (box30502_6_gram27_run0.bind (run row30502Orientation.signs 32 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b6802180b1609230b320b61021b69086b295809398b281b290b2b982b682b082b932b061b6802180b1609230b3209086b295809381b2b982b682b182b082b932b061)) = box30502_6_gram27_run32 := by decide +kernel

private def box30502_6_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram27_run32.bind (run row30502Orientation.signs 32 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b680))).map Grid.toRows)
private def box30502_6_gram27_run64 : Option (Grid 12) := box30502_6_gram27_run64Rows.map Grid.ofRows
private theorem box30502_6_gram27_run64_eq : (box30502_6_gram27_run32.bind (run row30502Orientation.signs 32 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b680)) = box30502_6_gram27_run64 := by decide +kernel

private theorem box30502_6_gram27_run : box30502_6_gram23_right.bind (run row30502Orientation.signs 96 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b6802180b1609230b320b61021b69086b295809398b281b290b2b982b682b082b932b061b6802180b1609230b3209086b295809381b2b982b682b182b082b932b061b680b16081609230b3209086b295809381b2b982b682b082b932b051b680b160b3209086b2959253b9829072b93298327032b0519231b680b160b32053203120) = box30502_6_gram27_run64 :=
  run_from_eq row30502Orientation.signs 32 64 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b6802180b1609230b320b61021b69086b295809398b281b290b2b982b682b082b932b061b6802180b1609230b3209086b295809381b2b982b682b182b082b932b061b680b16081609230b3209086b295809381b2b982b682b082b932b051b680b160b3209086b2959253b9829072b93298327032b0519231b680b160b32053203120 box30502_6_gram27_run0_eq (run_from_eq row30502Orientation.signs 32 32 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b6802180b1609230b320b61021b69086b295809398b281b290b2b982b682b082b932b061b6802180b1609230b3209086b295809381b2b982b682b182b082b932b061 box30502_6_gram27_run32_eq (box30502_6_gram27_run64_eq))

def box30502_6_gram27 : Tree 12 := .close 96 0x908380b290727032b261b06182b0b68061802180b160b61032b992b621b6b29592b38093908398b281b290b280b260b2b392b982b082b9329832b06182b0b6802180b1609230b320b61021b69086b295809398b281b290b2b982b682b082b932b061b6802180b1609230b3209086b295809381b2b982b682b182b082b932b061b680b16081609230b3209086b295809381b2b982b682b082b932b051b680b160b3209086b2959253b9829072b93298327032b0519231b680b160b32053203120
private theorem box30502_6_gram27_checked : box30502_6_gram27.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box30502_6_gram27_run (by decide +kernel)

def box30502_6_gram23 : Tree 12 := .split 18 0xb051b680b160b051b160b680b983b082b351b0513120b182816021608120605221505320 2 3 (136316383924535) box30502_6_gram24 box30502_6_gram27
private theorem box30502_6_gram23_checked : box30502_6_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box30502_6_gram23_run box30502_6_gram23_left_eq box30502_6_gram23_right_eq box30502_6_gram24_checked box30502_6_gram27_checked

def box30502_6_gram21 : Tree 12 := .split 1 0x8130 0 5 (167234068039000) box30502_6_gram22 box30502_6_gram23
private theorem box30502_6_gram21_checked : box30502_6_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box30502_6_gram21_run box30502_6_gram21_left_eq box30502_6_gram21_right_eq box30502_6_gram22_checked box30502_6_gram23_checked

private def box30502_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_6_gram20_right.bind (run row30502Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30502_6_gram28_run0 : Option (Grid 12) := box30502_6_gram28_run0Rows.map Grid.ofRows
private theorem box30502_6_gram28_run0_eq : (box30502_6_gram20_right.bind (run row30502Orientation.signs 1 0x9832)) = box30502_6_gram28_run0 := by decide +kernel

private theorem box30502_6_gram28_run : box30502_6_gram20_right.bind (run row30502Orientation.signs 1 0x9832) = box30502_6_gram28_run0 :=
  box30502_6_gram28_run0_eq

def box30502_6_gram28 : Tree 12 := .close 1 0x9832
private theorem box30502_6_gram28_checked : box30502_6_gram28.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box30502_6_gram28_run (by decide +kernel)

def box30502_6_gram20 : Tree 12 := .split 0 0x0 2 3 (159566839092247) box30502_6_gram21 box30502_6_gram28
private theorem box30502_6_gram20_checked : box30502_6_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box30502_6_gram20_run box30502_6_gram20_left_eq box30502_6_gram20_right_eq box30502_6_gram21_checked box30502_6_gram28_checked

def box30502_6_gram18 : Tree 12 := .split 3 0x539298323120 0 5 (128094201590957) box30502_6_gram19 box30502_6_gram20
private theorem box30502_6_gram18_checked : box30502_6_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_6_gram18_run box30502_6_gram18_left_eq box30502_6_gram18_right_eq box30502_6_gram19_checked box30502_6_gram20_checked

def box30502_6_gram0 : Tree 12 := .split 3 0x927676922160 2 3 (113065928756824) box30502_6_gram1 box30502_6_gram18
private theorem box30502_6_gram0_checked : box30502_6_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_6_start = true :=
  Tree.checkToFrom_split_eq box30502_6_gram0_run box30502_6_gram0_left_eq box30502_6_gram0_right_eq box30502_6_gram1_checked box30502_6_gram18_checked

def box30502_6 : CoherenceTree 12 := .box box30502_6_gram0

theorem box30502_6_checked : box30502_6.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30502_6_gram0)
    box30502_6_start_eq box30502_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
