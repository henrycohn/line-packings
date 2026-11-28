module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30502_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30502_5_start : Option (Grid 12) := box30502_5_startRows.map Grid.ofRows
private theorem box30502_5_start_eq : (some (angleStart row30502Pattern row30502Cuts (205635062673177, 206004498580110))) = box30502_5_start := by decide +kernel

private def box30502_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_start.bind (run row30502Orientation.signs 6 0x76929276b682506181602160))).map Grid.toRows)
private def box30502_5_gram0_run0 : Option (Grid 12) := box30502_5_gram0_run0Rows.map Grid.ofRows
private theorem box30502_5_gram0_run0_eq : (box30502_5_start.bind (run row30502Orientation.signs 6 0x76929276b682506181602160)) = box30502_5_gram0_run0 := by decide +kernel

private theorem box30502_5_gram0_run : box30502_5_start.bind (run row30502Orientation.signs 6 0x76929276b682506181602160) = box30502_5_gram0_run0 :=
  box30502_5_gram0_run0_eq

private def box30502_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram0_run0 0 0 2 3 (112494026408898) false).map Grid.toRows)
private def box30502_5_gram0_left : Option (Grid 12) := box30502_5_gram0_leftRows.map Grid.ofRows
private theorem box30502_5_gram0_left_eq : splitChild? row30502Orientation.signs box30502_5_gram0_run0 0 0 2 3 (112494026408898) false = box30502_5_gram0_left := by decide +kernel

private def box30502_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram0_run0 0 0 2 3 (112494026408898) true).map Grid.toRows)
private def box30502_5_gram0_right : Option (Grid 12) := box30502_5_gram0_rightRows.map Grid.ofRows
private theorem box30502_5_gram0_right_eq : splitChild? row30502Orientation.signs box30502_5_gram0_run0 0 0 2 3 (112494026408898) true = box30502_5_gram0_right := by decide +kernel

private theorem box30502_5_gram1_run : box30502_5_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_5_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_5_gram0_left

private def box30502_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram0_left 0 0 0 5 (127459561297800) false).map Grid.toRows)
private def box30502_5_gram1_left : Option (Grid 12) := box30502_5_gram1_leftRows.map Grid.ofRows
private theorem box30502_5_gram1_left_eq : splitChild? row30502Orientation.signs box30502_5_gram0_left 0 0 0 5 (127459561297800) false = box30502_5_gram1_left := by decide +kernel

private def box30502_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram0_left 0 0 0 5 (127459561297800) true).map Grid.toRows)
private def box30502_5_gram1_right : Option (Grid 12) := box30502_5_gram1_rightRows.map Grid.ofRows
private theorem box30502_5_gram1_right_eq : splitChild? row30502Orientation.signs box30502_5_gram0_left 0 0 0 5 (127459561297800) true = box30502_5_gram1_right := by decide +kernel

private def box30502_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram1_left.bind (run row30502Orientation.signs 2 0xb0512150))).map Grid.toRows)
private def box30502_5_gram2_run0 : Option (Grid 12) := box30502_5_gram2_run0Rows.map Grid.ofRows
private theorem box30502_5_gram2_run0_eq : (box30502_5_gram1_left.bind (run row30502Orientation.signs 2 0xb0512150)) = box30502_5_gram2_run0 := by decide +kernel

private theorem box30502_5_gram2_run : box30502_5_gram1_left.bind (run row30502Orientation.signs 2 0xb0512150) = box30502_5_gram2_run0 :=
  box30502_5_gram2_run0_eq

private def box30502_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram2_run0 0 0 2 3 (65738790323292) false).map Grid.toRows)
private def box30502_5_gram2_left : Option (Grid 12) := box30502_5_gram2_leftRows.map Grid.ofRows
private theorem box30502_5_gram2_left_eq : splitChild? row30502Orientation.signs box30502_5_gram2_run0 0 0 2 3 (65738790323292) false = box30502_5_gram2_left := by decide +kernel

private def box30502_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram2_run0 0 0 2 3 (65738790323292) true).map Grid.toRows)
private def box30502_5_gram2_right : Option (Grid 12) := box30502_5_gram2_rightRows.map Grid.ofRows
private theorem box30502_5_gram2_right_eq : splitChild? row30502Orientation.signs box30502_5_gram2_run0 0 0 2 3 (65738790323292) true = box30502_5_gram2_right := by decide +kernel

private def box30502_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram2_left.bind (run row30502Orientation.signs 23 0x65808560508680b560b5b0658593807350b28732b032b0515370327098608720b12053b89075b083b38270325320))).map Grid.toRows)
private def box30502_5_gram3_run0 : Option (Grid 12) := box30502_5_gram3_run0Rows.map Grid.ofRows
private theorem box30502_5_gram3_run0_eq : (box30502_5_gram2_left.bind (run row30502Orientation.signs 23 0x65808560508680b560b5b0658593807350b28732b032b0515370327098608720b12053b89075b083b38270325320)) = box30502_5_gram3_run0 := by decide +kernel

private theorem box30502_5_gram3_run : box30502_5_gram2_left.bind (run row30502Orientation.signs 23 0x65808560508680b560b5b0658593807350b28732b032b0515370327098608720b12053b89075b083b38270325320) = box30502_5_gram3_run0 :=
  box30502_5_gram3_run0_eq

def box30502_5_gram3 : Tree 12 := .close 23 0x65808560508680b560b5b0658593807350b28732b032b0515370327098608720b12053b89075b083b38270325320
private theorem box30502_5_gram3_checked : box30502_5_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_5_gram3_run (by decide +kernel)

private def box30502_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram2_right.bind (run row30502Orientation.signs 22 0x6085806560528560508660528520508685618120218681202186812021868120218681202186812081303120))).map Grid.toRows)
private def box30502_5_gram4_run0 : Option (Grid 12) := box30502_5_gram4_run0Rows.map Grid.ofRows
private theorem box30502_5_gram4_run0_eq : (box30502_5_gram2_right.bind (run row30502Orientation.signs 22 0x6085806560528560508660528520508685618120218681202186812021868120218681202186812081303120)) = box30502_5_gram4_run0 := by decide +kernel

private theorem box30502_5_gram4_run : box30502_5_gram2_right.bind (run row30502Orientation.signs 22 0x6085806560528560508660528520508685618120218681202186812021868120218681202186812081303120) = box30502_5_gram4_run0 :=
  box30502_5_gram4_run0_eq

def box30502_5_gram4 : Tree 12 := .close 22 0x6085806560528560508660528520508685618120218681202186812021868120218681202186812081303120
private theorem box30502_5_gram4_checked : box30502_5_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box30502_5_gram4_run (by decide +kernel)

def box30502_5_gram2 : Tree 12 := .split 2 0xb0512150 2 3 (65738790323292) box30502_5_gram3 box30502_5_gram4
private theorem box30502_5_gram2_checked : box30502_5_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_5_gram2_run box30502_5_gram2_left_eq box30502_5_gram2_right_eq box30502_5_gram3_checked box30502_5_gram4_checked

private def box30502_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram1_right.bind (run row30502Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30502_5_gram5_run0 : Option (Grid 12) := box30502_5_gram5_run0Rows.map Grid.ofRows
private theorem box30502_5_gram5_run0_eq : (box30502_5_gram1_right.bind (run row30502Orientation.signs 1 0x8520)) = box30502_5_gram5_run0 := by decide +kernel

private theorem box30502_5_gram5_run : box30502_5_gram1_right.bind (run row30502Orientation.signs 1 0x8520) = box30502_5_gram5_run0 :=
  box30502_5_gram5_run0_eq

private def box30502_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram5_run0 0 0 2 3 (65738790323292) false).map Grid.toRows)
private def box30502_5_gram5_left : Option (Grid 12) := box30502_5_gram5_leftRows.map Grid.ofRows
private theorem box30502_5_gram5_left_eq : splitChild? row30502Orientation.signs box30502_5_gram5_run0 0 0 2 3 (65738790323292) false = box30502_5_gram5_left := by decide +kernel

private def box30502_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram5_run0 0 0 2 3 (65738790323292) true).map Grid.toRows)
private def box30502_5_gram5_right : Option (Grid 12) := box30502_5_gram5_rightRows.map Grid.ofRows
private theorem box30502_5_gram5_right_eq : splitChild? row30502Orientation.signs box30502_5_gram5_run0 0 0 2 3 (65738790323292) true = box30502_5_gram5_right := by decide +kernel

private def box30502_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram5_left.bind (run row30502Orientation.signs 32 0xb680b61060b8b032b06161b0b6803270b160b61060b86175b2657032b061762121b0b680327071602130b120b61031b561757683807363528732b0327032b0513270b16071605320b6107683b38263528732b132b03270323270532031207032327070323270b382703232708720b083b38253727032))).map Grid.toRows)
private def box30502_5_gram6_run0 : Option (Grid 12) := box30502_5_gram6_run0Rows.map Grid.ofRows
private theorem box30502_5_gram6_run0_eq : (box30502_5_gram5_left.bind (run row30502Orientation.signs 32 0xb680b61060b8b032b06161b0b6803270b160b61060b86175b2657032b061762121b0b680327071602130b120b61031b561757683807363528732b0327032b0513270b16071605320b6107683b38263528732b132b03270323270532031207032327070323270b382703232708720b083b38253727032)) = box30502_5_gram6_run0 := by decide +kernel

private def box30502_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram6_run0.bind (run row30502Orientation.signs 27 0xb680b61060b8b032b06161b0b6803270b160b61060b86175b2657032b061762121b0b680327071602130b120b61031b5617576838073))).map Grid.toRows)
private def box30502_5_gram6_run32 : Option (Grid 12) := box30502_5_gram6_run32Rows.map Grid.ofRows
private theorem box30502_5_gram6_run32_eq : (box30502_5_gram6_run0.bind (run row30502Orientation.signs 27 0xb680b61060b8b032b06161b0b6803270b160b61060b86175b2657032b061762121b0b680327071602130b120b61031b5617576838073)) = box30502_5_gram6_run32 := by decide +kernel

private theorem box30502_5_gram6_run : box30502_5_gram5_left.bind (run row30502Orientation.signs 59 0xb680b61060b8b032b06161b0b6803270b160b61060b86175b2657032b061762121b0b680327071602130b120b61031b561757683807363528732b0327032b0513270b16071605320b6107683b38263528732b132b03270323270532031207032327070323270b382703232708720b083b38253727032) = box30502_5_gram6_run32 :=
  run_from_eq row30502Orientation.signs 32 27 0xb680b61060b8b032b06161b0b6803270b160b61060b86175b2657032b061762121b0b680327071602130b120b61031b561757683807363528732b0327032b0513270b16071605320b6107683b38263528732b132b03270323270532031207032327070323270b382703232708720b083b38253727032 box30502_5_gram6_run0_eq (box30502_5_gram6_run32_eq)

def box30502_5_gram6 : Tree 12 := .close 59 0xb680b61060b8b032b06161b0b6803270b160b61060b86175b2657032b061762121b0b680327071602130b120b61031b561757683807363528732b0327032b0513270b16071605320b6107683b38263528732b132b03270323270532031207032327070323270b382703232708720b083b38253727032
private theorem box30502_5_gram6_checked : box30502_5_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30502_5_gram6_run (by decide +kernel)

private theorem box30502_5_gram7_run : box30502_5_gram5_right.bind (run row30502Orientation.signs 0 0x0) = box30502_5_gram5_right :=
  run_from_zero row30502Orientation.signs 0 box30502_5_gram5_right

private def box30502_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram5_right 0 0 0 5 (166732029938955) false).map Grid.toRows)
private def box30502_5_gram7_left : Option (Grid 12) := box30502_5_gram7_leftRows.map Grid.ofRows
private theorem box30502_5_gram7_left_eq : splitChild? row30502Orientation.signs box30502_5_gram5_right 0 0 0 5 (166732029938955) false = box30502_5_gram7_left := by decide +kernel

private def box30502_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram5_right 0 0 0 5 (166732029938955) true).map Grid.toRows)
private def box30502_5_gram7_right : Option (Grid 12) := box30502_5_gram7_rightRows.map Grid.ofRows
private theorem box30502_5_gram7_right_eq : splitChild? row30502Orientation.signs box30502_5_gram5_right 0 0 0 5 (166732029938955) true = box30502_5_gram7_right := by decide +kernel

private def box30502_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram7_left.bind (run row30502Orientation.signs 21 0x823032b880b2b061b680b280b320b082b051b160b086b685b065b68285608260b6856052b05185608520))).map Grid.toRows)
private def box30502_5_gram8_run0 : Option (Grid 12) := box30502_5_gram8_run0Rows.map Grid.ofRows
private theorem box30502_5_gram8_run0_eq : (box30502_5_gram7_left.bind (run row30502Orientation.signs 21 0x823032b880b2b061b680b280b320b082b051b160b086b685b065b68285608260b6856052b05185608520)) = box30502_5_gram8_run0 := by decide +kernel

private theorem box30502_5_gram8_run : box30502_5_gram7_left.bind (run row30502Orientation.signs 21 0x823032b880b2b061b680b280b320b082b051b160b086b685b065b68285608260b6856052b05185608520) = box30502_5_gram8_run0 :=
  box30502_5_gram8_run0_eq

def box30502_5_gram8 : Tree 12 := .close 21 0x823032b880b2b061b680b280b320b082b051b160b086b685b065b68285608260b6856052b05185608520
private theorem box30502_5_gram8_checked : box30502_5_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30502_5_gram8_run (by decide +kernel)

private def box30502_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram7_right.bind (run row30502Orientation.signs 3 0x216060522150))).map Grid.toRows)
private def box30502_5_gram9_run0 : Option (Grid 12) := box30502_5_gram9_run0Rows.map Grid.ofRows
private theorem box30502_5_gram9_run0_eq : (box30502_5_gram7_right.bind (run row30502Orientation.signs 3 0x216060522150)) = box30502_5_gram9_run0 := by decide +kernel

private theorem box30502_5_gram9_run : box30502_5_gram7_right.bind (run row30502Orientation.signs 3 0x216060522150) = box30502_5_gram9_run0 :=
  box30502_5_gram9_run0_eq

private def box30502_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram9_run0 0 0 2 3 (89116408366095) false).map Grid.toRows)
private def box30502_5_gram9_left : Option (Grid 12) := box30502_5_gram9_leftRows.map Grid.ofRows
private theorem box30502_5_gram9_left_eq : splitChild? row30502Orientation.signs box30502_5_gram9_run0 0 0 2 3 (89116408366095) false = box30502_5_gram9_left := by decide +kernel

private def box30502_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram9_run0 0 0 2 3 (89116408366095) true).map Grid.toRows)
private def box30502_5_gram9_right : Option (Grid 12) := box30502_5_gram9_rightRows.map Grid.ofRows
private theorem box30502_5_gram9_right_eq : splitChild? row30502Orientation.signs box30502_5_gram9_run0 0 0 2 3 (89116408366095) true = box30502_5_gram9_right := by decide +kernel

private def box30502_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram9_left.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_5_gram10_run0 : Option (Grid 12) := box30502_5_gram10_run0Rows.map Grid.ofRows
private theorem box30502_5_gram10_run0_eq : (box30502_5_gram9_left.bind (run row30502Orientation.signs 1 0x7032)) = box30502_5_gram10_run0 := by decide +kernel

private theorem box30502_5_gram10_run : box30502_5_gram9_left.bind (run row30502Orientation.signs 1 0x7032) = box30502_5_gram10_run0 :=
  box30502_5_gram10_run0_eq

private def box30502_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram10_run0 0 0 0 5 (186368264259532) false).map Grid.toRows)
private def box30502_5_gram10_left : Option (Grid 12) := box30502_5_gram10_leftRows.map Grid.ofRows
private theorem box30502_5_gram10_left_eq : splitChild? row30502Orientation.signs box30502_5_gram10_run0 0 0 0 5 (186368264259532) false = box30502_5_gram10_left := by decide +kernel

private def box30502_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram10_run0 0 0 0 5 (186368264259532) true).map Grid.toRows)
private def box30502_5_gram10_right : Option (Grid 12) := box30502_5_gram10_rightRows.map Grid.ofRows
private theorem box30502_5_gram10_right_eq : splitChild? row30502Orientation.signs box30502_5_gram10_run0 0 0 0 5 (186368264259532) true = box30502_5_gram10_right := by decide +kernel

private def box30502_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram10_left.bind (run row30502Orientation.signs 21 0xb08380b2b032b05132b0b230b320b382b182b051b32081b2b182b0828160812081b5b065b15285602150))).map Grid.toRows)
private def box30502_5_gram11_run0 : Option (Grid 12) := box30502_5_gram11_run0Rows.map Grid.ofRows
private theorem box30502_5_gram11_run0_eq : (box30502_5_gram10_left.bind (run row30502Orientation.signs 21 0xb08380b2b032b05132b0b230b320b382b182b051b32081b2b182b0828160812081b5b065b15285602150)) = box30502_5_gram11_run0 := by decide +kernel

private theorem box30502_5_gram11_run : box30502_5_gram10_left.bind (run row30502Orientation.signs 21 0xb08380b2b032b05132b0b230b320b382b182b051b32081b2b182b0828160812081b5b065b15285602150) = box30502_5_gram11_run0 :=
  box30502_5_gram11_run0_eq

def box30502_5_gram11 : Tree 12 := .close 21 0xb08380b2b032b05132b0b230b320b382b182b051b32081b2b182b0828160812081b5b065b15285602150
private theorem box30502_5_gram11_checked : box30502_5_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box30502_5_gram11_run (by decide +kernel)

private def box30502_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram10_right.bind (run row30502Orientation.signs 32 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b38254b187618261b0618061b451b621b680b1608160b720b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b16081607160b720b32061b5b26580738761b061b621b680807381b2b1828732b0328761b0517160617581b2b382b1828160716021607620b3208120a59781b5b082b1528152b052605221505320))).map Grid.toRows)
private def box30502_5_gram12_run0 : Option (Grid 12) := box30502_5_gram12_run0Rows.map Grid.ofRows
private theorem box30502_5_gram12_run0_eq : (box30502_5_gram10_right.bind (run row30502Orientation.signs 32 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b38254b187618261b0618061b451b621b680b1608160b720b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b16081607160b720b32061b5b26580738761b061b621b680807381b2b1828732b0328761b0517160617581b2b382b1828160716021607620b3208120a59781b5b082b1528152b052605221505320)) = box30502_5_gram12_run0 := by decide +kernel

private def box30502_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram12_run0.bind (run row30502Orientation.signs 32 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b38254b187618261b0618061b451b621b680b1608160b720b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b16081607160b720b32061b5b265))).map Grid.toRows)
private def box30502_5_gram12_run32 : Option (Grid 12) := box30502_5_gram12_run32Rows.map Grid.ofRows
private theorem box30502_5_gram12_run32_eq : (box30502_5_gram12_run0.bind (run row30502Orientation.signs 32 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b38254b187618261b0618061b451b621b680b1608160b720b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b16081607160b720b32061b5b265)) = box30502_5_gram12_run32 := by decide +kernel

private def box30502_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram12_run32.bind (run row30502Orientation.signs 32 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b382))).map Grid.toRows)
private def box30502_5_gram12_run64 : Option (Grid 12) := box30502_5_gram12_run64Rows.map Grid.ofRows
private theorem box30502_5_gram12_run64_eq : (box30502_5_gram12_run32.bind (run row30502Orientation.signs 32 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b382)) = box30502_5_gram12_run64 := by decide +kernel

private def box30502_5_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram12_run64.bind (run row30502Orientation.signs 9 0x43b9b4a943a9b9a7b4a7b49797a574a543a5))).map Grid.toRows)
private def box30502_5_gram12_run96 : Option (Grid 12) := box30502_5_gram12_run96Rows.map Grid.ofRows
private theorem box30502_5_gram12_run96_eq : (box30502_5_gram12_run64.bind (run row30502Orientation.signs 9 0x43b9b4a943a9b9a7b4a7b49797a574a543a5)) = box30502_5_gram12_run96 := by decide +kernel

private theorem box30502_5_gram12_run : box30502_5_gram10_right.bind (run row30502Orientation.signs 105 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b38254b187618261b0618061b451b621b680b1608160b720b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b16081607160b720b32061b5b26580738761b061b621b680807381b2b1828732b0328761b0517160617581b2b382b1828160716021607620b3208120a59781b5b082b1528152b052605221505320) = box30502_5_gram12_run96 :=
  run_from_eq row30502Orientation.signs 32 73 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b38254b187618261b0618061b451b621b680b1608160b720b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b16081607160b720b32061b5b26580738761b061b621b680807381b2b1828732b0328761b0517160617581b2b382b1828160716021607620b3208120a59781b5b082b1528152b052605221505320 box30502_5_gram12_run0_eq (run_from_eq row30502Orientation.signs 32 41 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b38254b187618261b0618061b451b621b680b1608160b720b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b16081607160b720b32061b5b265 box30502_5_gram12_run32_eq (run_from_eq row30502Orientation.signs 32 9 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b382 box30502_5_gram12_run64_eq (box30502_5_gram12_run96_eq)))

def box30502_5_gram12 : Tree 12 := .close 105 0x43b9b4a943a9b9a7b4a7b49797a574a543a57495a3954395a975a375a954a5b3b98397839863b953b382b73287325471876182b032b071608230b720b320631074ba63b861b5a975a375a5b3807331b2b38254b187618261b0618061b451b621b680b1608160b720b320a3b761b5b265807381b2b382b182b732b0328761b061b621b680b16081607160b720b32061b5b26580738761b061b621b680807381b2b1828732b0328761b0517160617581b2b382b1828160716021607620b3208120a59781b5b082b1528152b052605221505320
private theorem box30502_5_gram12_checked : box30502_5_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30502_5_gram12_run (by decide +kernel)

def box30502_5_gram10 : Tree 12 := .split 1 0x7032 0 5 (186368264259532) box30502_5_gram11 box30502_5_gram12
private theorem box30502_5_gram10_checked : box30502_5_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box30502_5_gram10_run box30502_5_gram10_left_eq box30502_5_gram10_right_eq box30502_5_gram11_checked box30502_5_gram12_checked

private def box30502_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram9_right.bind (run row30502Orientation.signs 20 0xb051b680b160b051b680b160b051b680b160b051b680b182b082b05181b5b1828160812081303120))).map Grid.toRows)
private def box30502_5_gram13_run0 : Option (Grid 12) := box30502_5_gram13_run0Rows.map Grid.ofRows
private theorem box30502_5_gram13_run0_eq : (box30502_5_gram9_right.bind (run row30502Orientation.signs 20 0xb051b680b160b051b680b160b051b680b160b051b680b182b082b05181b5b1828160812081303120)) = box30502_5_gram13_run0 := by decide +kernel

private theorem box30502_5_gram13_run : box30502_5_gram9_right.bind (run row30502Orientation.signs 20 0xb051b680b160b051b680b160b051b680b160b051b680b182b082b05181b5b1828160812081303120) = box30502_5_gram13_run0 :=
  box30502_5_gram13_run0_eq

private def box30502_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram13_run0 0 0 0 5 (186368264259532) false).map Grid.toRows)
private def box30502_5_gram13_left : Option (Grid 12) := box30502_5_gram13_leftRows.map Grid.ofRows
private theorem box30502_5_gram13_left_eq : splitChild? row30502Orientation.signs box30502_5_gram13_run0 0 0 0 5 (186368264259532) false = box30502_5_gram13_left := by decide +kernel

private def box30502_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram13_run0 0 0 0 5 (186368264259532) true).map Grid.toRows)
private def box30502_5_gram13_right : Option (Grid 12) := box30502_5_gram13_rightRows.map Grid.ofRows
private theorem box30502_5_gram13_right_eq : splitChild? row30502Orientation.signs box30502_5_gram13_run0 0 0 0 5 (186368264259532) true = box30502_5_gram13_right := by decide +kernel

private def box30502_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram13_left.bind (run row30502Orientation.signs 19 0x653263818160316063205320312063b832b881b2b62121606150b320b2656052b051b6212150))).map Grid.toRows)
private def box30502_5_gram14_run0 : Option (Grid 12) := box30502_5_gram14_run0Rows.map Grid.ofRows
private theorem box30502_5_gram14_run0_eq : (box30502_5_gram13_left.bind (run row30502Orientation.signs 19 0x653263818160316063205320312063b832b881b2b62121606150b320b2656052b051b6212150)) = box30502_5_gram14_run0 := by decide +kernel

private theorem box30502_5_gram14_run : box30502_5_gram13_left.bind (run row30502Orientation.signs 19 0x653263818160316063205320312063b832b881b2b62121606150b320b2656052b051b6212150) = box30502_5_gram14_run0 :=
  box30502_5_gram14_run0_eq

def box30502_5_gram14 : Tree 12 := .close 19 0x653263818160316063205320312063b832b881b2b62121606150b320b2656052b051b6212150
private theorem box30502_5_gram14_checked : box30502_5_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box30502_5_gram14_run (by decide +kernel)

private def box30502_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram13_right.bind (run row30502Orientation.signs 32 0xb631b321b680638061803180218032608160318661b5b2658093b6839083986381639063b15381b2b38263818061b0513160b3203186908661b5b2659863b15381b26381b051b621b680316063b8318661b5b265b15381b2b382b182b051b621b680b160816031602160b320632063b861b5b26581b26052b051b621b680b1602150b3205320))).map Grid.toRows)
private def box30502_5_gram15_run0 : Option (Grid 12) := box30502_5_gram15_run0Rows.map Grid.ofRows
private theorem box30502_5_gram15_run0_eq : (box30502_5_gram13_right.bind (run row30502Orientation.signs 32 0xb631b321b680638061803180218032608160318661b5b2658093b6839083986381639063b15381b2b38263818061b0513160b3203186908661b5b2659863b15381b26381b051b621b680316063b8318661b5b265b15381b2b382b182b051b621b680b160816031602160b320632063b861b5b26581b26052b051b621b680b1602150b3205320)) = box30502_5_gram15_run0 := by decide +kernel

private def box30502_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram15_run0.bind (run row30502Orientation.signs 32 0xb631b321b680638061803180218032608160318661b5b2658093b6839083986381639063b15381b2b38263818061b0513160b3203186908661b5b2659863b15381b26381b051))).map Grid.toRows)
private def box30502_5_gram15_run32 : Option (Grid 12) := box30502_5_gram15_run32Rows.map Grid.ofRows
private theorem box30502_5_gram15_run32_eq : (box30502_5_gram15_run0.bind (run row30502Orientation.signs 32 0xb631b321b680638061803180218032608160318661b5b2658093b6839083986381639063b15381b2b38263818061b0513160b3203186908661b5b2659863b15381b26381b051)) = box30502_5_gram15_run32 := by decide +kernel

private def box30502_5_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram15_run32.bind (run row30502Orientation.signs 3 0xb631b321b680))).map Grid.toRows)
private def box30502_5_gram15_run64 : Option (Grid 12) := box30502_5_gram15_run64Rows.map Grid.ofRows
private theorem box30502_5_gram15_run64_eq : (box30502_5_gram15_run32.bind (run row30502Orientation.signs 3 0xb631b321b680)) = box30502_5_gram15_run64 := by decide +kernel

private theorem box30502_5_gram15_run : box30502_5_gram13_right.bind (run row30502Orientation.signs 67 0xb631b321b680638061803180218032608160318661b5b2658093b6839083986381639063b15381b2b38263818061b0513160b3203186908661b5b2659863b15381b26381b051b621b680316063b8318661b5b265b15381b2b382b182b051b621b680b160816031602160b320632063b861b5b26581b26052b051b621b680b1602150b3205320) = box30502_5_gram15_run64 :=
  run_from_eq row30502Orientation.signs 32 35 0xb631b321b680638061803180218032608160318661b5b2658093b6839083986381639063b15381b2b38263818061b0513160b3203186908661b5b2659863b15381b26381b051b621b680316063b8318661b5b265b15381b2b382b182b051b621b680b160816031602160b320632063b861b5b26581b26052b051b621b680b1602150b3205320 box30502_5_gram15_run0_eq (run_from_eq row30502Orientation.signs 32 3 0xb631b321b680638061803180218032608160318661b5b2658093b6839083986381639063b15381b2b38263818061b0513160b3203186908661b5b2659863b15381b26381b051 box30502_5_gram15_run32_eq (box30502_5_gram15_run64_eq))

def box30502_5_gram15 : Tree 12 := .close 67 0xb631b321b680638061803180218032608160318661b5b2658093b6839083986381639063b15381b2b38263818061b0513160b3203186908661b5b2659863b15381b26381b051b621b680316063b8318661b5b265b15381b2b382b182b051b621b680b160816031602160b320632063b861b5b26581b26052b051b621b680b1602150b3205320
private theorem box30502_5_gram15_checked : box30502_5_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box30502_5_gram15_run (by decide +kernel)

def box30502_5_gram13 : Tree 12 := .split 20 0xb051b680b160b051b680b160b051b680b160b051b680b182b082b05181b5b1828160812081303120 0 5 (186368264259532) box30502_5_gram14 box30502_5_gram15
private theorem box30502_5_gram13_checked : box30502_5_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_5_gram13_run box30502_5_gram13_left_eq box30502_5_gram13_right_eq box30502_5_gram14_checked box30502_5_gram15_checked

def box30502_5_gram9 : Tree 12 := .split 3 0x216060522150 2 3 (89116408366095) box30502_5_gram10 box30502_5_gram13
private theorem box30502_5_gram9_checked : box30502_5_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_5_gram9_run box30502_5_gram9_left_eq box30502_5_gram9_right_eq box30502_5_gram10_checked box30502_5_gram13_checked

def box30502_5_gram7 : Tree 12 := .split 0 0x0 0 5 (166732029938955) box30502_5_gram8 box30502_5_gram9
private theorem box30502_5_gram7_checked : box30502_5_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box30502_5_gram7_run box30502_5_gram7_left_eq box30502_5_gram7_right_eq box30502_5_gram8_checked box30502_5_gram9_checked

def box30502_5_gram5 : Tree 12 := .split 1 0x8520 2 3 (65738790323292) box30502_5_gram6 box30502_5_gram7
private theorem box30502_5_gram5_checked : box30502_5_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_5_gram5_run box30502_5_gram5_left_eq box30502_5_gram5_right_eq box30502_5_gram6_checked box30502_5_gram7_checked

def box30502_5_gram1 : Tree 12 := .split 0 0x0 0 5 (127459561297800) box30502_5_gram2 box30502_5_gram5
private theorem box30502_5_gram1_checked : box30502_5_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_5_gram1_run box30502_5_gram1_left_eq box30502_5_gram1_right_eq box30502_5_gram2_checked box30502_5_gram5_checked

private def box30502_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120))).map Grid.toRows)
private def box30502_5_gram16_run0 : Option (Grid 12) := box30502_5_gram16_run0Rows.map Grid.ofRows
private theorem box30502_5_gram16_run0_eq : (box30502_5_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120)) = box30502_5_gram16_run0 := by decide +kernel

private theorem box30502_5_gram16_run : box30502_5_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120) = box30502_5_gram16_run0 :=
  box30502_5_gram16_run0_eq

private def box30502_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram16_run0 0 0 0 5 (127459561297800) false).map Grid.toRows)
private def box30502_5_gram16_left : Option (Grid 12) := box30502_5_gram16_leftRows.map Grid.ofRows
private theorem box30502_5_gram16_left_eq : splitChild? row30502Orientation.signs box30502_5_gram16_run0 0 0 0 5 (127459561297800) false = box30502_5_gram16_left := by decide +kernel

private def box30502_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram16_run0 0 0 0 5 (127459561297800) true).map Grid.toRows)
private def box30502_5_gram16_right : Option (Grid 12) := box30502_5_gram16_rightRows.map Grid.ofRows
private theorem box30502_5_gram16_right_eq : splitChild? row30502Orientation.signs box30502_5_gram16_run0 0 0 0 5 (127459561297800) true = box30502_5_gram16_right := by decide +kernel

private def box30502_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram16_left.bind (run row30502Orientation.signs 13 0x6580856050868065809390526052852050869075706585935310))).map Grid.toRows)
private def box30502_5_gram17_run0 : Option (Grid 12) := box30502_5_gram17_run0Rows.map Grid.ofRows
private theorem box30502_5_gram17_run0_eq : (box30502_5_gram16_left.bind (run row30502Orientation.signs 13 0x6580856050868065809390526052852050869075706585935310)) = box30502_5_gram17_run0 := by decide +kernel

private theorem box30502_5_gram17_run : box30502_5_gram16_left.bind (run row30502Orientation.signs 13 0x6580856050868065809390526052852050869075706585935310) = box30502_5_gram17_run0 :=
  box30502_5_gram17_run0_eq

def box30502_5_gram17 : Tree 12 := .close 13 0x6580856050868065809390526052852050869075706585935310
private theorem box30502_5_gram17_checked : box30502_5_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box30502_5_gram17_run (by decide +kernel)

private theorem box30502_5_gram18_run : box30502_5_gram16_right.bind (run row30502Orientation.signs 0 0x0) = box30502_5_gram16_right :=
  run_from_zero row30502Orientation.signs 0 box30502_5_gram16_right

private def box30502_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram16_right 0 0 2 3 (159249262494504) false).map Grid.toRows)
private def box30502_5_gram18_left : Option (Grid 12) := box30502_5_gram18_leftRows.map Grid.ofRows
private theorem box30502_5_gram18_left_eq : splitChild? row30502Orientation.signs box30502_5_gram16_right 0 0 2 3 (159249262494504) false = box30502_5_gram18_left := by decide +kernel

private def box30502_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram16_right 0 0 2 3 (159249262494504) true).map Grid.toRows)
private def box30502_5_gram18_right : Option (Grid 12) := box30502_5_gram18_rightRows.map Grid.ofRows
private theorem box30502_5_gram18_right_eq : splitChild? row30502Orientation.signs box30502_5_gram16_right 0 0 2 3 (159249262494504) true = box30502_5_gram18_right := by decide +kernel

private def box30502_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram18_left.bind (run row30502Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30502_5_gram19_run0 : Option (Grid 12) := box30502_5_gram19_run0Rows.map Grid.ofRows
private theorem box30502_5_gram19_run0_eq : (box30502_5_gram18_left.bind (run row30502Orientation.signs 1 0x8130)) = box30502_5_gram19_run0 := by decide +kernel

private theorem box30502_5_gram19_run : box30502_5_gram18_left.bind (run row30502Orientation.signs 1 0x8130) = box30502_5_gram19_run0 :=
  box30502_5_gram19_run0_eq

private def box30502_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram19_run0 0 0 0 5 (166732029938955) false).map Grid.toRows)
private def box30502_5_gram19_left : Option (Grid 12) := box30502_5_gram19_leftRows.map Grid.ofRows
private theorem box30502_5_gram19_left_eq : splitChild? row30502Orientation.signs box30502_5_gram19_run0 0 0 0 5 (166732029938955) false = box30502_5_gram19_left := by decide +kernel

private def box30502_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram19_run0 0 0 0 5 (166732029938955) true).map Grid.toRows)
private def box30502_5_gram19_right : Option (Grid 12) := box30502_5_gram19_rightRows.map Grid.ofRows
private theorem box30502_5_gram19_right_eq : splitChild? row30502Orientation.signs box30502_5_gram19_run0 0 0 0 5 (166732029938955) true = box30502_5_gram19_right := by decide +kernel

private def box30502_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram19_left.bind (run row30502Orientation.signs 32 0x908380b290529832b06182b0b680b280b160b6508093b082b051b1609230b0869086b685b0659863b68290528560826063206395b6856052b051856085205320))).map Grid.toRows)
private def box30502_5_gram20_run0 : Option (Grid 12) := box30502_5_gram20_run0Rows.map Grid.ofRows
private theorem box30502_5_gram20_run0_eq : (box30502_5_gram19_left.bind (run row30502Orientation.signs 32 0x908380b290529832b06182b0b680b280b160b6508093b082b051b1609230b0869086b685b0659863b68290528560826063206395b6856052b051856085205320)) = box30502_5_gram20_run0 := by decide +kernel

private theorem box30502_5_gram20_run : box30502_5_gram19_left.bind (run row30502Orientation.signs 32 0x908380b290529832b06182b0b680b280b160b6508093b082b051b1609230b0869086b685b0659863b68290528560826063206395b6856052b051856085205320) = box30502_5_gram20_run0 :=
  box30502_5_gram20_run0_eq

def box30502_5_gram20 : Tree 12 := .close 32 0x908380b290529832b06182b0b680b280b160b6508093b082b051b1609230b0869086b685b0659863b68290528560826063206395b6856052b051856085205320
private theorem box30502_5_gram20_checked : box30502_5_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box30502_5_gram20_run (by decide +kernel)

private def box30502_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram19_right.bind (run row30502Orientation.signs 9 0xb680b082b051b18281602160812060522150))).map Grid.toRows)
private def box30502_5_gram21_run0 : Option (Grid 12) := box30502_5_gram21_run0Rows.map Grid.ofRows
private theorem box30502_5_gram21_run0_eq : (box30502_5_gram19_right.bind (run row30502Orientation.signs 9 0xb680b082b051b18281602160812060522150)) = box30502_5_gram21_run0 := by decide +kernel

private theorem box30502_5_gram21_run : box30502_5_gram19_right.bind (run row30502Orientation.signs 9 0xb680b082b051b18281602160812060522150) = box30502_5_gram21_run0 :=
  box30502_5_gram21_run0_eq

private def box30502_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram21_run0 0 0 2 3 (135871644451701) false).map Grid.toRows)
private def box30502_5_gram21_left : Option (Grid 12) := box30502_5_gram21_leftRows.map Grid.ofRows
private theorem box30502_5_gram21_left_eq : splitChild? row30502Orientation.signs box30502_5_gram21_run0 0 0 2 3 (135871644451701) false = box30502_5_gram21_left := by decide +kernel

private def box30502_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram21_run0 0 0 2 3 (135871644451701) true).map Grid.toRows)
private def box30502_5_gram21_right : Option (Grid 12) := box30502_5_gram21_rightRows.map Grid.ofRows
private theorem box30502_5_gram21_right_eq : splitChild? row30502Orientation.signs box30502_5_gram21_run0 0 0 2 3 (135871644451701) true = box30502_5_gram21_right := by decide +kernel

private def box30502_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram21_left.bind (run row30502Orientation.signs 9 0xb320b680b160b051b680b1607032b051b160))).map Grid.toRows)
private def box30502_5_gram22_run0 : Option (Grid 12) := box30502_5_gram22_run0Rows.map Grid.ofRows
private theorem box30502_5_gram22_run0_eq : (box30502_5_gram21_left.bind (run row30502Orientation.signs 9 0xb320b680b160b051b680b1607032b051b160)) = box30502_5_gram22_run0 := by decide +kernel

private theorem box30502_5_gram22_run : box30502_5_gram21_left.bind (run row30502Orientation.signs 9 0xb320b680b160b051b680b1607032b051b160) = box30502_5_gram22_run0 :=
  box30502_5_gram22_run0_eq

private def box30502_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram22_run0 0 0 0 5 (186368264259532) false).map Grid.toRows)
private def box30502_5_gram22_left : Option (Grid 12) := box30502_5_gram22_leftRows.map Grid.ofRows
private theorem box30502_5_gram22_left_eq : splitChild? row30502Orientation.signs box30502_5_gram22_run0 0 0 0 5 (186368264259532) false = box30502_5_gram22_left := by decide +kernel

private def box30502_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_5_gram22_run0 0 0 0 5 (186368264259532) true).map Grid.toRows)
private def box30502_5_gram22_right : Option (Grid 12) := box30502_5_gram22_rightRows.map Grid.ofRows
private theorem box30502_5_gram22_right_eq : splitChild? row30502Orientation.signs box30502_5_gram22_run0 0 0 0 5 (186368264259532) true = box30502_5_gram22_right := by decide +kernel

private def box30502_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram22_left.bind (run row30502Orientation.signs 32 0x9083986380b2907270326381b061b680b2806180b160316032b8b2658093986381b290729052b061b62182b0b680b16021606150b3206320b265975392536052b051b62121505320))).map Grid.toRows)
private def box30502_5_gram23_run0 : Option (Grid 12) := box30502_5_gram23_run0Rows.map Grid.ofRows
private theorem box30502_5_gram23_run0_eq : (box30502_5_gram22_left.bind (run row30502Orientation.signs 32 0x9083986380b2907270326381b061b680b2806180b160316032b8b2658093986381b290729052b061b62182b0b680b16021606150b3206320b265975392536052b051b62121505320)) = box30502_5_gram23_run0 := by decide +kernel

private def box30502_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram23_run0.bind (run row30502Orientation.signs 4 0x9083986380b29072))).map Grid.toRows)
private def box30502_5_gram23_run32 : Option (Grid 12) := box30502_5_gram23_run32Rows.map Grid.ofRows
private theorem box30502_5_gram23_run32_eq : (box30502_5_gram23_run0.bind (run row30502Orientation.signs 4 0x9083986380b29072)) = box30502_5_gram23_run32 := by decide +kernel

private theorem box30502_5_gram23_run : box30502_5_gram22_left.bind (run row30502Orientation.signs 36 0x9083986380b2907270326381b061b680b2806180b160316032b8b2658093986381b290729052b061b62182b0b680b16021606150b3206320b265975392536052b051b62121505320) = box30502_5_gram23_run32 :=
  run_from_eq row30502Orientation.signs 32 4 0x9083986380b2907270326381b061b680b2806180b160316032b8b2658093986381b290729052b061b62182b0b680b16021606150b3206320b265975392536052b051b62121505320 box30502_5_gram23_run0_eq (box30502_5_gram23_run32_eq)

def box30502_5_gram23 : Tree 12 := .close 36 0x9083986380b2907270326381b061b680b2806180b160316032b8b2658093986381b290729052b061b62182b0b680b16021606150b3206320b265975392536052b051b62121505320
private theorem box30502_5_gram23_checked : box30502_5_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box30502_5_gram23_run (by decide +kernel)

private def box30502_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram22_right.bind (run row30502Orientation.signs 32 0x1096908380b2b2818261b061b6806180218081608093908398639063638180613160908661b5986381b2b18290726381b051b621b1608160316021606320312063b861b5b2659753925381b26052b62121505320))).map Grid.toRows)
private def box30502_5_gram24_run0 : Option (Grid 12) := box30502_5_gram24_run0Rows.map Grid.ofRows
private theorem box30502_5_gram24_run0_eq : (box30502_5_gram22_right.bind (run row30502Orientation.signs 32 0x1096908380b2b2818261b061b6806180218081608093908398639063638180613160908661b5986381b2b18290726381b051b621b1608160316021606320312063b861b5b2659753925381b26052b62121505320)) = box30502_5_gram24_run0 := by decide +kernel

private def box30502_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram24_run0.bind (run row30502Orientation.signs 10 0x1096908380b2b2818261b061b680618021808160))).map Grid.toRows)
private def box30502_5_gram24_run32 : Option (Grid 12) := box30502_5_gram24_run32Rows.map Grid.ofRows
private theorem box30502_5_gram24_run32_eq : (box30502_5_gram24_run0.bind (run row30502Orientation.signs 10 0x1096908380b2b2818261b061b680618021808160)) = box30502_5_gram24_run32 := by decide +kernel

private theorem box30502_5_gram24_run : box30502_5_gram22_right.bind (run row30502Orientation.signs 42 0x1096908380b2b2818261b061b6806180218081608093908398639063638180613160908661b5986381b2b18290726381b051b621b1608160316021606320312063b861b5b2659753925381b26052b62121505320) = box30502_5_gram24_run32 :=
  run_from_eq row30502Orientation.signs 32 10 0x1096908380b2b2818261b061b6806180218081608093908398639063638180613160908661b5986381b2b18290726381b051b621b1608160316021606320312063b861b5b2659753925381b26052b62121505320 box30502_5_gram24_run0_eq (box30502_5_gram24_run32_eq)

def box30502_5_gram24 : Tree 12 := .close 42 0x1096908380b2b2818261b061b6806180218081608093908398639063638180613160908661b5986381b2b18290726381b051b621b1608160316021606320312063b861b5b2659753925381b26052b62121505320
private theorem box30502_5_gram24_checked : box30502_5_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box30502_5_gram24_run (by decide +kernel)

def box30502_5_gram22 : Tree 12 := .split 9 0xb320b680b160b051b680b1607032b051b160 0 5 (186368264259532) box30502_5_gram23 box30502_5_gram24
private theorem box30502_5_gram22_checked : box30502_5_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box30502_5_gram22_run box30502_5_gram22_left_eq box30502_5_gram22_right_eq box30502_5_gram23_checked box30502_5_gram24_checked

private def box30502_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram21_right.bind (run row30502Orientation.signs 32 0xb082b06182b0b68061808093908398b281b290b280b2b982b932b06182b0b6802180b1609230b3209086b295809398b281b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b051b680b160b3209086b295b98392539072b93298327032b051b160b3205320))).map Grid.toRows)
private def box30502_5_gram25_run0 : Option (Grid 12) := box30502_5_gram25_run0Rows.map Grid.ofRows
private theorem box30502_5_gram25_run0_eq : (box30502_5_gram21_right.bind (run row30502Orientation.signs 32 0xb082b06182b0b68061808093908398b281b290b280b2b982b932b06182b0b6802180b1609230b3209086b295809398b281b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b051b680b160b3209086b295b98392539072b93298327032b051b160b3205320)) = box30502_5_gram25_run0 := by decide +kernel

private def box30502_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram25_run0.bind (run row30502Orientation.signs 24 0xb082b06182b0b68061808093908398b281b290b280b2b982b932b06182b0b6802180b1609230b3209086b295809398b2))).map Grid.toRows)
private def box30502_5_gram25_run32 : Option (Grid 12) := box30502_5_gram25_run32Rows.map Grid.ofRows
private theorem box30502_5_gram25_run32_eq : (box30502_5_gram25_run0.bind (run row30502Orientation.signs 24 0xb082b06182b0b68061808093908398b281b290b280b2b982b932b06182b0b6802180b1609230b3209086b295809398b2)) = box30502_5_gram25_run32 := by decide +kernel

private theorem box30502_5_gram25_run : box30502_5_gram21_right.bind (run row30502Orientation.signs 56 0xb082b06182b0b68061808093908398b281b290b280b2b982b932b06182b0b6802180b1609230b3209086b295809398b281b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b051b680b160b3209086b295b98392539072b93298327032b051b160b3205320) = box30502_5_gram25_run32 :=
  run_from_eq row30502Orientation.signs 32 24 0xb082b06182b0b68061808093908398b281b290b280b2b982b932b06182b0b6802180b1609230b3209086b295809398b281b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b051b680b160b3209086b295b98392539072b93298327032b051b160b3205320 box30502_5_gram25_run0_eq (box30502_5_gram25_run32_eq)

def box30502_5_gram25 : Tree 12 := .close 56 0xb082b06182b0b68061808093908398b281b290b280b2b982b932b06182b0b6802180b1609230b3209086b295809398b281b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b051b680b160b3209086b295b98392539072b93298327032b051b160b3205320
private theorem box30502_5_gram25_checked : box30502_5_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box30502_5_gram25_run (by decide +kernel)

def box30502_5_gram21 : Tree 12 := .split 9 0xb680b082b051b18281602160812060522150 2 3 (135871644451701) box30502_5_gram22 box30502_5_gram25
private theorem box30502_5_gram21_checked : box30502_5_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box30502_5_gram21_run box30502_5_gram21_left_eq box30502_5_gram21_right_eq box30502_5_gram22_checked box30502_5_gram25_checked

def box30502_5_gram19 : Tree 12 := .split 1 0x8130 0 5 (166732029938955) box30502_5_gram20 box30502_5_gram21
private theorem box30502_5_gram19_checked : box30502_5_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box30502_5_gram19_run box30502_5_gram19_left_eq box30502_5_gram19_right_eq box30502_5_gram20_checked box30502_5_gram21_checked

private def box30502_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_5_gram18_right.bind (run row30502Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30502_5_gram26_run0 : Option (Grid 12) := box30502_5_gram26_run0Rows.map Grid.ofRows
private theorem box30502_5_gram26_run0_eq : (box30502_5_gram18_right.bind (run row30502Orientation.signs 1 0x9832)) = box30502_5_gram26_run0 := by decide +kernel

private theorem box30502_5_gram26_run : box30502_5_gram18_right.bind (run row30502Orientation.signs 1 0x9832) = box30502_5_gram26_run0 :=
  box30502_5_gram26_run0_eq

def box30502_5_gram26 : Tree 12 := .close 1 0x9832
private theorem box30502_5_gram26_checked : box30502_5_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box30502_5_gram26_run (by decide +kernel)

def box30502_5_gram18 : Tree 12 := .split 0 0x0 2 3 (159249262494504) box30502_5_gram19 box30502_5_gram26
private theorem box30502_5_gram18_checked : box30502_5_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box30502_5_gram18_run box30502_5_gram18_left_eq box30502_5_gram18_right_eq box30502_5_gram19_checked box30502_5_gram26_checked

def box30502_5_gram16 : Tree 12 := .split 3 0x539298323120 0 5 (127459561297800) box30502_5_gram17 box30502_5_gram18
private theorem box30502_5_gram16_checked : box30502_5_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_5_gram16_run box30502_5_gram16_left_eq box30502_5_gram16_right_eq box30502_5_gram17_checked box30502_5_gram18_checked

def box30502_5_gram0 : Tree 12 := .split 6 0x76929276b682506181602160 2 3 (112494026408898) box30502_5_gram1 box30502_5_gram16
private theorem box30502_5_gram0_checked : box30502_5_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_5_start = true :=
  Tree.checkToFrom_split_eq box30502_5_gram0_run box30502_5_gram0_left_eq box30502_5_gram0_right_eq box30502_5_gram1_checked box30502_5_gram16_checked

def box30502_5 : CoherenceTree 12 := .box box30502_5_gram0

theorem box30502_5_checked : box30502_5.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30502_5_gram0)
    box30502_5_start_eq box30502_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
