module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box09.Bounds

/-! # Gram checks for row 30502 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30502_9_gram1_run : box30502_9_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_9_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_9_gram0_left

private def box30502_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram0_left 0 0 0 5 (130003205782059) false).map Grid.toRows)
private def box30502_9_gram1_left : Option (Grid 12) := box30502_9_gram1_leftRows.map Grid.ofRows
private theorem box30502_9_gram1_left_eq : splitChild? row30502Orientation.signs box30502_9_gram0_left 0 0 0 5 (130003205782059) false = box30502_9_gram1_left := by decide +kernel

private def box30502_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram0_left 0 0 0 5 (130003205782059) true).map Grid.toRows)
private def box30502_9_gram1_right : Option (Grid 12) := box30502_9_gram1_rightRows.map Grid.ofRows
private theorem box30502_9_gram1_right_eq : splitChild? row30502Orientation.signs box30502_9_gram0_left 0 0 0 5 (130003205782059) true = box30502_9_gram1_right := by decide +kernel

private theorem box30502_9_gram2_run : box30502_9_gram1_left.bind (run row30502Orientation.signs 0 0x0) = box30502_9_gram1_left :=
  run_from_zero row30502Orientation.signs 0 box30502_9_gram1_left

private def box30502_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram1_left 0 0 2 3 (68367291040059) false).map Grid.toRows)
private def box30502_9_gram2_left : Option (Grid 12) := box30502_9_gram2_leftRows.map Grid.ofRows
private theorem box30502_9_gram2_left_eq : splitChild? row30502Orientation.signs box30502_9_gram1_left 0 0 2 3 (68367291040059) false = box30502_9_gram2_left := by decide +kernel

private def box30502_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram1_left 0 0 2 3 (68367291040059) true).map Grid.toRows)
private def box30502_9_gram2_right : Option (Grid 12) := box30502_9_gram2_rightRows.map Grid.ofRows
private theorem box30502_9_gram2_right_eq : splitChild? row30502Orientation.signs box30502_9_gram1_left 0 0 2 3 (68367291040059) true = box30502_9_gram2_right := by decide +kernel

private def box30502_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram2_left.bind (run row30502Orientation.signs 5 0x70323270703232707032))).map Grid.toRows)
private def box30502_9_gram3_run0 : Option (Grid 12) := box30502_9_gram3_run0Rows.map Grid.ofRows
private theorem box30502_9_gram3_run0_eq : (box30502_9_gram2_left.bind (run row30502Orientation.signs 5 0x70323270703232707032)) = box30502_9_gram3_run0 := by decide +kernel

private theorem box30502_9_gram3_run : box30502_9_gram2_left.bind (run row30502Orientation.signs 5 0x70323270703232707032) = box30502_9_gram3_run0 :=
  box30502_9_gram3_run0_eq

def box30502_9_gram3 : Tree 12 := .close 5 0x70323270703232707032
private theorem box30502_9_gram3_checked : box30502_9_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram3_run (by decide +kernel)

private def box30502_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram2_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_9_gram4_run0 : Option (Grid 12) := box30502_9_gram4_run0Rows.map Grid.ofRows
private theorem box30502_9_gram4_run0_eq : (box30502_9_gram2_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_9_gram4_run0 := by decide +kernel

private theorem box30502_9_gram4_run : box30502_9_gram2_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_9_gram4_run0 :=
  box30502_9_gram4_run0_eq

private def box30502_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram4_run0 0 0 0 5 (91263687569168) false).map Grid.toRows)
private def box30502_9_gram4_left : Option (Grid 12) := box30502_9_gram4_leftRows.map Grid.ofRows
private theorem box30502_9_gram4_left_eq : splitChild? row30502Orientation.signs box30502_9_gram4_run0 0 0 0 5 (91263687569168) false = box30502_9_gram4_left := by decide +kernel

private def box30502_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram4_run0 0 0 0 5 (91263687569168) true).map Grid.toRows)
private def box30502_9_gram4_right : Option (Grid 12) := box30502_9_gram4_rightRows.map Grid.ofRows
private theorem box30502_9_gram4_right_eq : splitChild? row30502Orientation.signs box30502_9_gram4_run0 0 0 0 5 (91263687569168) true = box30502_9_gram4_right := by decide +kernel

private def box30502_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram4_left.bind (run row30502Orientation.signs 6 0x856085978765756260527650))).map Grid.toRows)
private def box30502_9_gram5_run0 : Option (Grid 12) := box30502_9_gram5_run0Rows.map Grid.ofRows
private theorem box30502_9_gram5_run0_eq : (box30502_9_gram4_left.bind (run row30502Orientation.signs 6 0x856085978765756260527650)) = box30502_9_gram5_run0 := by decide +kernel

private theorem box30502_9_gram5_run : box30502_9_gram4_left.bind (run row30502Orientation.signs 6 0x856085978765756260527650) = box30502_9_gram5_run0 :=
  box30502_9_gram5_run0_eq

def box30502_9_gram5 : Tree 12 := .close 6 0x856085978765756260527650
private theorem box30502_9_gram5_checked : box30502_9_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram5_run (by decide +kernel)

private def box30502_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram4_right.bind (run row30502Orientation.signs 6 0x803232808230806560528520))).map Grid.toRows)
private def box30502_9_gram6_run0 : Option (Grid 12) := box30502_9_gram6_run0Rows.map Grid.ofRows
private theorem box30502_9_gram6_run0_eq : (box30502_9_gram4_right.bind (run row30502Orientation.signs 6 0x803232808230806560528520)) = box30502_9_gram6_run0 := by decide +kernel

private theorem box30502_9_gram6_run : box30502_9_gram4_right.bind (run row30502Orientation.signs 6 0x803232808230806560528520) = box30502_9_gram6_run0 :=
  box30502_9_gram6_run0_eq

def box30502_9_gram6 : Tree 12 := .close 6 0x803232808230806560528520
private theorem box30502_9_gram6_checked : box30502_9_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box30502_9_gram6_run (by decide +kernel)

def box30502_9_gram4 : Tree 12 := .split 1 0x7032 0 5 (91263687569168) box30502_9_gram5 box30502_9_gram6
private theorem box30502_9_gram4_checked : box30502_9_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram4_run box30502_9_gram4_left_eq box30502_9_gram4_right_eq box30502_9_gram5_checked box30502_9_gram6_checked

def box30502_9_gram2 : Tree 12 := .split 0 0x0 2 3 (68367291040059) box30502_9_gram3 box30502_9_gram4
private theorem box30502_9_gram2_checked : box30502_9_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_9_gram2_run box30502_9_gram2_left_eq box30502_9_gram2_right_eq box30502_9_gram3_checked box30502_9_gram4_checked

private def box30502_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram1_right.bind (run row30502Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30502_9_gram7_run0 : Option (Grid 12) := box30502_9_gram7_run0Rows.map Grid.ofRows
private theorem box30502_9_gram7_run0_eq : (box30502_9_gram1_right.bind (run row30502Orientation.signs 1 0x8520)) = box30502_9_gram7_run0 := by decide +kernel

private theorem box30502_9_gram7_run : box30502_9_gram1_right.bind (run row30502Orientation.signs 1 0x8520) = box30502_9_gram7_run0 :=
  box30502_9_gram7_run0_eq

private def box30502_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram7_run0 0 0 2 3 (68367291040059) false).map Grid.toRows)
private def box30502_9_gram7_left : Option (Grid 12) := box30502_9_gram7_leftRows.map Grid.ofRows
private theorem box30502_9_gram7_left_eq : splitChild? row30502Orientation.signs box30502_9_gram7_run0 0 0 2 3 (68367291040059) false = box30502_9_gram7_left := by decide +kernel

private def box30502_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram7_run0 0 0 2 3 (68367291040059) true).map Grid.toRows)
private def box30502_9_gram7_right : Option (Grid 12) := box30502_9_gram7_rightRows.map Grid.ofRows
private theorem box30502_9_gram7_right_eq : splitChild? row30502Orientation.signs box30502_9_gram7_run0 0 0 2 3 (68367291040059) true = box30502_9_gram7_right := by decide +kernel

private def box30502_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram7_left.bind (run row30502Orientation.signs 5 0x70323270703232707032))).map Grid.toRows)
private def box30502_9_gram8_run0 : Option (Grid 12) := box30502_9_gram8_run0Rows.map Grid.ofRows
private theorem box30502_9_gram8_run0_eq : (box30502_9_gram7_left.bind (run row30502Orientation.signs 5 0x70323270703232707032)) = box30502_9_gram8_run0 := by decide +kernel

private theorem box30502_9_gram8_run : box30502_9_gram7_left.bind (run row30502Orientation.signs 5 0x70323270703232707032) = box30502_9_gram8_run0 :=
  box30502_9_gram8_run0_eq

def box30502_9_gram8 : Tree 12 := .close 5 0x70323270703232707032
private theorem box30502_9_gram8_checked : box30502_9_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram8_run (by decide +kernel)

private def box30502_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram7_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_9_gram9_run0 : Option (Grid 12) := box30502_9_gram9_run0Rows.map Grid.ofRows
private theorem box30502_9_gram9_run0_eq : (box30502_9_gram7_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_9_gram9_run0 := by decide +kernel

private theorem box30502_9_gram9_run : box30502_9_gram7_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_9_gram9_run0 :=
  box30502_9_gram9_run0_eq

private def box30502_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram9_run0 0 0 0 5 (168742723994950) false).map Grid.toRows)
private def box30502_9_gram9_left : Option (Grid 12) := box30502_9_gram9_leftRows.map Grid.ofRows
private theorem box30502_9_gram9_left_eq : splitChild? row30502Orientation.signs box30502_9_gram9_run0 0 0 0 5 (168742723994950) false = box30502_9_gram9_left := by decide +kernel

private def box30502_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram9_run0 0 0 0 5 (168742723994950) true).map Grid.toRows)
private def box30502_9_gram9_right : Option (Grid 12) := box30502_9_gram9_rightRows.map Grid.ofRows
private theorem box30502_9_gram9_right_eq : splitChild? row30502Orientation.signs box30502_9_gram9_run0 0 0 0 5 (168742723994950) true = box30502_9_gram9_right := by decide +kernel

private def box30502_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram9_left.bind (run row30502Orientation.signs 26 0xb3828230b32032b8b265b682b082b6808230b32032b880b282b0b280b320b051b160b082b051b160b086b065b68585606052b051))).map Grid.toRows)
private def box30502_9_gram10_run0 : Option (Grid 12) := box30502_9_gram10_run0Rows.map Grid.ofRows
private theorem box30502_9_gram10_run0_eq : (box30502_9_gram9_left.bind (run row30502Orientation.signs 26 0xb3828230b32032b8b265b682b082b6808230b32032b880b282b0b280b320b051b160b082b051b160b086b065b68585606052b051)) = box30502_9_gram10_run0 := by decide +kernel

private theorem box30502_9_gram10_run : box30502_9_gram9_left.bind (run row30502Orientation.signs 26 0xb3828230b32032b8b265b682b082b6808230b32032b880b282b0b280b320b051b160b082b051b160b086b065b68585606052b051) = box30502_9_gram10_run0 :=
  box30502_9_gram10_run0_eq

def box30502_9_gram10 : Tree 12 := .close 26 0xb3828230b32032b8b265b682b082b6808230b32032b880b282b0b280b320b051b160b082b051b160b086b065b68585606052b051
private theorem box30502_9_gram10_checked : box30502_9_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram10_run (by decide +kernel)

private def box30502_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150))).map Grid.toRows)
private def box30502_9_gram11_run0 : Option (Grid 12) := box30502_9_gram11_run0Rows.map Grid.ofRows
private theorem box30502_9_gram11_run0_eq : (box30502_9_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150)) = box30502_9_gram11_run0 := by decide +kernel

private theorem box30502_9_gram11_run : box30502_9_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150) = box30502_9_gram11_run0 :=
  box30502_9_gram11_run0_eq

private def box30502_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram11_run0 0 0 2 3 (90892233129131) false).map Grid.toRows)
private def box30502_9_gram11_left : Option (Grid 12) := box30502_9_gram11_leftRows.map Grid.ofRows
private theorem box30502_9_gram11_left_eq : splitChild? row30502Orientation.signs box30502_9_gram11_run0 0 0 2 3 (90892233129131) false = box30502_9_gram11_left := by decide +kernel

private def box30502_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram11_run0 0 0 2 3 (90892233129131) true).map Grid.toRows)
private def box30502_9_gram11_right : Option (Grid 12) := box30502_9_gram11_rightRows.map Grid.ofRows
private theorem box30502_9_gram11_right_eq : splitChild? row30502Orientation.signs box30502_9_gram11_run0 0 0 2 3 (90892233129131) true = box30502_9_gram11_right := by decide +kernel

private def box30502_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120))).map Grid.toRows)
private def box30502_9_gram12_run0 : Option (Grid 12) := box30502_9_gram12_run0Rows.map Grid.ofRows
private theorem box30502_9_gram12_run0_eq : (box30502_9_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120)) = box30502_9_gram12_run0 := by decide +kernel

private theorem box30502_9_gram12_run : box30502_9_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120) = box30502_9_gram12_run0 :=
  box30502_9_gram12_run0_eq

private def box30502_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram12_run0 0 0 0 5 (188112483101395) false).map Grid.toRows)
private def box30502_9_gram12_left : Option (Grid 12) := box30502_9_gram12_leftRows.map Grid.ofRows
private theorem box30502_9_gram12_left_eq : splitChild? row30502Orientation.signs box30502_9_gram12_run0 0 0 0 5 (188112483101395) false = box30502_9_gram12_left := by decide +kernel

private def box30502_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram12_run0 0 0 0 5 (188112483101395) true).map Grid.toRows)
private def box30502_9_gram12_right : Option (Grid 12) := box30502_9_gram12_rightRows.map Grid.ofRows
private theorem box30502_9_gram12_right_eq : splitChild? row30502Orientation.signs box30502_9_gram12_run0 0 0 0 5 (188112483101395) true = box30502_9_gram12_right := by decide +kernel

private def box30502_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram12_left.bind (run row30502Orientation.signs 32 0xb32032b8b283b083807380b2b3828732b05132b0b160b230b32032b887b382b3b382b032b05132b0b680b160b730b230b32082b3b382b032b051b160b230b382b082b051b680b160b320b265b051b621b680b182b05181b2b182b08261528160216061508120b0658152605221508520))).map Grid.toRows)
private def box30502_9_gram13_run0 : Option (Grid 12) := box30502_9_gram13_run0Rows.map Grid.ofRows
private theorem box30502_9_gram13_run0_eq : (box30502_9_gram12_left.bind (run row30502Orientation.signs 32 0xb32032b8b283b083807380b2b3828732b05132b0b160b230b32032b887b382b3b382b032b05132b0b680b160b730b230b32082b3b382b032b051b160b230b382b082b051b680b160b320b265b051b621b680b182b05181b2b182b08261528160216061508120b0658152605221508520)) = box30502_9_gram13_run0 := by decide +kernel

private def box30502_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram13_run0.bind (run row30502Orientation.signs 24 0xb32032b8b283b083807380b2b3828732b05132b0b160b230b32032b887b382b3b382b032b05132b0b680b160b730b230))).map Grid.toRows)
private def box30502_9_gram13_run32 : Option (Grid 12) := box30502_9_gram13_run32Rows.map Grid.ofRows
private theorem box30502_9_gram13_run32_eq : (box30502_9_gram13_run0.bind (run row30502Orientation.signs 24 0xb32032b8b283b083807380b2b3828732b05132b0b160b230b32032b887b382b3b382b032b05132b0b680b160b730b230)) = box30502_9_gram13_run32 := by decide +kernel

private theorem box30502_9_gram13_run : box30502_9_gram12_left.bind (run row30502Orientation.signs 56 0xb32032b8b283b083807380b2b3828732b05132b0b160b230b32032b887b382b3b382b032b05132b0b680b160b730b230b32082b3b382b032b051b160b230b382b082b051b680b160b320b265b051b621b680b182b05181b2b182b08261528160216061508120b0658152605221508520) = box30502_9_gram13_run32 :=
  run_from_eq row30502Orientation.signs 32 24 0xb32032b8b283b083807380b2b3828732b05132b0b160b230b32032b887b382b3b382b032b05132b0b680b160b730b230b32082b3b382b032b051b160b230b382b082b051b680b160b320b265b051b621b680b182b05181b2b182b08261528160216061508120b0658152605221508520 box30502_9_gram13_run0_eq (box30502_9_gram13_run32_eq)

def box30502_9_gram13 : Tree 12 := .close 56 0xb32032b8b283b083807380b2b3828732b05132b0b160b230b32032b887b382b3b382b032b05132b0b680b160b730b230b32082b3b382b032b051b160b230b382b082b051b680b160b320b265b051b621b680b182b05181b2b182b08261528160216061508120b0658152605221508520
private theorem box30502_9_gram13_checked : box30502_9_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram13_run (by decide +kernel)

private def box30502_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram12_right.bind (run row30502Orientation.signs 22 0xb265b051b621b680b182b051617581b2b1828160716021607620812081939863b0826352b052605221505320))).map Grid.toRows)
private def box30502_9_gram14_run0 : Option (Grid 12) := box30502_9_gram14_run0Rows.map Grid.ofRows
private theorem box30502_9_gram14_run0_eq : (box30502_9_gram12_right.bind (run row30502Orientation.signs 22 0xb265b051b621b680b182b051617581b2b1828160716021607620812081939863b0826352b052605221505320)) = box30502_9_gram14_run0 := by decide +kernel

private theorem box30502_9_gram14_run : box30502_9_gram12_right.bind (run row30502Orientation.signs 22 0xb265b051b621b680b182b051617581b2b1828160716021607620812081939863b0826352b052605221505320) = box30502_9_gram14_run0 :=
  box30502_9_gram14_run0_eq

private def box30502_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram14_run0 0 0 2 3 (79629762084595) false).map Grid.toRows)
private def box30502_9_gram14_left : Option (Grid 12) := box30502_9_gram14_leftRows.map Grid.ofRows
private theorem box30502_9_gram14_left_eq : splitChild? row30502Orientation.signs box30502_9_gram14_run0 0 0 2 3 (79629762084595) false = box30502_9_gram14_left := by decide +kernel

private def box30502_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram14_run0 0 0 2 3 (79629762084595) true).map Grid.toRows)
private def box30502_9_gram14_right : Option (Grid 12) := box30502_9_gram14_rightRows.map Grid.ofRows
private theorem box30502_9_gram14_right_eq : splitChild? row30502Orientation.signs box30502_9_gram14_run0 0 0 2 3 (79629762084595) true = box30502_9_gram14_right := by decide +kernel

private def box30502_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram14_left.bind (run row30502Orientation.signs 32 0xa57171a5a175a194a5b39176a975a375a5b39753b3209576a176a6b5a375a5b39753a653b382b051b160b320a3b795766175b265b732b032b751b68071607620a59780739753b253b153b3828732753270328761b32053203120))).map Grid.toRows)
private def box30502_9_gram15_run0 : Option (Grid 12) := box30502_9_gram15_run0Rows.map Grid.ofRows
private theorem box30502_9_gram15_run0_eq : (box30502_9_gram14_left.bind (run row30502Orientation.signs 32 0xa57171a5a175a194a5b39176a975a375a5b39753b3209576a176a6b5a375a5b39753a653b382b051b160b320a3b795766175b265b732b032b751b68071607620a59780739753b253b153b3828732753270328761b32053203120)) = box30502_9_gram15_run0 := by decide +kernel

private def box30502_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram15_run0.bind (run row30502Orientation.signs 13 0xa57171a5a175a194a5b39176a975a375a5b39753b3209576a176))).map Grid.toRows)
private def box30502_9_gram15_run32 : Option (Grid 12) := box30502_9_gram15_run32Rows.map Grid.ofRows
private theorem box30502_9_gram15_run32_eq : (box30502_9_gram15_run0.bind (run row30502Orientation.signs 13 0xa57171a5a175a194a5b39176a975a375a5b39753b3209576a176)) = box30502_9_gram15_run32 := by decide +kernel

private theorem box30502_9_gram15_run : box30502_9_gram14_left.bind (run row30502Orientation.signs 45 0xa57171a5a175a194a5b39176a975a375a5b39753b3209576a176a6b5a375a5b39753a653b382b051b160b320a3b795766175b265b732b032b751b68071607620a59780739753b253b153b3828732753270328761b32053203120) = box30502_9_gram15_run32 :=
  run_from_eq row30502Orientation.signs 32 13 0xa57171a5a175a194a5b39176a975a375a5b39753b3209576a176a6b5a375a5b39753a653b382b051b160b320a3b795766175b265b732b032b751b68071607620a59780739753b253b153b3828732753270328761b32053203120 box30502_9_gram15_run0_eq (box30502_9_gram15_run32_eq)

def box30502_9_gram15 : Tree 12 := .close 45 0xa57171a5a175a194a5b39176a975a375a5b39753b3209576a176a6b5a375a5b39753a653b382b051b160b320a3b795766175b265b732b032b751b68071607620a59780739753b253b153b3828732753270328761b32053203120
private theorem box30502_9_gram15_checked : box30502_9_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram15_run (by decide +kernel)

private def box30502_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram14_right.bind (run row30502Orientation.signs 32 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2b382b732547182b0b680b160b620b32074baa375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b2658073b382b732b0328761b061b621b680b1607160b3206175b265807381b2b382b182b0328761b051b621b680816071607620a597b26580739753b15381b2b382b1826352873270328761b680b32053203120))).map Grid.toRows)
private def box30502_9_gram16_run0 : Option (Grid 12) := box30502_9_gram16_run0Rows.map Grid.ofRows
private theorem box30502_9_gram16_run0_eq : (box30502_9_gram14_right.bind (run row30502Orientation.signs 32 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2b382b732547182b0b680b160b620b32074baa375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b2658073b382b732b0328761b061b621b680b1607160b3206175b265807381b2b382b182b0328761b051b621b680816071607620a597b26580739753b15381b2b382b1826352873270328761b680b32053203120)) = box30502_9_gram16_run0 := by decide +kernel

private def box30502_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram16_run0.bind (run row30502Orientation.signs 32 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2b382b732547182b0b680b160b620b32074baa375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b2658073b382b732b0328761b061b621b680b160))).map Grid.toRows)
private def box30502_9_gram16_run32 : Option (Grid 12) := box30502_9_gram16_run32Rows.map Grid.ofRows
private theorem box30502_9_gram16_run32_eq : (box30502_9_gram16_run0.bind (run row30502Orientation.signs 32 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2b382b732547182b0b680b160b620b32074baa375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b2658073b382b732b0328761b061b621b680b160)) = box30502_9_gram16_run32 := by decide +kernel

private def box30502_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram16_run32.bind (run row30502Orientation.signs 25 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2))).map Grid.toRows)
private def box30502_9_gram16_run64 : Option (Grid 12) := box30502_9_gram16_run64Rows.map Grid.ofRows
private theorem box30502_9_gram16_run64_eq : (box30502_9_gram16_run32.bind (run row30502Orientation.signs 25 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2)) = box30502_9_gram16_run64 := by decide +kernel

private theorem box30502_9_gram16_run : box30502_9_gram14_right.bind (run row30502Orientation.signs 89 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2b382b732547182b0b680b160b620b32074baa375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b2658073b382b732b0328761b061b621b680b1607160b3206175b265807381b2b382b182b0328761b051b621b680816071607620a597b26580739753b15381b2b382b1826352873270328761b680b32053203120) = box30502_9_gram16_run64 :=
  run_from_eq row30502Orientation.signs 32 57 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2b382b732547182b0b680b160b620b32074baa375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b2658073b382b732b0328761b061b621b680b1607160b3206175b265807381b2b382b182b0328761b051b621b680816071607620a597b26580739753b15381b2b382b1826352873270328761b680b32053203120 box30502_9_gram16_run0_eq (run_from_eq row30502Orientation.signs 32 25 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2b382b732547182b0b680b160b620b32074baa375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b2658073b382b732b0328761b061b621b680b160 box30502_9_gram16_run32_eq (box30502_9_gram16_run64_eq))

def box30502_9_gram16 : Tree 12 := .close 89 0x3196318661757194619491749783986381b2873264717461716063b86497918661b574a57495b26587b3a5b382b3986381b2b382b732547182b0b680b160b620b32074baa375b265a5b3b03254b1b061b451b621b680b160b720b320a3b7b2658073b382b732b0328761b061b621b680b1607160b3206175b265807381b2b382b182b0328761b051b621b680816071607620a597b26580739753b15381b2b382b1826352873270328761b680b32053203120
private theorem box30502_9_gram16_checked : box30502_9_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30502_9_gram16_run (by decide +kernel)

def box30502_9_gram14 : Tree 12 := .split 22 0xb265b051b621b680b182b051617581b2b1828160716021607620812081939863b0826352b052605221505320 2 3 (79629762084595) box30502_9_gram15 box30502_9_gram16
private theorem box30502_9_gram14_checked : box30502_9_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram14_run box30502_9_gram14_left_eq box30502_9_gram14_right_eq box30502_9_gram15_checked box30502_9_gram16_checked

def box30502_9_gram12 : Tree 12 := .split 5 0x91757160762070323120 0 5 (188112483101395) box30502_9_gram13 box30502_9_gram14
private theorem box30502_9_gram12_checked : box30502_9_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box30502_9_gram12_run box30502_9_gram12_left_eq box30502_9_gram12_right_eq box30502_9_gram13_checked box30502_9_gram14_checked

private def box30502_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram11_right.bind (run row30502Orientation.signs 11 0x81b2b182b082b05181b5b18281608120819398323120))).map Grid.toRows)
private def box30502_9_gram17_run0 : Option (Grid 12) := box30502_9_gram17_run0Rows.map Grid.ofRows
private theorem box30502_9_gram17_run0_eq : (box30502_9_gram11_right.bind (run row30502Orientation.signs 11 0x81b2b182b082b05181b5b18281608120819398323120)) = box30502_9_gram17_run0 := by decide +kernel

private theorem box30502_9_gram17_run : box30502_9_gram11_right.bind (run row30502Orientation.signs 11 0x81b2b182b082b05181b5b18281608120819398323120) = box30502_9_gram17_run0 :=
  box30502_9_gram17_run0_eq

private def box30502_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram17_run0 0 0 0 5 (188112483101395) false).map Grid.toRows)
private def box30502_9_gram17_left : Option (Grid 12) := box30502_9_gram17_leftRows.map Grid.ofRows
private theorem box30502_9_gram17_left_eq : splitChild? row30502Orientation.signs box30502_9_gram17_run0 0 0 0 5 (188112483101395) false = box30502_9_gram17_left := by decide +kernel

private def box30502_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram17_run0 0 0 0 5 (188112483101395) true).map Grid.toRows)
private def box30502_9_gram17_right : Option (Grid 12) := box30502_9_gram17_rightRows.map Grid.ofRows
private theorem box30502_9_gram17_right_eq : splitChild? row30502Orientation.signs box30502_9_gram17_run0 0 0 0 5 (188112483101395) true = box30502_9_gram17_right := by decide +kernel

private def box30502_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram17_left.bind (run row30502Orientation.signs 32 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680b160b32032b8b386b26580939063b0829052b051b680b160b320632063b832b8b3869086b26598639253b051b621b680b160b320532063b832b8b265b082b051b621b680b160b32032b8b386b265b082b051b621b680b160b32063b8b265b082b051b621b680b160b320b2656152b051b621b68021606320b1826052b0512150))).map Grid.toRows)
private def box30502_9_gram18_run0 : Option (Grid 12) := box30502_9_gram18_run0Rows.map Grid.ofRows
private theorem box30502_9_gram18_run0_eq : (box30502_9_gram17_left.bind (run row30502Orientation.signs 32 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680b160b32032b8b386b26580939063b0829052b051b680b160b320632063b832b8b3869086b26598639253b051b621b680b160b320532063b832b8b265b082b051b621b680b160b32032b8b386b265b082b051b621b680b160b32063b8b265b082b051b621b680b160b320b2656152b051b621b68021606320b1826052b0512150)) = box30502_9_gram18_run0 := by decide +kernel

private def box30502_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram18_run0.bind (run row30502Orientation.signs 32 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680b160b32032b8b386b26580939063b0829052b051b680b160b320632063b832b8b3869086b26598639253b051b621b680b160b320532063b832b8b265b082b051))).map Grid.toRows)
private def box30502_9_gram18_run32 : Option (Grid 12) := box30502_9_gram18_run32Rows.map Grid.ofRows
private theorem box30502_9_gram18_run32_eq : (box30502_9_gram18_run0.bind (run row30502Orientation.signs 32 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680b160b32032b8b386b26580939063b0829052b051b680b160b320632063b832b8b3869086b26598639253b051b621b680b160b320532063b832b8b265b082b051)) = box30502_9_gram18_run32 := by decide +kernel

private def box30502_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram18_run32.bind (run row30502Orientation.signs 12 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680))).map Grid.toRows)
private def box30502_9_gram18_run64 : Option (Grid 12) := box30502_9_gram18_run64Rows.map Grid.ofRows
private theorem box30502_9_gram18_run64_eq : (box30502_9_gram18_run32.bind (run row30502Orientation.signs 12 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680)) = box30502_9_gram18_run64 := by decide +kernel

private theorem box30502_9_gram18_run : box30502_9_gram17_left.bind (run row30502Orientation.signs 76 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680b160b32032b8b386b26580939063b0829052b051b680b160b320632063b832b8b3869086b26598639253b051b621b680b160b320532063b832b8b265b082b051b621b680b160b32032b8b386b265b082b051b621b680b160b32063b8b265b082b051b621b680b160b320b2656152b051b621b68021606320b1826052b0512150) = box30502_9_gram18_run64 :=
  run_from_eq row30502Orientation.signs 32 44 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680b160b32032b8b386b26580939063b0829052b051b680b160b320632063b832b8b3869086b26598639253b051b621b680b160b320532063b832b8b265b082b051b621b680b160b32032b8b386b265b082b051b621b680b160b32063b8b265b082b051b621b680b160b320b2656152b051b621b68021606320b1826052b0512150 box30502_9_gram18_run0_eq (run_from_eq row30502Orientation.signs 32 12 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680b160b32032b8b386b26580939063b0829052b051b680b160b320632063b832b8b3869086b26598639253b051b621b680b160b320532063b832b8b265b082b051 box30502_9_gram18_run32_eq (box30502_9_gram18_run64_eq))

def box30502_9_gram18 : Tree 12 := .close 76 0xb38232b0b32032b882b3b283b08380b2b382b06182b0b680b160b32032b8b386b26580939063b0829052b051b680b160b320632063b832b8b3869086b26598639253b051b621b680b160b320532063b832b8b265b082b051b621b680b160b32032b8b386b265b082b051b621b680b160b32063b8b265b082b051b621b680b160b320b2656152b051b621b68021606320b1826052b0512150
private theorem box30502_9_gram18_checked : box30502_9_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram18_run (by decide +kernel)

private def box30502_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram17_right.bind (run row30502Orientation.signs 21 0xb26581b2b182b051b680816061b5b265b182b051b621b68081b2b182b0518160216081b2b18260522150))).map Grid.toRows)
private def box30502_9_gram19_run0 : Option (Grid 12) := box30502_9_gram19_run0Rows.map Grid.ofRows
private theorem box30502_9_gram19_run0_eq : (box30502_9_gram17_right.bind (run row30502Orientation.signs 21 0xb26581b2b182b051b680816061b5b265b182b051b621b68081b2b182b0518160216081b2b18260522150)) = box30502_9_gram19_run0 := by decide +kernel

private theorem box30502_9_gram19_run : box30502_9_gram17_right.bind (run row30502Orientation.signs 21 0xb26581b2b182b051b680816061b5b265b182b051b621b68081b2b182b0518160216081b2b18260522150) = box30502_9_gram19_run0 :=
  box30502_9_gram19_run0_eq

private def box30502_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram19_run0 0 0 2 3 (102154704173667) false).map Grid.toRows)
private def box30502_9_gram19_left : Option (Grid 12) := box30502_9_gram19_leftRows.map Grid.ofRows
private theorem box30502_9_gram19_left_eq : splitChild? row30502Orientation.signs box30502_9_gram19_run0 0 0 2 3 (102154704173667) false = box30502_9_gram19_left := by decide +kernel

private def box30502_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram19_run0 0 0 2 3 (102154704173667) true).map Grid.toRows)
private def box30502_9_gram19_right : Option (Grid 12) := box30502_9_gram19_rightRows.map Grid.ofRows
private theorem box30502_9_gram19_right_eq : splitChild? row30502Orientation.signs box30502_9_gram19_run0 0 0 2 3 (102154704173667) true = box30502_9_gram19_right := by decide +kernel

private def box30502_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram19_left.bind (run row30502Orientation.signs 32 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160b620b32074baa3b7a17661b58073a65381b2b382b7328732b03254b1b061b451b62182b0b680b160b620b32061b5b2658073b382b182b0828761b061b621b6806180816071606175b2658073b15381b2b382b18287328761b051b621b68071607620a697b38661b5b265975381b2b182635275327032b051b621b68053203120))).map Grid.toRows)
private def box30502_9_gram20_run0 : Option (Grid 12) := box30502_9_gram20_run0Rows.map Grid.ofRows
private theorem box30502_9_gram20_run0_eq : (box30502_9_gram19_left.bind (run row30502Orientation.signs 32 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160b620b32074baa3b7a17661b58073a65381b2b382b7328732b03254b1b061b451b62182b0b680b160b620b32061b5b2658073b382b182b0828761b061b621b6806180816071606175b2658073b15381b2b382b18287328761b051b621b68071607620a697b38661b5b265975381b2b182635275327032b051b621b68053203120)) = box30502_9_gram20_run0 := by decide +kernel

private def box30502_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram20_run0.bind (run row30502Orientation.signs 32 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160b620b32074baa3b7a17661b58073a65381b2b382b7328732b03254b1b061b451b62182b0b680b160b620b32061b5b2658073b382b182b0828761b061b621b680))).map Grid.toRows)
private def box30502_9_gram20_run32 : Option (Grid 12) := box30502_9_gram20_run32Rows.map Grid.ofRows
private theorem box30502_9_gram20_run32_eq : (box30502_9_gram20_run0.bind (run row30502Orientation.signs 32 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160b620b32074baa3b7a17661b58073a65381b2b382b7328732b03254b1b061b451b62182b0b680b160b620b32061b5b2658073b382b182b0828761b061b621b680)) = box30502_9_gram20_run32 := by decide +kernel

private def box30502_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram20_run32.bind (run row30502Orientation.signs 18 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160))).map Grid.toRows)
private def box30502_9_gram20_run64 : Option (Grid 12) := box30502_9_gram20_run64Rows.map Grid.ofRows
private theorem box30502_9_gram20_run64_eq : (box30502_9_gram20_run32.bind (run row30502Orientation.signs 18 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160)) = box30502_9_gram20_run64 := by decide +kernel

private theorem box30502_9_gram20_run : box30502_9_gram19_left.bind (run row30502Orientation.signs 82 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160b620b32074baa3b7a17661b58073a65381b2b382b7328732b03254b1b061b451b62182b0b680b160b620b32061b5b2658073b382b182b0828761b061b621b6806180816071606175b2658073b15381b2b382b18287328761b051b621b68071607620a697b38661b5b265975381b2b182635275327032b051b621b68053203120) = box30502_9_gram20_run64 :=
  run_from_eq row30502Orientation.signs 32 50 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160b620b32074baa3b7a17661b58073a65381b2b382b7328732b03254b1b061b451b62182b0b680b160b620b32061b5b2658073b382b182b0828761b061b621b6806180816071606175b2658073b15381b2b382b18287328761b051b621b68071607620a697b38661b5b265975381b2b182635275327032b051b621b68053203120 box30502_9_gram20_run0_eq (run_from_eq row30502Orientation.signs 32 18 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160b620b32074baa3b7a17661b58073a65381b2b382b7328732b03254b1b061b451b62182b0b680b160b620b32061b5b2658073b382b182b0828761b061b621b680 box30502_9_gram20_run32_eq (box30502_9_gram20_run64_eq))

def box30502_9_gram20 : Tree 12 := .close 82 0xb720b7a9b9a7b265a954a5b3b9839863b382b062a5b15471b06182b0b6806180b1607160b620b32074baa3b7a17661b58073a65381b2b382b7328732b03254b1b061b451b62182b0b680b160b620b32061b5b2658073b382b182b0828761b061b621b6806180816071606175b2658073b15381b2b382b18287328761b051b621b68071607620a697b38661b5b265975381b2b182635275327032b051b621b68053203120
private theorem box30502_9_gram20_checked : box30502_9_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram20_run (by decide +kernel)

private def box30502_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram19_right.bind (run row30502Orientation.signs 32 0xb680b610807360b2b0628732b06182b0b6806180b160b2658073b082b061b68061808720807381b287328761b05161b5b265b182b680816080738761716076207032))).map Grid.toRows)
private def box30502_9_gram21_run0 : Option (Grid 12) := box30502_9_gram21_run0Rows.map Grid.ofRows
private theorem box30502_9_gram21_run0_eq : (box30502_9_gram19_right.bind (run row30502Orientation.signs 32 0xb680b610807360b2b0628732b06182b0b6806180b160b2658073b082b061b68061808720807381b287328761b05161b5b265b182b680816080738761716076207032)) = box30502_9_gram21_run0 := by decide +kernel

private def box30502_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram21_run0.bind (run row30502Orientation.signs 1 0xb680))).map Grid.toRows)
private def box30502_9_gram21_run32 : Option (Grid 12) := box30502_9_gram21_run32Rows.map Grid.ofRows
private theorem box30502_9_gram21_run32_eq : (box30502_9_gram21_run0.bind (run row30502Orientation.signs 1 0xb680)) = box30502_9_gram21_run32 := by decide +kernel

private theorem box30502_9_gram21_run : box30502_9_gram19_right.bind (run row30502Orientation.signs 33 0xb680b610807360b2b0628732b06182b0b6806180b160b2658073b082b061b68061808720807381b287328761b05161b5b265b182b680816080738761716076207032) = box30502_9_gram21_run32 :=
  run_from_eq row30502Orientation.signs 32 1 0xb680b610807360b2b0628732b06182b0b6806180b160b2658073b082b061b68061808720807381b287328761b05161b5b265b182b680816080738761716076207032 box30502_9_gram21_run0_eq (box30502_9_gram21_run32_eq)

def box30502_9_gram21 : Tree 12 := .close 33 0xb680b610807360b2b0628732b06182b0b6806180b160b2658073b082b061b68061808720807381b287328761b05161b5b265b182b680816080738761716076207032
private theorem box30502_9_gram21_checked : box30502_9_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box30502_9_gram21_run (by decide +kernel)

def box30502_9_gram19 : Tree 12 := .split 21 0xb26581b2b182b051b680816061b5b265b182b051b621b68081b2b182b0518160216081b2b18260522150 2 3 (102154704173667) box30502_9_gram20 box30502_9_gram21
private theorem box30502_9_gram19_checked : box30502_9_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram19_run box30502_9_gram19_left_eq box30502_9_gram19_right_eq box30502_9_gram20_checked box30502_9_gram21_checked

def box30502_9_gram17 : Tree 12 := .split 11 0x81b2b182b082b05181b5b18281608120819398323120 0 5 (188112483101395) box30502_9_gram18 box30502_9_gram19
private theorem box30502_9_gram17_checked : box30502_9_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram17_run box30502_9_gram17_left_eq box30502_9_gram17_right_eq box30502_9_gram18_checked box30502_9_gram19_checked

def box30502_9_gram11 : Tree 12 := .split 5 0x91757120216060522150 2 3 (90892233129131) box30502_9_gram12 box30502_9_gram17
private theorem box30502_9_gram11_checked : box30502_9_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram11_run box30502_9_gram11_left_eq box30502_9_gram11_right_eq box30502_9_gram12_checked box30502_9_gram17_checked

def box30502_9_gram9 : Tree 12 := .split 1 0x7032 0 5 (168742723994950) box30502_9_gram10 box30502_9_gram11
private theorem box30502_9_gram9_checked : box30502_9_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram9_run box30502_9_gram9_left_eq box30502_9_gram9_right_eq box30502_9_gram10_checked box30502_9_gram11_checked

def box30502_9_gram7 : Tree 12 := .split 1 0x8520 2 3 (68367291040059) box30502_9_gram8 box30502_9_gram9
private theorem box30502_9_gram7_checked : box30502_9_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram7_run box30502_9_gram7_left_eq box30502_9_gram7_right_eq box30502_9_gram8_checked box30502_9_gram9_checked

def box30502_9_gram1 : Tree 12 := .split 0 0x0 0 5 (130003205782059) box30502_9_gram2 box30502_9_gram7
theorem box30502_9_gram1_checked : box30502_9_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_9_gram1_run box30502_9_gram1_left_eq box30502_9_gram1_right_eq box30502_9_gram2_checked box30502_9_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
