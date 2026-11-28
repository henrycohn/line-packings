module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box08.Bounds

/-! # Gram checks for row 30502 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30502_8_gram1_run : box30502_8_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_8_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_8_gram0_left

private def box30502_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram0_left 0 0 0 5 (129366020148848) false).map Grid.toRows)
private def box30502_8_gram1_left : Option (Grid 12) := box30502_8_gram1_leftRows.map Grid.ofRows
private theorem box30502_8_gram1_left_eq : splitChild? row30502Orientation.signs box30502_8_gram0_left 0 0 0 5 (129366020148848) false = box30502_8_gram1_left := by decide +kernel

private def box30502_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram0_left 0 0 0 5 (129366020148848) true).map Grid.toRows)
private def box30502_8_gram1_right : Option (Grid 12) := box30502_8_gram1_rightRows.map Grid.ofRows
private theorem box30502_8_gram1_right_eq : splitChild? row30502Orientation.signs box30502_8_gram0_left 0 0 0 5 (129366020148848) true = box30502_8_gram1_right := by decide +kernel

private def box30502_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram1_left.bind (run row30502Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30502_8_gram2_run0 : Option (Grid 12) := box30502_8_gram2_run0Rows.map Grid.ofRows
private theorem box30502_8_gram2_run0_eq : (box30502_8_gram1_left.bind (run row30502Orientation.signs 1 0x2150)) = box30502_8_gram2_run0 := by decide +kernel

private theorem box30502_8_gram2_run : box30502_8_gram1_left.bind (run row30502Orientation.signs 1 0x2150) = box30502_8_gram2_run0 :=
  box30502_8_gram2_run0_eq

private def box30502_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram2_run0 0 0 2 3 (67768221606021) false).map Grid.toRows)
private def box30502_8_gram2_left : Option (Grid 12) := box30502_8_gram2_leftRows.map Grid.ofRows
private theorem box30502_8_gram2_left_eq : splitChild? row30502Orientation.signs box30502_8_gram2_run0 0 0 2 3 (67768221606021) false = box30502_8_gram2_left := by decide +kernel

private def box30502_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram2_run0 0 0 2 3 (67768221606021) true).map Grid.toRows)
private def box30502_8_gram2_right : Option (Grid 12) := box30502_8_gram2_rightRows.map Grid.ofRows
private theorem box30502_8_gram2_right_eq : splitChild? row30502Orientation.signs box30502_8_gram2_run0 0 0 2 3 (67768221606021) true = box30502_8_gram2_right := by decide +kernel

private def box30502_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram2_left.bind (run row30502Orientation.signs 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320))).map Grid.toRows)
private def box30502_8_gram3_run0 : Option (Grid 12) := box30502_8_gram3_run0Rows.map Grid.ofRows
private theorem box30502_8_gram3_run0_eq : (box30502_8_gram2_left.bind (run row30502Orientation.signs 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320)) = box30502_8_gram3_run0 := by decide +kernel

private theorem box30502_8_gram3_run : box30502_8_gram2_left.bind (run row30502Orientation.signs 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320) = box30502_8_gram3_run0 :=
  box30502_8_gram3_run0_eq

def box30502_8_gram3 : Tree 12 := .close 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320
private theorem box30502_8_gram3_checked : box30502_8_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram3_run (by decide +kernel)

private def box30502_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram2_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_8_gram4_run0 : Option (Grid 12) := box30502_8_gram4_run0Rows.map Grid.ofRows
private theorem box30502_8_gram4_run0_eq : (box30502_8_gram2_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_8_gram4_run0 := by decide +kernel

private theorem box30502_8_gram4_run : box30502_8_gram2_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_8_gram4_run0 :=
  box30502_8_gram4_run0_eq

private def box30502_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram4_run0 0 0 0 5 (90492627072818) false).map Grid.toRows)
private def box30502_8_gram4_left : Option (Grid 12) := box30502_8_gram4_leftRows.map Grid.ofRows
private theorem box30502_8_gram4_left_eq : splitChild? row30502Orientation.signs box30502_8_gram4_run0 0 0 0 5 (90492627072818) false = box30502_8_gram4_left := by decide +kernel

private def box30502_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram4_run0 0 0 0 5 (90492627072818) true).map Grid.toRows)
private def box30502_8_gram4_right : Option (Grid 12) := box30502_8_gram4_rightRows.map Grid.ofRows
private theorem box30502_8_gram4_right_eq : splitChild? row30502Orientation.signs box30502_8_gram4_run0 0 0 0 5 (90492627072818) true = box30502_8_gram4_right := by decide +kernel

private def box30502_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram4_left.bind (run row30502Orientation.signs 7 0x8560859787659762756260527650))).map Grid.toRows)
private def box30502_8_gram5_run0 : Option (Grid 12) := box30502_8_gram5_run0Rows.map Grid.ofRows
private theorem box30502_8_gram5_run0_eq : (box30502_8_gram4_left.bind (run row30502Orientation.signs 7 0x8560859787659762756260527650)) = box30502_8_gram5_run0 := by decide +kernel

private theorem box30502_8_gram5_run : box30502_8_gram4_left.bind (run row30502Orientation.signs 7 0x8560859787659762756260527650) = box30502_8_gram5_run0 :=
  box30502_8_gram5_run0_eq

def box30502_8_gram5 : Tree 12 := .close 7 0x8560859787659762756260527650
private theorem box30502_8_gram5_checked : box30502_8_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram5_run (by decide +kernel)

private def box30502_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram4_right.bind (run row30502Orientation.signs 5 0x32808230806560528520))).map Grid.toRows)
private def box30502_8_gram6_run0 : Option (Grid 12) := box30502_8_gram6_run0Rows.map Grid.ofRows
private theorem box30502_8_gram6_run0_eq : (box30502_8_gram4_right.bind (run row30502Orientation.signs 5 0x32808230806560528520)) = box30502_8_gram6_run0 := by decide +kernel

private theorem box30502_8_gram6_run : box30502_8_gram4_right.bind (run row30502Orientation.signs 5 0x32808230806560528520) = box30502_8_gram6_run0 :=
  box30502_8_gram6_run0_eq

def box30502_8_gram6 : Tree 12 := .close 5 0x32808230806560528520
private theorem box30502_8_gram6_checked : box30502_8_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box30502_8_gram6_run (by decide +kernel)

def box30502_8_gram4 : Tree 12 := .split 1 0x7032 0 5 (90492627072818) box30502_8_gram5 box30502_8_gram6
private theorem box30502_8_gram4_checked : box30502_8_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram4_run box30502_8_gram4_left_eq box30502_8_gram4_right_eq box30502_8_gram5_checked box30502_8_gram6_checked

def box30502_8_gram2 : Tree 12 := .split 1 0x2150 2 3 (67768221606021) box30502_8_gram3 box30502_8_gram4
private theorem box30502_8_gram2_checked : box30502_8_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_8_gram2_run box30502_8_gram2_left_eq box30502_8_gram2_right_eq box30502_8_gram3_checked box30502_8_gram4_checked

private theorem box30502_8_gram7_run : box30502_8_gram1_right.bind (run row30502Orientation.signs 0 0x0) = box30502_8_gram1_right :=
  run_from_zero row30502Orientation.signs 0 box30502_8_gram1_right

private def box30502_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram1_right 0 0 2 3 (67768221606021) false).map Grid.toRows)
private def box30502_8_gram7_left : Option (Grid 12) := box30502_8_gram7_leftRows.map Grid.ofRows
private theorem box30502_8_gram7_left_eq : splitChild? row30502Orientation.signs box30502_8_gram1_right 0 0 2 3 (67768221606021) false = box30502_8_gram7_left := by decide +kernel

private def box30502_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram1_right 0 0 2 3 (67768221606021) true).map Grid.toRows)
private def box30502_8_gram7_right : Option (Grid 12) := box30502_8_gram7_rightRows.map Grid.ofRows
private theorem box30502_8_gram7_right_eq : splitChild? row30502Orientation.signs box30502_8_gram1_right 0 0 2 3 (67768221606021) true = box30502_8_gram7_right := by decide +kernel

private def box30502_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram7_left.bind (run row30502Orientation.signs 7 0x7032327070323270703232707032))).map Grid.toRows)
private def box30502_8_gram8_run0 : Option (Grid 12) := box30502_8_gram8_run0Rows.map Grid.ofRows
private theorem box30502_8_gram8_run0_eq : (box30502_8_gram7_left.bind (run row30502Orientation.signs 7 0x7032327070323270703232707032)) = box30502_8_gram8_run0 := by decide +kernel

private theorem box30502_8_gram8_run : box30502_8_gram7_left.bind (run row30502Orientation.signs 7 0x7032327070323270703232707032) = box30502_8_gram8_run0 :=
  box30502_8_gram8_run0_eq

def box30502_8_gram8 : Tree 12 := .close 7 0x7032327070323270703232707032
private theorem box30502_8_gram8_checked : box30502_8_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram8_run (by decide +kernel)

private def box30502_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram7_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_8_gram9_run0 : Option (Grid 12) := box30502_8_gram9_run0Rows.map Grid.ofRows
private theorem box30502_8_gram9_run0_eq : (box30502_8_gram7_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_8_gram9_run0 := by decide +kernel

private theorem box30502_8_gram9_run : box30502_8_gram7_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_8_gram9_run0 :=
  box30502_8_gram9_run0_eq

private def box30502_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram9_run0 0 0 0 5 (168239413224878) false).map Grid.toRows)
private def box30502_8_gram9_left : Option (Grid 12) := box30502_8_gram9_leftRows.map Grid.ofRows
private theorem box30502_8_gram9_left_eq : splitChild? row30502Orientation.signs box30502_8_gram9_run0 0 0 0 5 (168239413224878) false = box30502_8_gram9_left := by decide +kernel

private def box30502_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram9_run0 0 0 0 5 (168239413224878) true).map Grid.toRows)
private def box30502_8_gram9_right : Option (Grid 12) := box30502_8_gram9_rightRows.map Grid.ofRows
private theorem box30502_8_gram9_right_eq : splitChild? row30502Orientation.signs box30502_8_gram9_run0 0 0 0 5 (168239413224878) true = box30502_8_gram9_right := by decide +kernel

private def box30502_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram9_left.bind (run row30502Orientation.signs 21 0xb38232808230b32032b880b2b2808260b320b051b160b082b051b160b086b065b051b685856060528520))).map Grid.toRows)
private def box30502_8_gram10_run0 : Option (Grid 12) := box30502_8_gram10_run0Rows.map Grid.ofRows
private theorem box30502_8_gram10_run0_eq : (box30502_8_gram9_left.bind (run row30502Orientation.signs 21 0xb38232808230b32032b880b2b2808260b320b051b160b082b051b160b086b065b051b685856060528520)) = box30502_8_gram10_run0 := by decide +kernel

private theorem box30502_8_gram10_run : box30502_8_gram9_left.bind (run row30502Orientation.signs 21 0xb38232808230b32032b880b2b2808260b320b051b160b082b051b160b086b065b051b685856060528520) = box30502_8_gram10_run0 :=
  box30502_8_gram10_run0_eq

def box30502_8_gram10 : Tree 12 := .close 21 0xb38232808230b32032b880b2b2808260b320b051b160b082b051b160b086b065b051b685856060528520
private theorem box30502_8_gram10_checked : box30502_8_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram10_run (by decide +kernel)

private def box30502_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150))).map Grid.toRows)
private def box30502_8_gram11_run0 : Option (Grid 12) := box30502_8_gram11_run0Rows.map Grid.ofRows
private theorem box30502_8_gram11_run0_eq : (box30502_8_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150)) = box30502_8_gram11_run0 := by decide +kernel

private theorem box30502_8_gram11_run : box30502_8_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150) = box30502_8_gram11_run0 :=
  box30502_8_gram11_run0_eq

private def box30502_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram11_run0 0 0 2 3 (90536815209986) false).map Grid.toRows)
private def box30502_8_gram11_left : Option (Grid 12) := box30502_8_gram11_leftRows.map Grid.ofRows
private theorem box30502_8_gram11_left_eq : splitChild? row30502Orientation.signs box30502_8_gram11_run0 0 0 2 3 (90536815209986) false = box30502_8_gram11_left := by decide +kernel

private def box30502_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram11_run0 0 0 2 3 (90536815209986) true).map Grid.toRows)
private def box30502_8_gram11_right : Option (Grid 12) := box30502_8_gram11_rightRows.map Grid.ofRows
private theorem box30502_8_gram11_right_eq : splitChild? row30502Orientation.signs box30502_8_gram11_run0 0 0 2 3 (90536815209986) true = box30502_8_gram11_right := by decide +kernel

private def box30502_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120))).map Grid.toRows)
private def box30502_8_gram12_run0 : Option (Grid 12) := box30502_8_gram12_run0Rows.map Grid.ofRows
private theorem box30502_8_gram12_run0_eq : (box30502_8_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120)) = box30502_8_gram12_run0 := by decide +kernel

private theorem box30502_8_gram12_run : box30502_8_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120) = box30502_8_gram12_run0 :=
  box30502_8_gram12_run0_eq

private def box30502_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram12_run0 0 0 0 5 (187676109762893) false).map Grid.toRows)
private def box30502_8_gram12_left : Option (Grid 12) := box30502_8_gram12_leftRows.map Grid.ofRows
private theorem box30502_8_gram12_left_eq : splitChild? row30502Orientation.signs box30502_8_gram12_run0 0 0 0 5 (187676109762893) false = box30502_8_gram12_left := by decide +kernel

private def box30502_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram12_run0 0 0 0 5 (187676109762893) true).map Grid.toRows)
private def box30502_8_gram12_right : Option (Grid 12) := box30502_8_gram12_rightRows.map Grid.ofRows
private theorem box30502_8_gram12_right_eq : splitChild? row30502Orientation.signs box30502_8_gram12_run0 0 0 0 5 (187676109762893) true = box30502_8_gram12_right := by decide +kernel

private def box30502_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram12_left.bind (run row30502Orientation.signs 32 0xb83232b0b2308230b32032b882b380b380b2b382b032b05132b0b160b230b320b382b032b051b621b680b230b382b182b051b32081b2b182b08261528160216061508120b0658152605221508520))).map Grid.toRows)
private def box30502_8_gram13_run0 : Option (Grid 12) := box30502_8_gram13_run0Rows.map Grid.ofRows
private theorem box30502_8_gram13_run0_eq : (box30502_8_gram12_left.bind (run row30502Orientation.signs 32 0xb83232b0b2308230b32032b882b380b380b2b382b032b05132b0b160b230b320b382b032b051b621b680b230b382b182b051b32081b2b182b08261528160216061508120b0658152605221508520)) = box30502_8_gram13_run0 := by decide +kernel

private def box30502_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram13_run0.bind (run row30502Orientation.signs 7 0xb83232b0b2308230b32032b882b3))).map Grid.toRows)
private def box30502_8_gram13_run32 : Option (Grid 12) := box30502_8_gram13_run32Rows.map Grid.ofRows
private theorem box30502_8_gram13_run32_eq : (box30502_8_gram13_run0.bind (run row30502Orientation.signs 7 0xb83232b0b2308230b32032b882b3)) = box30502_8_gram13_run32 := by decide +kernel

private theorem box30502_8_gram13_run : box30502_8_gram12_left.bind (run row30502Orientation.signs 39 0xb83232b0b2308230b32032b882b380b380b2b382b032b05132b0b160b230b320b382b032b051b621b680b230b382b182b051b32081b2b182b08261528160216061508120b0658152605221508520) = box30502_8_gram13_run32 :=
  run_from_eq row30502Orientation.signs 32 7 0xb83232b0b2308230b32032b882b380b380b2b382b032b05132b0b160b230b320b382b032b051b621b680b230b382b182b051b32081b2b182b08261528160216061508120b0658152605221508520 box30502_8_gram13_run0_eq (box30502_8_gram13_run32_eq)

def box30502_8_gram13 : Tree 12 := .close 39 0xb83232b0b2308230b32032b882b380b380b2b382b032b05132b0b160b230b320b382b032b051b621b680b230b382b182b051b32081b2b182b08261528160216061508120b0658152605221508520
private theorem box30502_8_gram13_checked : box30502_8_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram13_run (by decide +kernel)

private def box30502_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram12_right.bind (run row30502Orientation.signs 32 0xb265b051b621b680b182b032b05181b2b382b182b26581b2b680b320b265b051b621b680b182b05181607160617581b2b1828160716021607620812081939863b0826352b052605221505320))).map Grid.toRows)
private def box30502_8_gram14_run0 : Option (Grid 12) := box30502_8_gram14_run0Rows.map Grid.ofRows
private theorem box30502_8_gram14_run0_eq : (box30502_8_gram12_right.bind (run row30502Orientation.signs 32 0xb265b051b621b680b182b032b05181b2b382b182b26581b2b680b320b265b051b621b680b182b05181607160617581b2b1828160716021607620812081939863b0826352b052605221505320)) = box30502_8_gram14_run0 := by decide +kernel

private def box30502_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram14_run0.bind (run row30502Orientation.signs 6 0xb265b051b621b680b182b032))).map Grid.toRows)
private def box30502_8_gram14_run32 : Option (Grid 12) := box30502_8_gram14_run32Rows.map Grid.ofRows
private theorem box30502_8_gram14_run32_eq : (box30502_8_gram14_run0.bind (run row30502Orientation.signs 6 0xb265b051b621b680b182b032)) = box30502_8_gram14_run32 := by decide +kernel

private theorem box30502_8_gram14_run : box30502_8_gram12_right.bind (run row30502Orientation.signs 38 0xb265b051b621b680b182b032b05181b2b382b182b26581b2b680b320b265b051b621b680b182b05181607160617581b2b1828160716021607620812081939863b0826352b052605221505320) = box30502_8_gram14_run32 :=
  run_from_eq row30502Orientation.signs 32 6 0xb265b051b621b680b182b032b05181b2b382b182b26581b2b680b320b265b051b621b680b182b05181607160617581b2b1828160716021607620812081939863b0826352b052605221505320 box30502_8_gram14_run0_eq (box30502_8_gram14_run32_eq)

private def box30502_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram14_run32 0 0 2 3 (79152518408003) false).map Grid.toRows)
private def box30502_8_gram14_left : Option (Grid 12) := box30502_8_gram14_leftRows.map Grid.ofRows
private theorem box30502_8_gram14_left_eq : splitChild? row30502Orientation.signs box30502_8_gram14_run32 0 0 2 3 (79152518408003) false = box30502_8_gram14_left := by decide +kernel

private def box30502_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram14_run32 0 0 2 3 (79152518408003) true).map Grid.toRows)
private def box30502_8_gram14_right : Option (Grid 12) := box30502_8_gram14_rightRows.map Grid.ofRows
private theorem box30502_8_gram14_right_eq : splitChild? row30502Orientation.signs box30502_8_gram14_run32 0 0 2 3 (79152518408003) true = box30502_8_gram14_right := by decide +kernel

private def box30502_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram14_left.bind (run row30502Orientation.signs 32 0x61a7a697a675a194a954a6b3a5b397535471b32074ba95769176a975a5b3975354b1b761b061b451b680b160b320a3b7957661758073b732b0328761b751b051b680b16071607620a697a597617580739753b38287327532b032703287615320))).map Grid.toRows)
private def box30502_8_gram15_run0 : Option (Grid 12) := box30502_8_gram15_run0Rows.map Grid.ofRows
private theorem box30502_8_gram15_run0_eq : (box30502_8_gram14_left.bind (run row30502Orientation.signs 32 0x61a7a697a675a194a954a6b3a5b397535471b32074ba95769176a975a5b3975354b1b761b061b451b680b160b320a3b7957661758073b732b0328761b751b051b680b16071607620a697a597617580739753b38287327532b032703287615320)) = box30502_8_gram15_run0 := by decide +kernel

private def box30502_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram15_run0.bind (run row30502Orientation.signs 16 0x61a7a697a675a194a954a6b3a5b397535471b32074ba95769176a975a5b39753))).map Grid.toRows)
private def box30502_8_gram15_run32 : Option (Grid 12) := box30502_8_gram15_run32Rows.map Grid.ofRows
private theorem box30502_8_gram15_run32_eq : (box30502_8_gram15_run0.bind (run row30502Orientation.signs 16 0x61a7a697a675a194a954a6b3a5b397535471b32074ba95769176a975a5b39753)) = box30502_8_gram15_run32 := by decide +kernel

private theorem box30502_8_gram15_run : box30502_8_gram14_left.bind (run row30502Orientation.signs 48 0x61a7a697a675a194a954a6b3a5b397535471b32074ba95769176a975a5b3975354b1b761b061b451b680b160b320a3b7957661758073b732b0328761b751b051b680b16071607620a697a597617580739753b38287327532b032703287615320) = box30502_8_gram15_run32 :=
  run_from_eq row30502Orientation.signs 32 16 0x61a7a697a675a194a954a6b3a5b397535471b32074ba95769176a975a5b3975354b1b761b061b451b680b160b320a3b7957661758073b732b0328761b751b051b680b16071607620a697a597617580739753b38287327532b032703287615320 box30502_8_gram15_run0_eq (box30502_8_gram15_run32_eq)

def box30502_8_gram15 : Tree 12 := .close 48 0x61a7a697a675a194a954a6b3a5b397535471b32074ba95769176a975a5b3975354b1b761b061b451b680b160b320a3b7957661758073b732b0328761b751b051b680b16071607620a697a597617580739753b38287327532b032703287615320
private theorem box30502_8_gram15_checked : box30502_8_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram15_run (by decide +kernel)

private def box30502_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram14_right.bind (run row30502Orientation.signs 32 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0b680b1607160b620b320312074ba63b821b6918661b5a975a375a175b265a5b3807381b2b382b03254b18761b061b451b621b680b16081607160b720b320a176a3756175b265a6b3a5b38073b382b0328761b061b621b680b16071607620a3b7a697a597b265b683807398639753b3826352b7328732b03270328761b3205320))).map Grid.toRows)
private def box30502_8_gram16_run0 : Option (Grid 12) := box30502_8_gram16_run0Rows.map Grid.ofRows
private theorem box30502_8_gram16_run0_eq : (box30502_8_gram14_right.bind (run row30502Orientation.signs 32 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0b680b1607160b620b320312074ba63b821b6918661b5a975a375a175b265a5b3807381b2b382b03254b18761b061b451b621b680b16081607160b720b320a176a3756175b265a6b3a5b38073b382b0328761b061b621b680b16071607620a3b7a697a597b265b683807398639753b3826352b7328732b03270328761b3205320)) = box30502_8_gram16_run0 := by decide +kernel

private def box30502_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram16_run0.bind (run row30502Orientation.signs 32 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0b680b1607160b620b320312074ba63b821b6918661b5a975a375a175b265a5b3807381b2b382b03254b18761b061b451b621b680b16081607160b720b320a176))).map Grid.toRows)
private def box30502_8_gram16_run32 : Option (Grid 12) := box30502_8_gram16_run32Rows.map Grid.ofRows
private theorem box30502_8_gram16_run32_eq : (box30502_8_gram16_run0.bind (run row30502Orientation.signs 32 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0b680b1607160b620b320312074ba63b821b6918661b5a975a375a175b265a5b3807381b2b382b03254b18761b061b451b621b680b16081607160b720b320a176)) = box30502_8_gram16_run32 := by decide +kernel

private def box30502_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram16_run32.bind (run row30502Orientation.signs 17 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0))).map Grid.toRows)
private def box30502_8_gram16_run64 : Option (Grid 12) := box30502_8_gram16_run64Rows.map Grid.ofRows
private theorem box30502_8_gram16_run64_eq : (box30502_8_gram16_run32.bind (run row30502Orientation.signs 17 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0)) = box30502_8_gram16_run64 := by decide +kernel

private theorem box30502_8_gram16_run : box30502_8_gram14_right.bind (run row30502Orientation.signs 81 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0b680b1607160b620b320312074ba63b821b6918661b5a975a375a175b265a5b3807381b2b382b03254b18761b061b451b621b680b16081607160b720b320a176a3756175b265a6b3a5b38073b382b0328761b061b621b680b16071607620a3b7a697a597b265b683807398639753b3826352b7328732b03270328761b3205320) = box30502_8_gram16_run64 :=
  run_from_eq row30502Orientation.signs 32 49 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0b680b1607160b620b320312074ba63b821b6918661b5a975a375a175b265a5b3807381b2b382b03254b18761b061b451b621b680b16081607160b720b320a176a3756175b265a6b3a5b38073b382b0328761b061b621b680b16071607620a3b7a697a597b265b683807398639753b3826352b7328732b03270328761b3205320 box30502_8_gram16_run0_eq (run_from_eq row30502Orientation.signs 32 17 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0b680b1607160b620b320312074ba63b821b6918661b5a975a375a175b265a5b3807381b2b382b03254b18761b061b451b621b680b16081607160b720b320a176 box30502_8_gram16_run32_eq (box30502_8_gram16_run64_eq))

def box30502_8_gram16 : Tree 12 := .close 81 0x31a7a197918661b571a5a395a975a37591a4a194a954a5b3986381b2b382547182b0b680b1607160b620b320312074ba63b821b6918661b5a975a375a175b265a5b3807381b2b382b03254b18761b061b451b621b680b16081607160b720b320a176a3756175b265a6b3a5b38073b382b0328761b061b621b680b16071607620a3b7a697a597b265b683807398639753b3826352b7328732b03270328761b3205320
private theorem box30502_8_gram16_checked : box30502_8_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box30502_8_gram16_run (by decide +kernel)

def box30502_8_gram14 : Tree 12 := .split 38 0xb265b051b621b680b182b032b05181b2b382b182b26581b2b680b320b265b051b621b680b182b05181607160617581b2b1828160716021607620812081939863b0826352b052605221505320 2 3 (79152518408003) box30502_8_gram15 box30502_8_gram16
private theorem box30502_8_gram14_checked : box30502_8_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram14_run box30502_8_gram14_left_eq box30502_8_gram14_right_eq box30502_8_gram15_checked box30502_8_gram16_checked

def box30502_8_gram12 : Tree 12 := .split 5 0x91757160762070323120 0 5 (187676109762893) box30502_8_gram13 box30502_8_gram14
private theorem box30502_8_gram12_checked : box30502_8_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box30502_8_gram12_run box30502_8_gram12_left_eq box30502_8_gram12_right_eq box30502_8_gram13_checked box30502_8_gram14_checked

private def box30502_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram11_right.bind (run row30502Orientation.signs 8 0xb082b051b18281608120819398323120))).map Grid.toRows)
private def box30502_8_gram17_run0 : Option (Grid 12) := box30502_8_gram17_run0Rows.map Grid.ofRows
private theorem box30502_8_gram17_run0_eq : (box30502_8_gram11_right.bind (run row30502Orientation.signs 8 0xb082b051b18281608120819398323120)) = box30502_8_gram17_run0 := by decide +kernel

private theorem box30502_8_gram17_run : box30502_8_gram11_right.bind (run row30502Orientation.signs 8 0xb082b051b18281608120819398323120) = box30502_8_gram17_run0 :=
  box30502_8_gram17_run0_eq

private def box30502_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram17_run0 0 0 0 5 (187676109762893) false).map Grid.toRows)
private def box30502_8_gram17_left : Option (Grid 12) := box30502_8_gram17_leftRows.map Grid.ofRows
private theorem box30502_8_gram17_left_eq : splitChild? row30502Orientation.signs box30502_8_gram17_run0 0 0 0 5 (187676109762893) false = box30502_8_gram17_left := by decide +kernel

private def box30502_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram17_run0 0 0 0 5 (187676109762893) true).map Grid.toRows)
private def box30502_8_gram17_right : Option (Grid 12) := box30502_8_gram17_rightRows.map Grid.ofRows
private theorem box30502_8_gram17_right_eq : splitChild? row30502Orientation.signs box30502_8_gram17_run0 0 0 0 5 (187676109762893) true = box30502_8_gram17_right := by decide +kernel

private def box30502_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram17_left.bind (run row30502Orientation.signs 32 0xb32032b8b283b3828230b32032b8b386b26580b2b051b621b680b160b320632063b832b8b265b082b051b621b680b160b320b2656152b051b621b680b16021606052b051b621b6802150))).map Grid.toRows)
private def box30502_8_gram18_run0 : Option (Grid 12) := box30502_8_gram18_run0Rows.map Grid.ofRows
private theorem box30502_8_gram18_run0_eq : (box30502_8_gram17_left.bind (run row30502Orientation.signs 32 0xb32032b8b283b3828230b32032b8b386b26580b2b051b621b680b160b320632063b832b8b265b082b051b621b680b160b320b2656152b051b621b680b16021606052b051b621b6802150)) = box30502_8_gram18_run0 := by decide +kernel

private def box30502_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram18_run0.bind (run row30502Orientation.signs 5 0xb32032b8b283b3828230))).map Grid.toRows)
private def box30502_8_gram18_run32 : Option (Grid 12) := box30502_8_gram18_run32Rows.map Grid.ofRows
private theorem box30502_8_gram18_run32_eq : (box30502_8_gram18_run0.bind (run row30502Orientation.signs 5 0xb32032b8b283b3828230)) = box30502_8_gram18_run32 := by decide +kernel

private theorem box30502_8_gram18_run : box30502_8_gram17_left.bind (run row30502Orientation.signs 37 0xb32032b8b283b3828230b32032b8b386b26580b2b051b621b680b160b320632063b832b8b265b082b051b621b680b160b320b2656152b051b621b680b16021606052b051b621b6802150) = box30502_8_gram18_run32 :=
  run_from_eq row30502Orientation.signs 32 5 0xb32032b8b283b3828230b32032b8b386b26580b2b051b621b680b160b320632063b832b8b265b082b051b621b680b160b320b2656152b051b621b680b16021606052b051b621b6802150 box30502_8_gram18_run0_eq (box30502_8_gram18_run32_eq)

def box30502_8_gram18 : Tree 12 := .close 37 0xb32032b8b283b3828230b32032b8b386b26580b2b051b621b680b160b320632063b832b8b265b082b051b621b680b160b320b2656152b051b621b680b16021606052b051b621b6802150
private theorem box30502_8_gram18_checked : box30502_8_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram18_run (by decide +kernel)

private def box30502_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram17_right.bind (run row30502Orientation.signs 9 0xb265b621b680b051b182216081b260522150))).map Grid.toRows)
private def box30502_8_gram19_run0 : Option (Grid 12) := box30502_8_gram19_run0Rows.map Grid.ofRows
private theorem box30502_8_gram19_run0_eq : (box30502_8_gram17_right.bind (run row30502Orientation.signs 9 0xb265b621b680b051b182216081b260522150)) = box30502_8_gram19_run0 := by decide +kernel

private theorem box30502_8_gram19_run : box30502_8_gram17_right.bind (run row30502Orientation.signs 9 0xb265b621b680b051b182216081b260522150) = box30502_8_gram19_run0 :=
  box30502_8_gram19_run0_eq

private def box30502_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram19_run0 0 0 2 3 (101921112011968) false).map Grid.toRows)
private def box30502_8_gram19_left : Option (Grid 12) := box30502_8_gram19_leftRows.map Grid.ofRows
private theorem box30502_8_gram19_left_eq : splitChild? row30502Orientation.signs box30502_8_gram19_run0 0 0 2 3 (101921112011968) false = box30502_8_gram19_left := by decide +kernel

private def box30502_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram19_run0 0 0 2 3 (101921112011968) true).map Grid.toRows)
private def box30502_8_gram19_right : Option (Grid 12) := box30502_8_gram19_rightRows.map Grid.ofRows
private theorem box30502_8_gram19_right_eq : splitChild? row30502Orientation.signs box30502_8_gram19_run0 0 0 2 3 (101921112011968) true = box30502_8_gram19_right := by decide +kernel

private def box30502_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram19_left.bind (run row30502Orientation.signs 32 0x6083807363b280b260b2b38287326381b06182b0b6806180b1608160b230b620b320312063b821b631b5807381b28761b061b62182b0b6806180816080738732b0328761b0517160762061b5b15381b2b3827032b32053203120))).map Grid.toRows)
private def box30502_8_gram20_run0 : Option (Grid 12) := box30502_8_gram20_run0Rows.map Grid.ofRows
private theorem box30502_8_gram20_run0_eq : (box30502_8_gram19_left.bind (run row30502Orientation.signs 32 0x6083807363b280b260b2b38287326381b06182b0b6806180b1608160b230b620b320312063b821b631b5807381b28761b061b62182b0b6806180816080738732b0328761b0517160762061b5b15381b2b3827032b32053203120)) = box30502_8_gram20_run0 := by decide +kernel

private def box30502_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram20_run0.bind (run row30502Orientation.signs 13 0x6083807363b280b260b2b38287326381b06182b0b6806180b160))).map Grid.toRows)
private def box30502_8_gram20_run32 : Option (Grid 12) := box30502_8_gram20_run32Rows.map Grid.ofRows
private theorem box30502_8_gram20_run32_eq : (box30502_8_gram20_run0.bind (run row30502Orientation.signs 13 0x6083807363b280b260b2b38287326381b06182b0b6806180b160)) = box30502_8_gram20_run32 := by decide +kernel

private theorem box30502_8_gram20_run : box30502_8_gram19_left.bind (run row30502Orientation.signs 45 0x6083807363b280b260b2b38287326381b06182b0b6806180b1608160b230b620b320312063b821b631b5807381b28761b061b62182b0b6806180816080738732b0328761b0517160762061b5b15381b2b3827032b32053203120) = box30502_8_gram20_run32 :=
  run_from_eq row30502Orientation.signs 32 13 0x6083807363b280b260b2b38287326381b06182b0b6806180b1608160b230b620b320312063b821b631b5807381b28761b061b62182b0b6806180816080738732b0328761b0517160762061b5b15381b2b3827032b32053203120 box30502_8_gram20_run0_eq (box30502_8_gram20_run32_eq)

def box30502_8_gram20 : Tree 12 := .close 45 0x6083807363b280b260b2b38287326381b06182b0b6806180b1608160b230b620b320312063b821b631b5807381b28761b061b62182b0b6806180816080738732b0328761b0517160762061b5b15381b2b3827032b32053203120
private theorem box30502_8_gram20_checked : box30502_8_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram20_run (by decide +kernel)

private def box30502_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram19_right.bind (run row30502Orientation.signs 29 0xb062b061b6806180b160807381b2b062873282b1b061b6806180218081608073b15381b2b3828732876171607620b38661b57032632053203120))).map Grid.toRows)
private def box30502_8_gram21_run0 : Option (Grid 12) := box30502_8_gram21_run0Rows.map Grid.ofRows
private theorem box30502_8_gram21_run0_eq : (box30502_8_gram19_right.bind (run row30502Orientation.signs 29 0xb062b061b6806180b160807381b2b062873282b1b061b6806180218081608073b15381b2b3828732876171607620b38661b57032632053203120)) = box30502_8_gram21_run0 := by decide +kernel

private theorem box30502_8_gram21_run : box30502_8_gram19_right.bind (run row30502Orientation.signs 29 0xb062b061b6806180b160807381b2b062873282b1b061b6806180218081608073b15381b2b3828732876171607620b38661b57032632053203120) = box30502_8_gram21_run0 :=
  box30502_8_gram21_run0_eq

def box30502_8_gram21 : Tree 12 := .close 29 0xb062b061b6806180b160807381b2b062873282b1b061b6806180218081608073b15381b2b3828732876171607620b38661b57032632053203120
private theorem box30502_8_gram21_checked : box30502_8_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box30502_8_gram21_run (by decide +kernel)

def box30502_8_gram19 : Tree 12 := .split 9 0xb265b621b680b051b182216081b260522150 2 3 (101921112011968) box30502_8_gram20 box30502_8_gram21
private theorem box30502_8_gram19_checked : box30502_8_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram19_run box30502_8_gram19_left_eq box30502_8_gram19_right_eq box30502_8_gram20_checked box30502_8_gram21_checked

def box30502_8_gram17 : Tree 12 := .split 8 0xb082b051b18281608120819398323120 0 5 (187676109762893) box30502_8_gram18 box30502_8_gram19
private theorem box30502_8_gram17_checked : box30502_8_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram17_run box30502_8_gram17_left_eq box30502_8_gram17_right_eq box30502_8_gram18_checked box30502_8_gram19_checked

def box30502_8_gram11 : Tree 12 := .split 5 0x91757120216060522150 2 3 (90536815209986) box30502_8_gram12 box30502_8_gram17
private theorem box30502_8_gram11_checked : box30502_8_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram11_run box30502_8_gram11_left_eq box30502_8_gram11_right_eq box30502_8_gram12_checked box30502_8_gram17_checked

def box30502_8_gram9 : Tree 12 := .split 1 0x7032 0 5 (168239413224878) box30502_8_gram10 box30502_8_gram11
private theorem box30502_8_gram9_checked : box30502_8_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram9_run box30502_8_gram9_left_eq box30502_8_gram9_right_eq box30502_8_gram10_checked box30502_8_gram11_checked

def box30502_8_gram7 : Tree 12 := .split 0 0x0 2 3 (67768221606021) box30502_8_gram8 box30502_8_gram9
private theorem box30502_8_gram7_checked : box30502_8_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram7_run box30502_8_gram7_left_eq box30502_8_gram7_right_eq box30502_8_gram8_checked box30502_8_gram9_checked

def box30502_8_gram1 : Tree 12 := .split 0 0x0 0 5 (129366020148848) box30502_8_gram2 box30502_8_gram7
theorem box30502_8_gram1_checked : box30502_8_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_8_gram1_run box30502_8_gram1_left_eq box30502_8_gram1_right_eq box30502_8_gram2_checked box30502_8_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
