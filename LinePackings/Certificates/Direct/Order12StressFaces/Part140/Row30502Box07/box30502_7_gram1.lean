module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box07.Bounds

/-! # Gram checks for row 30502 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30502_7_gram1_run : box30502_7_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_7_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_7_gram0_left

private def box30502_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram0_left 0 0 0 5 (128729686645062) false).map Grid.toRows)
private def box30502_7_gram1_left : Option (Grid 12) := box30502_7_gram1_leftRows.map Grid.ofRows
private theorem box30502_7_gram1_left_eq : splitChild? row30502Orientation.signs box30502_7_gram0_left 0 0 0 5 (128729686645062) false = box30502_7_gram1_left := by decide +kernel

private def box30502_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram0_left 0 0 0 5 (128729686645062) true).map Grid.toRows)
private def box30502_7_gram1_right : Option (Grid 12) := box30502_7_gram1_rightRows.map Grid.ofRows
private theorem box30502_7_gram1_right_eq : splitChild? row30502Orientation.signs box30502_7_gram0_left 0 0 0 5 (128729686645062) true = box30502_7_gram1_right := by decide +kernel

private def box30502_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram1_left.bind (run row30502Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30502_7_gram2_run0 : Option (Grid 12) := box30502_7_gram2_run0Rows.map Grid.ofRows
private theorem box30502_7_gram2_run0_eq : (box30502_7_gram1_left.bind (run row30502Orientation.signs 1 0x2150)) = box30502_7_gram2_run0 := by decide +kernel

private theorem box30502_7_gram2_run : box30502_7_gram1_left.bind (run row30502Orientation.signs 1 0x2150) = box30502_7_gram2_run0 :=
  box30502_7_gram2_run0_eq

private def box30502_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram2_run0 0 0 2 3 (67167443027604) false).map Grid.toRows)
private def box30502_7_gram2_left : Option (Grid 12) := box30502_7_gram2_leftRows.map Grid.ofRows
private theorem box30502_7_gram2_left_eq : splitChild? row30502Orientation.signs box30502_7_gram2_run0 0 0 2 3 (67167443027604) false = box30502_7_gram2_left := by decide +kernel

private def box30502_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram2_run0 0 0 2 3 (67167443027604) true).map Grid.toRows)
private def box30502_7_gram2_right : Option (Grid 12) := box30502_7_gram2_rightRows.map Grid.ofRows
private theorem box30502_7_gram2_right_eq : splitChild? row30502Orientation.signs box30502_7_gram2_run0 0 0 2 3 (67167443027604) true = box30502_7_gram2_right := by decide +kernel

private def box30502_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram2_left.bind (run row30502Orientation.signs 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320))).map Grid.toRows)
private def box30502_7_gram3_run0 : Option (Grid 12) := box30502_7_gram3_run0Rows.map Grid.ofRows
private theorem box30502_7_gram3_run0_eq : (box30502_7_gram2_left.bind (run row30502Orientation.signs 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320)) = box30502_7_gram3_run0 := by decide +kernel

private theorem box30502_7_gram3_run : box30502_7_gram2_left.bind (run row30502Orientation.signs 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320) = box30502_7_gram3_run0 :=
  box30502_7_gram3_run0_eq

def box30502_7_gram3 : Tree 12 := .close 18 0xb032b0513270b12050868593b0827032b05153703270986053b89075b083b38270325320
private theorem box30502_7_gram3_checked : box30502_7_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram3_run (by decide +kernel)

private def box30502_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram2_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_7_gram4_run0 : Option (Grid 12) := box30502_7_gram4_run0Rows.map Grid.ofRows
private theorem box30502_7_gram4_run0_eq : (box30502_7_gram2_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_7_gram4_run0 := by decide +kernel

private theorem box30502_7_gram4_run : box30502_7_gram2_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_7_gram4_run0 :=
  box30502_7_gram4_run0_eq

private def box30502_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram4_run0 0 0 0 5 (89722844770605) false).map Grid.toRows)
private def box30502_7_gram4_left : Option (Grid 12) := box30502_7_gram4_leftRows.map Grid.ofRows
private theorem box30502_7_gram4_left_eq : splitChild? row30502Orientation.signs box30502_7_gram4_run0 0 0 0 5 (89722844770605) false = box30502_7_gram4_left := by decide +kernel

private def box30502_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram4_run0 0 0 0 5 (89722844770605) true).map Grid.toRows)
private def box30502_7_gram4_right : Option (Grid 12) := box30502_7_gram4_rightRows.map Grid.ofRows
private theorem box30502_7_gram4_right_eq : splitChild? row30502Orientation.signs box30502_7_gram4_run0 0 0 0 5 (89722844770605) true = box30502_7_gram4_right := by decide +kernel

private def box30502_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram4_left.bind (run row30502Orientation.signs 6 0x856085978765756260527650))).map Grid.toRows)
private def box30502_7_gram5_run0 : Option (Grid 12) := box30502_7_gram5_run0Rows.map Grid.ofRows
private theorem box30502_7_gram5_run0_eq : (box30502_7_gram4_left.bind (run row30502Orientation.signs 6 0x856085978765756260527650)) = box30502_7_gram5_run0 := by decide +kernel

private theorem box30502_7_gram5_run : box30502_7_gram4_left.bind (run row30502Orientation.signs 6 0x856085978765756260527650) = box30502_7_gram5_run0 :=
  box30502_7_gram5_run0_eq

def box30502_7_gram5 : Tree 12 := .close 6 0x856085978765756260527650
private theorem box30502_7_gram5_checked : box30502_7_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram5_run (by decide +kernel)

private def box30502_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram4_right.bind (run row30502Orientation.signs 5 0x32808230806560528520))).map Grid.toRows)
private def box30502_7_gram6_run0 : Option (Grid 12) := box30502_7_gram6_run0Rows.map Grid.ofRows
private theorem box30502_7_gram6_run0_eq : (box30502_7_gram4_right.bind (run row30502Orientation.signs 5 0x32808230806560528520)) = box30502_7_gram6_run0 := by decide +kernel

private theorem box30502_7_gram6_run : box30502_7_gram4_right.bind (run row30502Orientation.signs 5 0x32808230806560528520) = box30502_7_gram6_run0 :=
  box30502_7_gram6_run0_eq

def box30502_7_gram6 : Tree 12 := .close 5 0x32808230806560528520
private theorem box30502_7_gram6_checked : box30502_7_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30502_7_gram6_run (by decide +kernel)

def box30502_7_gram4 : Tree 12 := .split 1 0x7032 0 5 (89722844770605) box30502_7_gram5 box30502_7_gram6
private theorem box30502_7_gram4_checked : box30502_7_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram4_run box30502_7_gram4_left_eq box30502_7_gram4_right_eq box30502_7_gram5_checked box30502_7_gram6_checked

def box30502_7_gram2 : Tree 12 := .split 1 0x2150 2 3 (67167443027604) box30502_7_gram3 box30502_7_gram4
private theorem box30502_7_gram2_checked : box30502_7_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_7_gram2_run box30502_7_gram2_left_eq box30502_7_gram2_right_eq box30502_7_gram3_checked box30502_7_gram4_checked

private theorem box30502_7_gram7_run : box30502_7_gram1_right.bind (run row30502Orientation.signs 0 0x0) = box30502_7_gram1_right :=
  run_from_zero row30502Orientation.signs 0 box30502_7_gram1_right

private def box30502_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram1_right 0 0 2 3 (67167443027604) false).map Grid.toRows)
private def box30502_7_gram7_left : Option (Grid 12) := box30502_7_gram7_leftRows.map Grid.ofRows
private theorem box30502_7_gram7_left_eq : splitChild? row30502Orientation.signs box30502_7_gram1_right 0 0 2 3 (67167443027604) false = box30502_7_gram7_left := by decide +kernel

private def box30502_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram1_right 0 0 2 3 (67167443027604) true).map Grid.toRows)
private def box30502_7_gram7_right : Option (Grid 12) := box30502_7_gram7_rightRows.map Grid.ofRows
private theorem box30502_7_gram7_right_eq : splitChild? row30502Orientation.signs box30502_7_gram1_right 0 0 2 3 (67167443027604) true = box30502_7_gram7_right := by decide +kernel

private def box30502_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram7_left.bind (run row30502Orientation.signs 11 0x70323270703232707032327070323270703232707032))).map Grid.toRows)
private def box30502_7_gram8_run0 : Option (Grid 12) := box30502_7_gram8_run0Rows.map Grid.ofRows
private theorem box30502_7_gram8_run0_eq : (box30502_7_gram7_left.bind (run row30502Orientation.signs 11 0x70323270703232707032327070323270703232707032)) = box30502_7_gram8_run0 := by decide +kernel

private theorem box30502_7_gram8_run : box30502_7_gram7_left.bind (run row30502Orientation.signs 11 0x70323270703232707032327070323270703232707032) = box30502_7_gram8_run0 :=
  box30502_7_gram8_run0_eq

def box30502_7_gram8 : Tree 12 := .close 11 0x70323270703232707032327070323270703232707032
private theorem box30502_7_gram8_checked : box30502_7_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram8_run (by decide +kernel)

private def box30502_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram7_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_7_gram9_run0 : Option (Grid 12) := box30502_7_gram9_run0Rows.map Grid.ofRows
private theorem box30502_7_gram9_run0_eq : (box30502_7_gram7_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_7_gram9_run0 := by decide +kernel

private theorem box30502_7_gram9_run : box30502_7_gram7_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_7_gram9_run0 :=
  box30502_7_gram9_run0_eq

private def box30502_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram9_run0 0 0 0 5 (167736528519519) false).map Grid.toRows)
private def box30502_7_gram9_left : Option (Grid 12) := box30502_7_gram9_leftRows.map Grid.ofRows
private theorem box30502_7_gram9_left_eq : splitChild? row30502Orientation.signs box30502_7_gram9_run0 0 0 0 5 (167736528519519) false = box30502_7_gram9_left := by decide +kernel

private def box30502_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram9_run0 0 0 0 5 (167736528519519) true).map Grid.toRows)
private def box30502_7_gram9_right : Option (Grid 12) := box30502_7_gram9_rightRows.map Grid.ofRows
private theorem box30502_7_gram9_right_eq : splitChild? row30502Orientation.signs box30502_7_gram9_run0 0 0 0 5 (167736528519519) true = box30502_7_gram9_right := by decide +kernel

private def box30502_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram9_left.bind (run row30502Orientation.signs 24 0xb08280323280823032b880b2b051b280b160b320b082b051b160b086b065b051b160b685b065b68285606052b0518520))).map Grid.toRows)
private def box30502_7_gram10_run0 : Option (Grid 12) := box30502_7_gram10_run0Rows.map Grid.ofRows
private theorem box30502_7_gram10_run0_eq : (box30502_7_gram9_left.bind (run row30502Orientation.signs 24 0xb08280323280823032b880b2b051b280b160b320b082b051b160b086b065b051b160b685b065b68285606052b0518520)) = box30502_7_gram10_run0 := by decide +kernel

private theorem box30502_7_gram10_run : box30502_7_gram9_left.bind (run row30502Orientation.signs 24 0xb08280323280823032b880b2b051b280b160b320b082b051b160b086b065b051b160b685b065b68285606052b0518520) = box30502_7_gram10_run0 :=
  box30502_7_gram10_run0_eq

def box30502_7_gram10 : Tree 12 := .close 24 0xb08280323280823032b880b2b051b280b160b320b082b051b160b086b065b051b160b685b065b68285606052b0518520
private theorem box30502_7_gram10_checked : box30502_7_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram10_run (by decide +kernel)

private def box30502_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram9_right.bind (run row30502Orientation.signs 4 0x7120216060522150))).map Grid.toRows)
private def box30502_7_gram11_run0 : Option (Grid 12) := box30502_7_gram11_run0Rows.map Grid.ofRows
private theorem box30502_7_gram11_run0_eq : (box30502_7_gram9_right.bind (run row30502Orientation.signs 4 0x7120216060522150)) = box30502_7_gram11_run0 := by decide +kernel

private theorem box30502_7_gram11_run : box30502_7_gram9_right.bind (run row30502Orientation.signs 4 0x7120216060522150) = box30502_7_gram11_run0 :=
  box30502_7_gram11_run0_eq

private def box30502_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram11_run0 0 0 2 3 (90177863805016) false).map Grid.toRows)
private def box30502_7_gram11_left : Option (Grid 12) := box30502_7_gram11_leftRows.map Grid.ofRows
private theorem box30502_7_gram11_left_eq : splitChild? row30502Orientation.signs box30502_7_gram11_run0 0 0 2 3 (90177863805016) false = box30502_7_gram11_left := by decide +kernel

private def box30502_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram11_run0 0 0 2 3 (90177863805016) true).map Grid.toRows)
private def box30502_7_gram11_right : Option (Grid 12) := box30502_7_gram11_rightRows.map Grid.ofRows
private theorem box30502_7_gram11_right_eq : splitChild? row30502Orientation.signs box30502_7_gram11_run0 0 0 2 3 (90177863805016) true = box30502_7_gram11_right := by decide +kernel

private def box30502_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120))).map Grid.toRows)
private def box30502_7_gram12_run0 : Option (Grid 12) := box30502_7_gram12_run0Rows.map Grid.ofRows
private theorem box30502_7_gram12_run0_eq : (box30502_7_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120)) = box30502_7_gram12_run0 := by decide +kernel

private theorem box30502_7_gram12_run : box30502_7_gram11_left.bind (run row30502Orientation.signs 5 0x91757160762070323120) = box30502_7_gram12_run0 :=
  box30502_7_gram12_run0_eq

private def box30502_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram12_run0 0 0 0 5 (187239949456747) false).map Grid.toRows)
private def box30502_7_gram12_left : Option (Grid 12) := box30502_7_gram12_leftRows.map Grid.ofRows
private theorem box30502_7_gram12_left_eq : splitChild? row30502Orientation.signs box30502_7_gram12_run0 0 0 0 5 (187239949456747) false = box30502_7_gram12_left := by decide +kernel

private def box30502_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram12_run0 0 0 0 5 (187239949456747) true).map Grid.toRows)
private def box30502_7_gram12_right : Option (Grid 12) := box30502_7_gram12_rightRows.map Grid.ofRows
private theorem box30502_7_gram12_right_eq : splitChild? row30502Orientation.signs box30502_7_gram12_run0 0 0 0 5 (187239949456747) true = box30502_7_gram12_right := by decide +kernel

private def box30502_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram12_left.bind (run row30502Orientation.signs 29 0xb08380b2b032b05132b0b160b230b320b382b05132b0b680b230b382b182b051b32081b2b182b082816021606150b06581526052856021508520))).map Grid.toRows)
private def box30502_7_gram13_run0 : Option (Grid 12) := box30502_7_gram13_run0Rows.map Grid.ofRows
private theorem box30502_7_gram13_run0_eq : (box30502_7_gram12_left.bind (run row30502Orientation.signs 29 0xb08380b2b032b05132b0b160b230b320b382b05132b0b680b230b382b182b051b32081b2b182b082816021606150b06581526052856021508520)) = box30502_7_gram13_run0 := by decide +kernel

private theorem box30502_7_gram13_run : box30502_7_gram12_left.bind (run row30502Orientation.signs 29 0xb08380b2b032b05132b0b160b230b320b382b05132b0b680b230b382b182b051b32081b2b182b082816021606150b06581526052856021508520) = box30502_7_gram13_run0 :=
  box30502_7_gram13_run0_eq

def box30502_7_gram13 : Tree 12 := .close 29 0xb08380b2b032b05132b0b160b230b320b382b05132b0b680b230b382b182b051b32081b2b182b082816021606150b06581526052856021508520
private theorem box30502_7_gram13_checked : box30502_7_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram13_run (by decide +kernel)

private def box30502_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram12_right.bind (run row30502Orientation.signs 32 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382b182b0328761b051b621b6808160716061b5b265807381b2b382b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b18287328761b680716061b5b26581b2b051b621b680b182b051816081b2b18261528160216076208120a697a5978193986397536352605221505320))).map Grid.toRows)
private def box30502_7_gram14_run0 : Option (Grid 12) := box30502_7_gram14_run0Rows.map Grid.ofRows
private theorem box30502_7_gram14_run0_eq : (box30502_7_gram12_right.bind (run row30502Orientation.signs 32 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382b182b0328761b051b621b6808160716061b5b265807381b2b382b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b18287328761b680716061b5b26581b2b051b621b680b182b051816081b2b18261528160216076208120a697a5978193986397536352605221505320)) = box30502_7_gram14_run0 := by decide +kernel

private def box30502_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram14_run0.bind (run row30502Orientation.signs 32 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382b182b0328761b051b621b6808160716061b5b265807381b2b382b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265))).map Grid.toRows)
private def box30502_7_gram14_run32 : Option (Grid 12) := box30502_7_gram14_run32Rows.map Grid.ofRows
private theorem box30502_7_gram14_run32_eq : (box30502_7_gram14_run0.bind (run row30502Orientation.signs 32 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382b182b0328761b051b621b6808160716061b5b265807381b2b382b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265)) = box30502_7_gram14_run32 := by decide +kernel

private def box30502_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram14_run32.bind (run row30502Orientation.signs 32 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382))).map Grid.toRows)
private def box30502_7_gram14_run64 : Option (Grid 12) := box30502_7_gram14_run64Rows.map Grid.ofRows
private theorem box30502_7_gram14_run64_eq : (box30502_7_gram14_run32.bind (run row30502Orientation.signs 32 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382)) = box30502_7_gram14_run64 := by decide +kernel

private def box30502_7_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram14_run64.bind (run row30502Orientation.signs 8 0xa3b7b720b320b265b382b732b032b051))).map Grid.toRows)
private def box30502_7_gram14_run96 : Option (Grid 12) := box30502_7_gram14_run96Rows.map Grid.ofRows
private theorem box30502_7_gram14_run96_eq : (box30502_7_gram14_run64.bind (run row30502Orientation.signs 8 0xa3b7b720b320b265b382b732b032b051)) = box30502_7_gram14_run96 := by decide +kernel

private theorem box30502_7_gram14_run : box30502_7_gram12_right.bind (run row30502Orientation.signs 104 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382b182b0328761b051b621b6808160716061b5b265807381b2b382b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b18287328761b680716061b5b26581b2b051b621b680b182b051816081b2b18261528160216076208120a697a5978193986397536352605221505320) = box30502_7_gram14_run96 :=
  run_from_eq row30502Orientation.signs 32 72 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382b182b0328761b051b621b6808160716061b5b265807381b2b382b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b18287328761b680716061b5b26581b2b051b621b680b182b051816081b2b18261528160216076208120a697a5978193986397536352605221505320 box30502_7_gram14_run0_eq (run_from_eq row30502Orientation.signs 32 40 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382b182b0328761b051b621b6808160716061b5b265807381b2b382b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265 box30502_7_gram14_run32_eq (run_from_eq row30502Orientation.signs 32 8 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382 box30502_7_gram14_run64_eq (box30502_7_gram14_run96_eq)))

private def box30502_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram14_run96 0 0 2 3 (78672653416310) false).map Grid.toRows)
private def box30502_7_gram14_left : Option (Grid 12) := box30502_7_gram14_leftRows.map Grid.ofRows
private theorem box30502_7_gram14_left_eq : splitChild? row30502Orientation.signs box30502_7_gram14_run96 0 0 2 3 (78672653416310) false = box30502_7_gram14_left := by decide +kernel

private def box30502_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram14_run96 0 0 2 3 (78672653416310) true).map Grid.toRows)
private def box30502_7_gram14_right : Option (Grid 12) := box30502_7_gram14_rightRows.map Grid.ofRows
private theorem box30502_7_gram14_right_eq : splitChild? row30502Orientation.signs box30502_7_gram14_run96 0 0 2 3 (78672653416310) true = box30502_7_gram14_right := by decide +kernel

private def box30502_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram14_left.bind (run row30502Orientation.signs 32 0xa195a97591a4a194a5b3a9539753b38282618160213095769176a375a1756175a974a5b3807381b231b271602130762074baa3b7a1769753a65331b2b382b732873275327032b4515320))).map Grid.toRows)
private def box30502_7_gram15_run0 : Option (Grid 12) := box30502_7_gram15_run0Rows.map Grid.ofRows
private theorem box30502_7_gram15_run0_eq : (box30502_7_gram14_left.bind (run row30502Orientation.signs 32 0xa195a97591a4a194a5b3a9539753b38282618160213095769176a375a1756175a974a5b3807381b231b271602130762074baa3b7a1769753a65331b2b382b732873275327032b4515320)) = box30502_7_gram15_run0 := by decide +kernel

private def box30502_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram15_run0.bind (run row30502Orientation.signs 5 0xa195a97591a4a194a5b3))).map Grid.toRows)
private def box30502_7_gram15_run32 : Option (Grid 12) := box30502_7_gram15_run32Rows.map Grid.ofRows
private theorem box30502_7_gram15_run32_eq : (box30502_7_gram15_run0.bind (run row30502Orientation.signs 5 0xa195a97591a4a194a5b3)) = box30502_7_gram15_run32 := by decide +kernel

private theorem box30502_7_gram15_run : box30502_7_gram14_left.bind (run row30502Orientation.signs 37 0xa195a97591a4a194a5b3a9539753b38282618160213095769176a375a1756175a974a5b3807381b231b271602130762074baa3b7a1769753a65331b2b382b732873275327032b4515320) = box30502_7_gram15_run32 :=
  run_from_eq row30502Orientation.signs 32 5 0xa195a97591a4a194a5b3a9539753b38282618160213095769176a375a1756175a974a5b3807381b231b271602130762074baa3b7a1769753a65331b2b382b732873275327032b4515320 box30502_7_gram15_run0_eq (box30502_7_gram15_run32_eq)

def box30502_7_gram15 : Tree 12 := .close 37 0xa195a97591a4a194a5b3a9539753b38282618160213095769176a375a1756175a974a5b3807381b231b271602130762074baa3b7a1769753a65331b2b382b732873275327032b4515320
private theorem box30502_7_gram15_checked : box30502_7_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram15_run (by decide +kernel)

private def box30502_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram14_right.bind (run row30502Orientation.signs 32 0x7641618074bab497649774a5a5b3b983978380739863b95381b2b382873254b18261b4516180b160816071602130b720762074ba63b831b5a37587b3a5b382b38073b3826352b7328732b0327032b451b3205320))).map Grid.toRows)
private def box30502_7_gram16_run0 : Option (Grid 12) := box30502_7_gram16_run0Rows.map Grid.ofRows
private theorem box30502_7_gram16_run0_eq : (box30502_7_gram14_right.bind (run row30502Orientation.signs 32 0x7641618074bab497649774a5a5b3b983978380739863b95381b2b382873254b18261b4516180b160816071602130b720762074ba63b831b5a37587b3a5b382b38073b3826352b7328732b0327032b451b3205320)) = box30502_7_gram16_run0 := by decide +kernel

private def box30502_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram16_run0.bind (run row30502Orientation.signs 10 0x7641618074bab497649774a5a5b3b98397838073))).map Grid.toRows)
private def box30502_7_gram16_run32 : Option (Grid 12) := box30502_7_gram16_run32Rows.map Grid.ofRows
private theorem box30502_7_gram16_run32_eq : (box30502_7_gram16_run0.bind (run row30502Orientation.signs 10 0x7641618074bab497649774a5a5b3b98397838073)) = box30502_7_gram16_run32 := by decide +kernel

private theorem box30502_7_gram16_run : box30502_7_gram14_right.bind (run row30502Orientation.signs 42 0x7641618074bab497649774a5a5b3b983978380739863b95381b2b382873254b18261b4516180b160816071602130b720762074ba63b831b5a37587b3a5b382b38073b3826352b7328732b0327032b451b3205320) = box30502_7_gram16_run32 :=
  run_from_eq row30502Orientation.signs 32 10 0x7641618074bab497649774a5a5b3b983978380739863b95381b2b382873254b18261b4516180b160816071602130b720762074ba63b831b5a37587b3a5b382b38073b3826352b7328732b0327032b451b3205320 box30502_7_gram16_run0_eq (box30502_7_gram16_run32_eq)

def box30502_7_gram16 : Tree 12 := .close 42 0x7641618074bab497649774a5a5b3b983978380739863b95381b2b382873254b18261b4516180b160816071602130b720762074ba63b831b5a37587b3a5b382b38073b3826352b7328732b0327032b451b3205320
private theorem box30502_7_gram16_checked : box30502_7_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box30502_7_gram16_run (by decide +kernel)

def box30502_7_gram14 : Tree 12 := .split 104 0xa3b7b720b320b265b382b732b032b051b621b680b160b320b2658073b382b0328761b051b621b680b160716061b5b265807381b2b382b182b0328761b051b621b680b160816061b5b265807381b2b382b182b0328761b051b621b6808160716061b5b265807381b2b382b1828761b051b621b6808160716061b5b265807381b2b1828761b051b621b680816061b5b265807381b2b18287328761b680716061b5b26581b2b051b621b680b182b051816081b2b18261528160216076208120a697a5978193986397536352605221505320 2 3 (78672653416310) box30502_7_gram15 box30502_7_gram16
private theorem box30502_7_gram14_checked : box30502_7_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram14_run box30502_7_gram14_left_eq box30502_7_gram14_right_eq box30502_7_gram15_checked box30502_7_gram16_checked

def box30502_7_gram12 : Tree 12 := .split 5 0x91757160762070323120 0 5 (187239949456747) box30502_7_gram13 box30502_7_gram14
private theorem box30502_7_gram12_checked : box30502_7_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box30502_7_gram12_run box30502_7_gram12_left_eq box30502_7_gram12_right_eq box30502_7_gram13_checked box30502_7_gram14_checked

private def box30502_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram11_right.bind (run row30502Orientation.signs 16 0x81b2b680b051b160b680b082b051b18281608120819391759753983253203120))).map Grid.toRows)
private def box30502_7_gram17_run0 : Option (Grid 12) := box30502_7_gram17_run0Rows.map Grid.ofRows
private theorem box30502_7_gram17_run0_eq : (box30502_7_gram11_right.bind (run row30502Orientation.signs 16 0x81b2b680b051b160b680b082b051b18281608120819391759753983253203120)) = box30502_7_gram17_run0 := by decide +kernel

private theorem box30502_7_gram17_run : box30502_7_gram11_right.bind (run row30502Orientation.signs 16 0x81b2b680b051b160b680b082b051b18281608120819391759753983253203120) = box30502_7_gram17_run0 :=
  box30502_7_gram17_run0_eq

private def box30502_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram17_run0 0 0 0 5 (187239949456747) false).map Grid.toRows)
private def box30502_7_gram17_left : Option (Grid 12) := box30502_7_gram17_leftRows.map Grid.ofRows
private theorem box30502_7_gram17_left_eq : splitChild? row30502Orientation.signs box30502_7_gram17_run0 0 0 0 5 (187239949456747) false = box30502_7_gram17_left := by decide +kernel

private def box30502_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram17_run0 0 0 0 5 (187239949456747) true).map Grid.toRows)
private def box30502_7_gram17_right : Option (Grid 12) := box30502_7_gram17_rightRows.map Grid.ofRows
private theorem box30502_7_gram17_right_eq : splitChild? row30502Orientation.signs box30502_7_gram17_run0 0 0 0 5 (187239949456747) true = box30502_7_gram17_right := by decide +kernel

private def box30502_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram17_left.bind (run row30502Orientation.signs 25 0xb3828230b32032b8b26580b2b082b051b621b680b160b32032b8b2656152b051b621b680b1602160b3206052b051b1602150))).map Grid.toRows)
private def box30502_7_gram18_run0 : Option (Grid 12) := box30502_7_gram18_run0Rows.map Grid.ofRows
private theorem box30502_7_gram18_run0_eq : (box30502_7_gram17_left.bind (run row30502Orientation.signs 25 0xb3828230b32032b8b26580b2b082b051b621b680b160b32032b8b2656152b051b621b680b1602160b3206052b051b1602150)) = box30502_7_gram18_run0 := by decide +kernel

private theorem box30502_7_gram18_run : box30502_7_gram17_left.bind (run row30502Orientation.signs 25 0xb3828230b32032b8b26580b2b082b051b621b680b160b32032b8b2656152b051b621b680b1602160b3206052b051b1602150) = box30502_7_gram18_run0 :=
  box30502_7_gram18_run0_eq

def box30502_7_gram18 : Tree 12 := .close 25 0xb3828230b32032b8b26580b2b082b051b621b680b160b32032b8b2656152b051b621b680b1602160b3206052b051b1602150
private theorem box30502_7_gram18_checked : box30502_7_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram18_run (by decide +kernel)

private def box30502_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram17_right.bind (run row30502Orientation.signs 29 0xb265b051b680b382b182b08263b8b386b265b051b621b680b32063b881b2b182b05181602160b3206320b26581b2b1826052b051b621b1602150))).map Grid.toRows)
private def box30502_7_gram19_run0 : Option (Grid 12) := box30502_7_gram19_run0Rows.map Grid.ofRows
private theorem box30502_7_gram19_run0_eq : (box30502_7_gram17_right.bind (run row30502Orientation.signs 29 0xb265b051b680b382b182b08263b8b386b265b051b621b680b32063b881b2b182b05181602160b3206320b26581b2b1826052b051b621b1602150)) = box30502_7_gram19_run0 := by decide +kernel

private theorem box30502_7_gram19_run : box30502_7_gram17_right.bind (run row30502Orientation.signs 29 0xb265b051b680b382b182b08263b8b386b265b051b621b680b32063b881b2b182b05181602160b3206320b26581b2b1826052b051b621b1602150) = box30502_7_gram19_run0 :=
  box30502_7_gram19_run0_eq

private def box30502_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram19_run0 0 0 2 3 (101683074193722) false).map Grid.toRows)
private def box30502_7_gram19_left : Option (Grid 12) := box30502_7_gram19_leftRows.map Grid.ofRows
private theorem box30502_7_gram19_left_eq : splitChild? row30502Orientation.signs box30502_7_gram19_run0 0 0 2 3 (101683074193722) false = box30502_7_gram19_left := by decide +kernel

private def box30502_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram19_run0 0 0 2 3 (101683074193722) true).map Grid.toRows)
private def box30502_7_gram19_right : Option (Grid 12) := box30502_7_gram19_rightRows.map Grid.ofRows
private theorem box30502_7_gram19_right_eq : splitChild? row30502Orientation.signs box30502_7_gram19_run0 0 0 2 3 (101683074193722) true = box30502_7_gram19_right := by decide +kernel

private def box30502_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram19_left.bind (run row30502Orientation.signs 32 0x30b2b38282b1b2818261b061b68061802180b1608160b683807381b2b3828732b03287618061b05171602130762063b861b531b5b26582b3b683b15381b2b3827032b621b320632053203120))).map Grid.toRows)
private def box30502_7_gram20_run0 : Option (Grid 12) := box30502_7_gram20_run0Rows.map Grid.ofRows
private theorem box30502_7_gram20_run0_eq : (box30502_7_gram19_left.bind (run row30502Orientation.signs 32 0x30b2b38282b1b2818261b061b68061802180b1608160b683807381b2b3828732b03287618061b05171602130762063b861b531b5b26582b3b683b15381b2b3827032b621b320632053203120)) = box30502_7_gram20_run0 := by decide +kernel

private def box30502_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram20_run0.bind (run row30502Orientation.signs 6 0x30b2b38282b1b2818261b061))).map Grid.toRows)
private def box30502_7_gram20_run32 : Option (Grid 12) := box30502_7_gram20_run32Rows.map Grid.ofRows
private theorem box30502_7_gram20_run32_eq : (box30502_7_gram20_run0.bind (run row30502Orientation.signs 6 0x30b2b38282b1b2818261b061)) = box30502_7_gram20_run32 := by decide +kernel

private theorem box30502_7_gram20_run : box30502_7_gram19_left.bind (run row30502Orientation.signs 38 0x30b2b38282b1b2818261b061b68061802180b1608160b683807381b2b3828732b03287618061b05171602130762063b861b531b5b26582b3b683b15381b2b3827032b621b320632053203120) = box30502_7_gram20_run32 :=
  run_from_eq row30502Orientation.signs 32 6 0x30b2b38282b1b2818261b061b68061802180b1608160b683807381b2b3828732b03287618061b05171602130762063b861b531b5b26582b3b683b15381b2b3827032b621b320632053203120 box30502_7_gram20_run0_eq (box30502_7_gram20_run32_eq)

def box30502_7_gram20 : Tree 12 := .close 38 0x30b2b38282b1b2818261b061b68061802180b1608160b683807381b2b3828732b03287618061b05171602130762063b861b531b5b26582b3b683b15381b2b3827032b621b320632053203120
private theorem box30502_7_gram20_checked : box30502_7_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram20_run (by decide +kernel)

private def box30502_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram19_right.bind (run row30502Orientation.signs 27 0xb08282b18261b061b68061802180b1608160807381b28732b0328761b16071607620b26587b3b68381b2b382b732b0327032b3206320))).map Grid.toRows)
private def box30502_7_gram21_run0 : Option (Grid 12) := box30502_7_gram21_run0Rows.map Grid.ofRows
private theorem box30502_7_gram21_run0_eq : (box30502_7_gram19_right.bind (run row30502Orientation.signs 27 0xb08282b18261b061b68061802180b1608160807381b28732b0328761b16071607620b26587b3b68381b2b382b732b0327032b3206320)) = box30502_7_gram21_run0 := by decide +kernel

private theorem box30502_7_gram21_run : box30502_7_gram19_right.bind (run row30502Orientation.signs 27 0xb08282b18261b061b68061802180b1608160807381b28732b0328761b16071607620b26587b3b68381b2b382b732b0327032b3206320) = box30502_7_gram21_run0 :=
  box30502_7_gram21_run0_eq

def box30502_7_gram21 : Tree 12 := .close 27 0xb08282b18261b061b68061802180b1608160807381b28732b0328761b16071607620b26587b3b68381b2b382b732b0327032b3206320
private theorem box30502_7_gram21_checked : box30502_7_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box30502_7_gram21_run (by decide +kernel)

def box30502_7_gram19 : Tree 12 := .split 29 0xb265b051b680b382b182b08263b8b386b265b051b621b680b32063b881b2b182b05181602160b3206320b26581b2b1826052b051b621b1602150 2 3 (101683074193722) box30502_7_gram20 box30502_7_gram21
private theorem box30502_7_gram19_checked : box30502_7_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram19_run box30502_7_gram19_left_eq box30502_7_gram19_right_eq box30502_7_gram20_checked box30502_7_gram21_checked

def box30502_7_gram17 : Tree 12 := .split 16 0x81b2b680b051b160b680b082b051b18281608120819391759753983253203120 0 5 (187239949456747) box30502_7_gram18 box30502_7_gram19
private theorem box30502_7_gram17_checked : box30502_7_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram17_run box30502_7_gram17_left_eq box30502_7_gram17_right_eq box30502_7_gram18_checked box30502_7_gram19_checked

def box30502_7_gram11 : Tree 12 := .split 4 0x7120216060522150 2 3 (90177863805016) box30502_7_gram12 box30502_7_gram17
private theorem box30502_7_gram11_checked : box30502_7_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram11_run box30502_7_gram11_left_eq box30502_7_gram11_right_eq box30502_7_gram12_checked box30502_7_gram17_checked

def box30502_7_gram9 : Tree 12 := .split 1 0x7032 0 5 (167736528519519) box30502_7_gram10 box30502_7_gram11
private theorem box30502_7_gram9_checked : box30502_7_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram9_run box30502_7_gram9_left_eq box30502_7_gram9_right_eq box30502_7_gram10_checked box30502_7_gram11_checked

def box30502_7_gram7 : Tree 12 := .split 0 0x0 2 3 (67167443027604) box30502_7_gram8 box30502_7_gram9
private theorem box30502_7_gram7_checked : box30502_7_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram7_run box30502_7_gram7_left_eq box30502_7_gram7_right_eq box30502_7_gram8_checked box30502_7_gram9_checked

def box30502_7_gram1 : Tree 12 := .split 0 0x0 0 5 (128729686645062) box30502_7_gram2 box30502_7_gram7
theorem box30502_7_gram1_checked : box30502_7_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_7_gram1_run box30502_7_gram1_left_eq box30502_7_gram1_right_eq box30502_7_gram2_checked box30502_7_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
