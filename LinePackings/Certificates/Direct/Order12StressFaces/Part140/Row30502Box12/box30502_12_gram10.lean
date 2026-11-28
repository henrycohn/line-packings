module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

/-! # Gram checks for row 30502 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520))).map Grid.toRows)
private def box30502_12_gram10_run0 : Option (Grid 12) := box30502_12_gram10_run0Rows.map Grid.ofRows
private theorem box30502_12_gram10_run0_eq : (box30502_12_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520)) = box30502_12_gram10_run0 := by decide +kernel

private theorem box30502_12_gram10_run : box30502_12_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520) = box30502_12_gram10_run0 :=
  box30502_12_gram10_run0_eq

private def box30502_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram10_run0 0 0 2 3 (91936278800453) false).map Grid.toRows)
private def box30502_12_gram10_left : Option (Grid 12) := box30502_12_gram10_leftRows.map Grid.ofRows
private theorem box30502_12_gram10_left_eq : splitChild? row30502Orientation.signs box30502_12_gram10_run0 0 0 2 3 (91936278800453) false = box30502_12_gram10_left := by decide +kernel

private def box30502_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram10_run0 0 0 2 3 (91936278800453) true).map Grid.toRows)
private def box30502_12_gram10_right : Option (Grid 12) := box30502_12_gram10_rightRows.map Grid.ofRows
private theorem box30502_12_gram10_right_eq : splitChild? row30502Orientation.signs box30502_12_gram10_run0 0 0 2 3 (91936278800453) true = box30502_12_gram10_right := by decide +kernel

private theorem box30502_12_gram11_run : box30502_12_gram10_left.bind (run row30502Orientation.signs 0 0x0) = box30502_12_gram10_left :=
  run_from_zero row30502Orientation.signs 0 box30502_12_gram10_left

private def box30502_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram10_left 0 0 0 5 (151087571574626) false).map Grid.toRows)
private def box30502_12_gram11_left : Option (Grid 12) := box30502_12_gram11_leftRows.map Grid.ofRows
private theorem box30502_12_gram11_left_eq : splitChild? row30502Orientation.signs box30502_12_gram10_left 0 0 0 5 (151087571574626) false = box30502_12_gram11_left := by decide +kernel

private def box30502_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram10_left 0 0 0 5 (151087571574626) true).map Grid.toRows)
private def box30502_12_gram11_right : Option (Grid 12) := box30502_12_gram11_rightRows.map Grid.ofRows
private theorem box30502_12_gram11_right_eq : splitChild? row30502Orientation.signs box30502_12_gram10_left 0 0 0 5 (151087571574626) true = box30502_12_gram11_right := by decide +kernel

private def box30502_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram11_left.bind (run row30502Orientation.signs 11 0x32b882b0b280b320b082b051b1828062605281602150))).map Grid.toRows)
private def box30502_12_gram12_run0 : Option (Grid 12) := box30502_12_gram12_run0Rows.map Grid.ofRows
private theorem box30502_12_gram12_run0_eq : (box30502_12_gram11_left.bind (run row30502Orientation.signs 11 0x32b882b0b280b320b082b051b1828062605281602150)) = box30502_12_gram12_run0 := by decide +kernel

private theorem box30502_12_gram12_run : box30502_12_gram11_left.bind (run row30502Orientation.signs 11 0x32b882b0b280b320b082b051b1828062605281602150) = box30502_12_gram12_run0 :=
  box30502_12_gram12_run0_eq

def box30502_12_gram12 : Tree 12 := .close 11 0x32b882b0b280b320b082b051b1828062605281602150
private theorem box30502_12_gram12_checked : box30502_12_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram12_run (by decide +kernel)

private def box30502_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram11_right.bind (run row30502Orientation.signs 32 0x32b8b283b32032b8b386b320632032b8b386b265b682b0828260b320632063b832b8b386b26580b2b682b051b6808260b160b32063b8b26580b2b682b082b051b6808260b160b320b051b68080b2b182b0826152b05181602160632081b2b18263526052816021505320))).map Grid.toRows)
private def box30502_12_gram13_run0 : Option (Grid 12) := box30502_12_gram13_run0Rows.map Grid.ofRows
private theorem box30502_12_gram13_run0_eq : (box30502_12_gram11_right.bind (run row30502Orientation.signs 32 0x32b8b283b32032b8b386b320632032b8b386b265b682b0828260b320632063b832b8b386b26580b2b682b051b6808260b160b32063b8b26580b2b682b082b051b6808260b160b320b051b68080b2b182b0826152b05181602160632081b2b18263526052816021505320)) = box30502_12_gram13_run0 := by decide +kernel

private def box30502_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram13_run0.bind (run row30502Orientation.signs 21 0x32b8b283b32032b8b386b320632032b8b386b265b682b0828260b320632063b832b8b386b26580b2b682))).map Grid.toRows)
private def box30502_12_gram13_run32 : Option (Grid 12) := box30502_12_gram13_run32Rows.map Grid.ofRows
private theorem box30502_12_gram13_run32_eq : (box30502_12_gram13_run0.bind (run row30502Orientation.signs 21 0x32b8b283b32032b8b386b320632032b8b386b265b682b0828260b320632063b832b8b386b26580b2b682)) = box30502_12_gram13_run32 := by decide +kernel

private theorem box30502_12_gram13_run : box30502_12_gram11_right.bind (run row30502Orientation.signs 53 0x32b8b283b32032b8b386b320632032b8b386b265b682b0828260b320632063b832b8b386b26580b2b682b051b6808260b160b32063b8b26580b2b682b082b051b6808260b160b320b051b68080b2b182b0826152b05181602160632081b2b18263526052816021505320) = box30502_12_gram13_run32 :=
  run_from_eq row30502Orientation.signs 32 21 0x32b8b283b32032b8b386b320632032b8b386b265b682b0828260b320632063b832b8b386b26580b2b682b051b6808260b160b32063b8b26580b2b682b082b051b6808260b160b320b051b68080b2b182b0826152b05181602160632081b2b18263526052816021505320 box30502_12_gram13_run0_eq (box30502_12_gram13_run32_eq)

def box30502_12_gram13 : Tree 12 := .close 53 0x32b8b283b32032b8b386b320632032b8b386b265b682b0828260b320632063b832b8b386b26580b2b682b051b6808260b160b32063b8b26580b2b682b082b051b6808260b160b320b051b68080b2b182b0826152b05181602160632081b2b18263526052816021505320
private theorem box30502_12_gram13_checked : box30502_12_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram13_run (by decide +kernel)

def box30502_12_gram11 : Tree 12 := .split 0 0x0 0 5 (151087571574626) box30502_12_gram12 box30502_12_gram13
private theorem box30502_12_gram11_checked : box30502_12_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram11_run box30502_12_gram11_left_eq box30502_12_gram11_right_eq box30502_12_gram12_checked box30502_12_gram13_checked

private def box30502_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram10_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_12_gram14_run0 : Option (Grid 12) := box30502_12_gram14_run0Rows.map Grid.ofRows
private theorem box30502_12_gram14_run0_eq : (box30502_12_gram10_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_12_gram14_run0 := by decide +kernel

private theorem box30502_12_gram14_run : box30502_12_gram10_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_12_gram14_run0 :=
  box30502_12_gram14_run0_eq

private def box30502_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram14_run0 0 0 0 5 (151087571574626) false).map Grid.toRows)
private def box30502_12_gram14_left : Option (Grid 12) := box30502_12_gram14_leftRows.map Grid.ofRows
private theorem box30502_12_gram14_left_eq : splitChild? row30502Orientation.signs box30502_12_gram14_run0 0 0 0 5 (151087571574626) false = box30502_12_gram14_left := by decide +kernel

private def box30502_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram14_run0 0 0 0 5 (151087571574626) true).map Grid.toRows)
private def box30502_12_gram14_right : Option (Grid 12) := box30502_12_gram14_rightRows.map Grid.ofRows
private theorem box30502_12_gram14_right_eq : splitChild? row30502Orientation.signs box30502_12_gram14_run0 0 0 0 5 (151087571574626) true = box30502_12_gram14_right := by decide +kernel

private def box30502_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram14_left.bind (run row30502Orientation.signs 28 0x10969083986380b2b082638182b06380b28081603160809398636381b0516320312081b590758265b1828062615290526052856081602150))).map Grid.toRows)
private def box30502_12_gram15_run0 : Option (Grid 12) := box30502_12_gram15_run0Rows.map Grid.ofRows
private theorem box30502_12_gram15_run0_eq : (box30502_12_gram14_left.bind (run row30502Orientation.signs 28 0x10969083986380b2b082638182b06380b28081603160809398636381b0516320312081b590758265b1828062615290526052856081602150)) = box30502_12_gram15_run0 := by decide +kernel

private theorem box30502_12_gram15_run : box30502_12_gram14_left.bind (run row30502Orientation.signs 28 0x10969083986380b2b082638182b06380b28081603160809398636381b0516320312081b590758265b1828062615290526052856081602150) = box30502_12_gram15_run0 :=
  box30502_12_gram15_run0_eq

def box30502_12_gram15 : Tree 12 := .close 28 0x10969083986380b2b082638182b06380b28081603160809398636381b0516320312081b590758265b1828062615290526052856081602150
private theorem box30502_12_gram15_checked : box30502_12_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram15_run (by decide +kernel)

private def box30502_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram14_right.bind (run row30502Orientation.signs 6 0xb0512160b182605281602150))).map Grid.toRows)
private def box30502_12_gram16_run0 : Option (Grid 12) := box30502_12_gram16_run0Rows.map Grid.ofRows
private theorem box30502_12_gram16_run0_eq : (box30502_12_gram14_right.bind (run row30502Orientation.signs 6 0xb0512160b182605281602150)) = box30502_12_gram16_run0 := by decide +kernel

private theorem box30502_12_gram16_run : box30502_12_gram14_right.bind (run row30502Orientation.signs 6 0xb0512160b182605281602150) = box30502_12_gram16_run0 :=
  box30502_12_gram16_run0_eq

private def box30502_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram16_run0 0 0 2 3 (102827631686452) false).map Grid.toRows)
private def box30502_12_gram16_left : Option (Grid 12) := box30502_12_gram16_leftRows.map Grid.ofRows
private theorem box30502_12_gram16_left_eq : splitChild? row30502Orientation.signs box30502_12_gram16_run0 0 0 2 3 (102827631686452) false = box30502_12_gram16_left := by decide +kernel

private def box30502_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram16_run0 0 0 2 3 (102827631686452) true).map Grid.toRows)
private def box30502_12_gram16_right : Option (Grid 12) := box30502_12_gram16_rightRows.map Grid.ofRows
private theorem box30502_12_gram16_right_eq : splitChild? row30502Orientation.signs box30502_12_gram16_run0 0 0 2 3 (102827631686452) true = box30502_12_gram16_right := by decide +kernel

private def box30502_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram16_left.bind (run row30502Orientation.signs 26 0xb3828230b32032b8b36580b2b08282b0b680b280b3208093986390526381b051b16081b59253b0828132b6808560632053203120))).map Grid.toRows)
private def box30502_12_gram17_run0 : Option (Grid 12) := box30502_12_gram17_run0Rows.map Grid.ofRows
private theorem box30502_12_gram17_run0_eq : (box30502_12_gram16_left.bind (run row30502Orientation.signs 26 0xb3828230b32032b8b36580b2b08282b0b680b280b3208093986390526381b051b16081b59253b0828132b6808560632053203120)) = box30502_12_gram17_run0 := by decide +kernel

private theorem box30502_12_gram17_run : box30502_12_gram16_left.bind (run row30502Orientation.signs 26 0xb3828230b32032b8b36580b2b08282b0b680b280b3208093986390526381b051b16081b59253b0828132b6808560632053203120) = box30502_12_gram17_run0 :=
  box30502_12_gram17_run0_eq

def box30502_12_gram17 : Tree 12 := .close 26 0xb3828230b32032b8b36580b2b08282b0b680b280b3208093986390526381b051b16081b59253b0828132b6808560632053203120
private theorem box30502_12_gram17_checked : box30502_12_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram17_run (by decide +kernel)

private def box30502_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram16_right.bind (run row30502Orientation.signs 18 0x2083807380b2873282b0b2808720809398639052b051b1609253b0827032b68063205320))).map Grid.toRows)
private def box30502_12_gram18_run0 : Option (Grid 12) := box30502_12_gram18_run0Rows.map Grid.ofRows
private theorem box30502_12_gram18_run0_eq : (box30502_12_gram16_right.bind (run row30502Orientation.signs 18 0x2083807380b2873282b0b2808720809398639052b051b1609253b0827032b68063205320)) = box30502_12_gram18_run0 := by decide +kernel

private theorem box30502_12_gram18_run : box30502_12_gram16_right.bind (run row30502Orientation.signs 18 0x2083807380b2873282b0b2808720809398639052b051b1609253b0827032b68063205320) = box30502_12_gram18_run0 :=
  box30502_12_gram18_run0_eq

def box30502_12_gram18 : Tree 12 := .close 18 0x2083807380b2873282b0b2808720809398639052b051b1609253b0827032b68063205320
private theorem box30502_12_gram18_checked : box30502_12_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram18_run (by decide +kernel)

def box30502_12_gram16 : Tree 12 := .split 6 0xb0512160b182605281602150 2 3 (102827631686452) box30502_12_gram17 box30502_12_gram18
private theorem box30502_12_gram16_checked : box30502_12_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram16_run box30502_12_gram16_left_eq box30502_12_gram16_right_eq box30502_12_gram17_checked box30502_12_gram18_checked

def box30502_12_gram14 : Tree 12 := .split 1 0x7032 0 5 (151087571574626) box30502_12_gram15 box30502_12_gram16
private theorem box30502_12_gram14_checked : box30502_12_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram14_run box30502_12_gram14_left_eq box30502_12_gram14_right_eq box30502_12_gram15_checked box30502_12_gram16_checked

def box30502_12_gram10 : Tree 12 := .split 6 0x812081528560605221508520 2 3 (91936278800453) box30502_12_gram11 box30502_12_gram14
theorem box30502_12_gram10_checked : box30502_12_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram10_run box30502_12_gram10_left_eq box30502_12_gram10_right_eq box30502_12_gram11_checked box30502_12_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
