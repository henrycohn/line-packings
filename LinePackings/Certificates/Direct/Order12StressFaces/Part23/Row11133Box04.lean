module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11133_4_start : Option (Grid 12) := box11133_4_startRows.map Grid.ofRows
private theorem box11133_4_start_eq : (some (angleStart row11133Pattern row11133Cuts (205265626766245, 205635062673177))) = box11133_4_start := by decide +kernel

private def box11133_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_start.bind (run row11133Orientation.signs 8 0xb2a5a2b5b2a53210a2b5b2a5214095a7))).map Grid.toRows)
private def box11133_4_gram0_run0 : Option (Grid 12) := box11133_4_gram0_run0Rows.map Grid.ofRows
private theorem box11133_4_gram0_run0_eq : (box11133_4_start.bind (run row11133Orientation.signs 8 0xb2a5a2b5b2a53210a2b5b2a5214095a7)) = box11133_4_gram0_run0 := by decide +kernel

private theorem box11133_4_gram0_run : box11133_4_start.bind (run row11133Orientation.signs 8 0xb2a5a2b5b2a53210a2b5b2a5214095a7) = box11133_4_gram0_run0 :=
  box11133_4_gram0_run0_eq

private def box11133_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram0_run0 0 0 3 6 (111770001300543) false).map Grid.toRows)
private def box11133_4_gram0_left : Option (Grid 12) := box11133_4_gram0_leftRows.map Grid.ofRows
private theorem box11133_4_gram0_left_eq : splitChild? row11133Orientation.signs box11133_4_gram0_run0 0 0 3 6 (111770001300543) false = box11133_4_gram0_left := by decide +kernel

private def box11133_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram0_run0 0 0 3 6 (111770001300543) true).map Grid.toRows)
private def box11133_4_gram0_right : Option (Grid 12) := box11133_4_gram0_rightRows.map Grid.ofRows
private theorem box11133_4_gram0_right_eq : splitChild? row11133Orientation.signs box11133_4_gram0_run0 0 0 3 6 (111770001300543) true = box11133_4_gram0_right := by decide +kernel

private theorem box11133_4_gram1_run : box11133_4_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_4_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_4_gram0_left

private def box11133_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram0_left 0 0 3 4 (100681131799397) false).map Grid.toRows)
private def box11133_4_gram1_left : Option (Grid 12) := box11133_4_gram1_leftRows.map Grid.ofRows
private theorem box11133_4_gram1_left_eq : splitChild? row11133Orientation.signs box11133_4_gram0_left 0 0 3 4 (100681131799397) false = box11133_4_gram1_left := by decide +kernel

private def box11133_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram0_left 0 0 3 4 (100681131799397) true).map Grid.toRows)
private def box11133_4_gram1_right : Option (Grid 12) := box11133_4_gram1_rightRows.map Grid.ofRows
private theorem box11133_4_gram1_right_eq : splitChild? row11133Orientation.signs box11133_4_gram0_left 0 0 3 4 (100681131799397) true = box11133_4_gram1_right := by decide +kernel

private theorem box11133_4_gram2_run : box11133_4_gram1_left.bind (run row11133Orientation.signs 0 0x0) = box11133_4_gram1_left :=
  run_from_zero row11133Orientation.signs 0 box11133_4_gram1_left

private def box11133_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram1_left 0 0 3 6 (64837470614226) false).map Grid.toRows)
private def box11133_4_gram2_left : Option (Grid 12) := box11133_4_gram2_leftRows.map Grid.ofRows
private theorem box11133_4_gram2_left_eq : splitChild? row11133Orientation.signs box11133_4_gram1_left 0 0 3 6 (64837470614226) false = box11133_4_gram2_left := by decide +kernel

private def box11133_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram1_left 0 0 3 6 (64837470614226) true).map Grid.toRows)
private def box11133_4_gram2_right : Option (Grid 12) := box11133_4_gram2_rightRows.map Grid.ofRows
private theorem box11133_4_gram2_right_eq : splitChild? row11133Orientation.signs box11133_4_gram1_left 0 0 3 6 (64837470614226) true = box11133_4_gram2_right := by decide +kernel

private def box11133_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram2_left.bind (run row11133Orientation.signs 2 0x70636031))).map Grid.toRows)
private def box11133_4_gram3_run0 : Option (Grid 12) := box11133_4_gram3_run0Rows.map Grid.ofRows
private theorem box11133_4_gram3_run0_eq : (box11133_4_gram2_left.bind (run row11133Orientation.signs 2 0x70636031)) = box11133_4_gram3_run0 := by decide +kernel

private theorem box11133_4_gram3_run : box11133_4_gram2_left.bind (run row11133Orientation.signs 2 0x70636031) = box11133_4_gram3_run0 :=
  box11133_4_gram3_run0_eq

private def box11133_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram3_run0 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11133_4_gram3_left : Option (Grid 12) := box11133_4_gram3_leftRows.map Grid.ofRows
private theorem box11133_4_gram3_left_eq : splitChild? row11133Orientation.signs box11133_4_gram3_run0 0 0 3 4 (59293035863653) false = box11133_4_gram3_left := by decide +kernel

private def box11133_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram3_run0 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11133_4_gram3_right : Option (Grid 12) := box11133_4_gram3_rightRows.map Grid.ofRows
private theorem box11133_4_gram3_right_eq : splitChild? row11133Orientation.signs box11133_4_gram3_run0 0 0 3 4 (59293035863653) true = box11133_4_gram3_right := by decide +kernel

private def box11133_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram3_left.bind (run row11133Orientation.signs 8 0xb9839143b34232402140b39893644031))).map Grid.toRows)
private def box11133_4_gram4_run0 : Option (Grid 12) := box11133_4_gram4_run0Rows.map Grid.ofRows
private theorem box11133_4_gram4_run0_eq : (box11133_4_gram3_left.bind (run row11133Orientation.signs 8 0xb9839143b34232402140b39893644031)) = box11133_4_gram4_run0 := by decide +kernel

private theorem box11133_4_gram4_run : box11133_4_gram3_left.bind (run row11133Orientation.signs 8 0xb9839143b34232402140b39893644031) = box11133_4_gram4_run0 :=
  box11133_4_gram4_run0_eq

private def box11133_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram4_run0 0 0 3 6 (41371205271068) false).map Grid.toRows)
private def box11133_4_gram4_left : Option (Grid 12) := box11133_4_gram4_leftRows.map Grid.ofRows
private theorem box11133_4_gram4_left_eq : splitChild? row11133Orientation.signs box11133_4_gram4_run0 0 0 3 6 (41371205271068) false = box11133_4_gram4_left := by decide +kernel

private def box11133_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram4_run0 0 0 3 6 (41371205271068) true).map Grid.toRows)
private def box11133_4_gram4_right : Option (Grid 12) := box11133_4_gram4_rightRows.map Grid.ofRows
private theorem box11133_4_gram4_right_eq : splitChild? row11133Orientation.signs box11133_4_gram4_run0 0 0 3 6 (41371205271068) true = box11133_4_gram4_right := by decide +kernel

private def box11133_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram4_left.bind (run row11133Orientation.signs 24 0xb094b983b0439062b342b042b032603232619241603140212130321032b4926442632163b24321303210b39893642163))).map Grid.toRows)
private def box11133_4_gram5_run0 : Option (Grid 12) := box11133_4_gram5_run0Rows.map Grid.ofRows
private theorem box11133_4_gram5_run0_eq : (box11133_4_gram4_left.bind (run row11133Orientation.signs 24 0xb094b983b0439062b342b042b032603232619241603140212130321032b4926442632163b24321303210b39893642163)) = box11133_4_gram5_run0 := by decide +kernel

private theorem box11133_4_gram5_run : box11133_4_gram4_left.bind (run row11133Orientation.signs 24 0xb094b983b0439062b342b042b032603232619241603140212130321032b4926442632163b24321303210b39893642163) = box11133_4_gram5_run0 :=
  box11133_4_gram5_run0_eq

def box11133_4_gram5 : Tree 12 := .close 24 0xb094b983b0439062b342b042b032603232619241603140212130321032b4926442632163b24321303210b39893642163
private theorem box11133_4_gram5_checked : box11133_4_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11133_4_gram5_run (by decide +kernel)

private def box11133_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram4_right.bind (run row11133Orientation.signs 5 0x32606032326060326031))).map Grid.toRows)
private def box11133_4_gram6_run0 : Option (Grid 12) := box11133_4_gram6_run0Rows.map Grid.ofRows
private theorem box11133_4_gram6_run0_eq : (box11133_4_gram4_right.bind (run row11133Orientation.signs 5 0x32606032326060326031)) = box11133_4_gram6_run0 := by decide +kernel

private theorem box11133_4_gram6_run : box11133_4_gram4_right.bind (run row11133Orientation.signs 5 0x32606032326060326031) = box11133_4_gram6_run0 :=
  box11133_4_gram6_run0_eq

private def box11133_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram6_run0 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11133_4_gram6_left : Option (Grid 12) := box11133_4_gram6_leftRows.map Grid.ofRows
private theorem box11133_4_gram6_left_eq : splitChild? row11133Orientation.signs box11133_4_gram6_run0 0 0 3 4 (38598987895781) false = box11133_4_gram6_left := by decide +kernel

private def box11133_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram6_run0 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11133_4_gram6_right : Option (Grid 12) := box11133_4_gram6_rightRows.map Grid.ofRows
private theorem box11133_4_gram6_right_eq : splitChild? row11133Orientation.signs box11133_4_gram6_run0 0 0 3 4 (38598987895781) true = box11133_4_gram6_right := by decide +kernel

private def box11133_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram6_left.bind (run row11133Orientation.signs 14 0x91b4b194b983b183b1439143b3423260b39893644263814360434031))).map Grid.toRows)
private def box11133_4_gram7_run0 : Option (Grid 12) := box11133_4_gram7_run0Rows.map Grid.ofRows
private theorem box11133_4_gram7_run0_eq : (box11133_4_gram6_left.bind (run row11133Orientation.signs 14 0x91b4b194b983b183b1439143b3423260b39893644263814360434031)) = box11133_4_gram7_run0 := by decide +kernel

private theorem box11133_4_gram7_run : box11133_4_gram6_left.bind (run row11133Orientation.signs 14 0x91b4b194b983b183b1439143b3423260b39893644263814360434031) = box11133_4_gram7_run0 :=
  box11133_4_gram7_run0_eq

def box11133_4_gram7 : Tree 12 := .close 14 0x91b4b194b983b183b1439143b3423260b39893644263814360434031
private theorem box11133_4_gram7_checked : box11133_4_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box11133_4_gram7_run (by decide +kernel)

private def box11133_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram6_right.bind (run row11133Orientation.signs 12 0xb0848493b043b342b04232409364b243b043b34240313240))).map Grid.toRows)
private def box11133_4_gram8_run0 : Option (Grid 12) := box11133_4_gram8_run0Rows.map Grid.ofRows
private theorem box11133_4_gram8_run0_eq : (box11133_4_gram6_right.bind (run row11133Orientation.signs 12 0xb0848493b043b342b04232409364b243b043b34240313240)) = box11133_4_gram8_run0 := by decide +kernel

private theorem box11133_4_gram8_run : box11133_4_gram6_right.bind (run row11133Orientation.signs 12 0xb0848493b043b342b04232409364b243b043b34240313240) = box11133_4_gram8_run0 :=
  box11133_4_gram8_run0_eq

def box11133_4_gram8 : Tree 12 := .close 12 0xb0848493b043b342b04232409364b243b043b34240313240
private theorem box11133_4_gram8_checked : box11133_4_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram8_run (by decide +kernel)

def box11133_4_gram6 : Tree 12 := .split 5 0x32606032326060326031 3 4 (38598987895781) box11133_4_gram7 box11133_4_gram8
private theorem box11133_4_gram6_checked : box11133_4_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_4_gram6_run box11133_4_gram6_left_eq box11133_4_gram6_right_eq box11133_4_gram7_checked box11133_4_gram8_checked

def box11133_4_gram4 : Tree 12 := .split 8 0xb9839143b34232402140b39893644031 3 6 (41371205271068) box11133_4_gram5 box11133_4_gram6
private theorem box11133_4_gram4_checked : box11133_4_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram4_run box11133_4_gram4_left_eq box11133_4_gram4_right_eq box11133_4_gram5_checked box11133_4_gram6_checked

private def box11133_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram3_right.bind (run row11133Orientation.signs 32 0xb08484638643b043b3984398869484b08490b940849686948493b04384b093b8b0739062b742b342b042b2a592437261213093b8a2b5b243b043b342603232407430936490414031))).map Grid.toRows)
private def box11133_4_gram9_run0 : Option (Grid 12) := box11133_4_gram9_run0Rows.map Grid.ofRows
private theorem box11133_4_gram9_run0_eq : (box11133_4_gram3_right.bind (run row11133Orientation.signs 32 0xb08484638643b043b3984398869484b08490b940849686948493b04384b093b8b0739062b742b342b042b2a592437261213093b8a2b5b243b043b342603232407430936490414031)) = box11133_4_gram9_run0 := by decide +kernel

private def box11133_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram9_run0.bind (run row11133Orientation.signs 4 0xb08484638643b043))).map Grid.toRows)
private def box11133_4_gram9_run32 : Option (Grid 12) := box11133_4_gram9_run32Rows.map Grid.ofRows
private theorem box11133_4_gram9_run32_eq : (box11133_4_gram9_run0.bind (run row11133Orientation.signs 4 0xb08484638643b043)) = box11133_4_gram9_run32 := by decide +kernel

private theorem box11133_4_gram9_run : box11133_4_gram3_right.bind (run row11133Orientation.signs 36 0xb08484638643b043b3984398869484b08490b940849686948493b04384b093b8b0739062b742b342b042b2a592437261213093b8a2b5b243b043b342603232407430936490414031) = box11133_4_gram9_run32 :=
  run_from_eq row11133Orientation.signs 32 4 0xb08484638643b043b3984398869484b08490b940849686948493b04384b093b8b0739062b742b342b042b2a592437261213093b8a2b5b243b043b342603232407430936490414031 box11133_4_gram9_run0_eq (box11133_4_gram9_run32_eq)

def box11133_4_gram9 : Tree 12 := .close 36 0xb08484638643b043b3984398869484b08490b940849686948493b04384b093b8b0739062b742b342b042b2a592437261213093b8a2b5b243b043b342603232407430936490414031
private theorem box11133_4_gram9_checked : box11133_4_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram9_run (by decide +kernel)

def box11133_4_gram3 : Tree 12 := .split 2 0x70636031 3 4 (59293035863653) box11133_4_gram4 box11133_4_gram9
private theorem box11133_4_gram3_checked : box11133_4_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram3_run box11133_4_gram3_left_eq box11133_4_gram3_right_eq box11133_4_gram4_checked box11133_4_gram9_checked

private theorem box11133_4_gram10_run : box11133_4_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_4_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_4_gram2_right

private def box11133_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram2_right 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11133_4_gram10_left : Option (Grid 12) := box11133_4_gram10_leftRows.map Grid.ofRows
private theorem box11133_4_gram10_left_eq : splitChild? row11133Orientation.signs box11133_4_gram2_right 0 0 3 4 (59293035863653) false = box11133_4_gram10_left := by decide +kernel

private def box11133_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram2_right 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11133_4_gram10_right : Option (Grid 12) := box11133_4_gram10_rightRows.map Grid.ofRows
private theorem box11133_4_gram10_right_eq : splitChild? row11133Orientation.signs box11133_4_gram2_right 0 0 3 4 (59293035863653) true = box11133_4_gram10_right := by decide +kernel

private def box11133_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram10_left.bind (run row11133Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11133_4_gram11_run0 : Option (Grid 12) := box11133_4_gram11_run0Rows.map Grid.ofRows
private theorem box11133_4_gram11_run0_eq : (box11133_4_gram10_left.bind (run row11133Orientation.signs 1 0x4031)) = box11133_4_gram11_run0 := by decide +kernel

private theorem box11133_4_gram11_run : box11133_4_gram10_left.bind (run row11133Orientation.signs 1 0x4031) = box11133_4_gram11_run0 :=
  box11133_4_gram11_run0_eq

private def box11133_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram11_run0 0 0 3 6 (88303735957384) false).map Grid.toRows)
private def box11133_4_gram11_left : Option (Grid 12) := box11133_4_gram11_leftRows.map Grid.ofRows
private theorem box11133_4_gram11_left_eq : splitChild? row11133Orientation.signs box11133_4_gram11_run0 0 0 3 6 (88303735957384) false = box11133_4_gram11_left := by decide +kernel

private def box11133_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram11_run0 0 0 3 6 (88303735957384) true).map Grid.toRows)
private def box11133_4_gram11_right : Option (Grid 12) := box11133_4_gram11_rightRows.map Grid.ofRows
private theorem box11133_4_gram11_right_eq : splitChild? row11133Orientation.signs box11133_4_gram11_run0 0 0 3 6 (88303735957384) true = box11133_4_gram11_right := by decide +kernel

private theorem box11133_4_gram12_run : box11133_4_gram11_left.bind (run row11133Orientation.signs 0 0x0) = box11133_4_gram11_left :=
  run_from_zero row11133Orientation.signs 0 box11133_4_gram11_left

private def box11133_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram11_left 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11133_4_gram12_left : Option (Grid 12) := box11133_4_gram12_leftRows.map Grid.ofRows
private theorem box11133_4_gram12_left_eq : splitChild? row11133Orientation.signs box11133_4_gram11_left 0 0 3 4 (38598987895781) false = box11133_4_gram12_left := by decide +kernel

private def box11133_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram11_left 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11133_4_gram12_right : Option (Grid 12) := box11133_4_gram12_rightRows.map Grid.ofRows
private theorem box11133_4_gram12_right_eq : splitChild? row11133Orientation.signs box11133_4_gram11_left 0 0 3 4 (38598987895781) true = box11133_4_gram12_right := by decide +kernel

private def box11133_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram12_left.bind (run row11133Orientation.signs 11 0x83b4b384b342b2a5a2b58493b2433240b39893644031))).map Grid.toRows)
private def box11133_4_gram13_run0 : Option (Grid 12) := box11133_4_gram13_run0Rows.map Grid.ofRows
private theorem box11133_4_gram13_run0_eq : (box11133_4_gram12_left.bind (run row11133Orientation.signs 11 0x83b4b384b342b2a5a2b58493b2433240b39893644031)) = box11133_4_gram13_run0 := by decide +kernel

private theorem box11133_4_gram13_run : box11133_4_gram12_left.bind (run row11133Orientation.signs 11 0x83b4b384b342b2a5a2b58493b2433240b39893644031) = box11133_4_gram13_run0 :=
  box11133_4_gram13_run0_eq

def box11133_4_gram13 : Tree 12 := .close 11 0x83b4b384b342b2a5a2b58493b2433240b39893644031
private theorem box11133_4_gram13_checked : box11133_4_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box11133_4_gram13_run (by decide +kernel)

private def box11133_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram12_right.bind (run row11133Orientation.signs 6 0xb398b943b342324093644031))).map Grid.toRows)
private def box11133_4_gram14_run0 : Option (Grid 12) := box11133_4_gram14_run0Rows.map Grid.ofRows
private theorem box11133_4_gram14_run0_eq : (box11133_4_gram12_right.bind (run row11133Orientation.signs 6 0xb398b943b342324093644031)) = box11133_4_gram14_run0 := by decide +kernel

private theorem box11133_4_gram14_run : box11133_4_gram12_right.bind (run row11133Orientation.signs 6 0xb398b943b342324093644031) = box11133_4_gram14_run0 :=
  box11133_4_gram14_run0_eq

def box11133_4_gram14 : Tree 12 := .close 6 0xb398b943b342324093644031
private theorem box11133_4_gram14_checked : box11133_4_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram14_run (by decide +kernel)

def box11133_4_gram12 : Tree 12 := .split 0 0x0 3 4 (38598987895781) box11133_4_gram13 box11133_4_gram14
private theorem box11133_4_gram12_checked : box11133_4_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram12_run box11133_4_gram12_left_eq box11133_4_gram12_right_eq box11133_4_gram13_checked box11133_4_gram14_checked

private theorem box11133_4_gram15_run : box11133_4_gram11_right.bind (run row11133Orientation.signs 0 0x0) = box11133_4_gram11_right :=
  run_from_zero row11133Orientation.signs 0 box11133_4_gram11_right

private def box11133_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram11_right 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11133_4_gram15_left : Option (Grid 12) := box11133_4_gram15_leftRows.map Grid.ofRows
private theorem box11133_4_gram15_left_eq : splitChild? row11133Orientation.signs box11133_4_gram11_right 0 0 3 4 (38598987895781) false = box11133_4_gram15_left := by decide +kernel

private def box11133_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram11_right 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11133_4_gram15_right : Option (Grid 12) := box11133_4_gram15_rightRows.map Grid.ofRows
private theorem box11133_4_gram15_right_eq : splitChild? row11133Orientation.signs box11133_4_gram11_right 0 0 3 4 (38598987895781) true = box11133_4_gram15_right := by decide +kernel

private def box11133_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram15_left.bind (run row11133Orientation.signs 12 0xb432b398b2a5b943b398a2b5b943b243b342324093644031))).map Grid.toRows)
private def box11133_4_gram16_run0 : Option (Grid 12) := box11133_4_gram16_run0Rows.map Grid.ofRows
private theorem box11133_4_gram16_run0_eq : (box11133_4_gram15_left.bind (run row11133Orientation.signs 12 0xb432b398b2a5b943b398a2b5b943b243b342324093644031)) = box11133_4_gram16_run0 := by decide +kernel

private theorem box11133_4_gram16_run : box11133_4_gram15_left.bind (run row11133Orientation.signs 12 0xb432b398b2a5b943b398a2b5b943b243b342324093644031) = box11133_4_gram16_run0 :=
  box11133_4_gram16_run0_eq

def box11133_4_gram16 : Tree 12 := .close 12 0xb432b398b2a5b943b398a2b5b943b243b342324093644031
private theorem box11133_4_gram16_checked : box11133_4_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box11133_4_gram16_run (by decide +kernel)

private def box11133_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram15_right.bind (run row11133Orientation.signs 27 0x537253626532324053ba72a9b39842a7a2b5b964b67374637263b6436543b2435362b742b34274323240743093647263a34240313240))).map Grid.toRows)
private def box11133_4_gram17_run0 : Option (Grid 12) := box11133_4_gram17_run0Rows.map Grid.ofRows
private theorem box11133_4_gram17_run0_eq : (box11133_4_gram15_right.bind (run row11133Orientation.signs 27 0x537253626532324053ba72a9b39842a7a2b5b964b67374637263b6436543b2435362b742b34274323240743093647263a34240313240)) = box11133_4_gram17_run0 := by decide +kernel

private theorem box11133_4_gram17_run : box11133_4_gram15_right.bind (run row11133Orientation.signs 27 0x537253626532324053ba72a9b39842a7a2b5b964b67374637263b6436543b2435362b742b34274323240743093647263a34240313240) = box11133_4_gram17_run0 :=
  box11133_4_gram17_run0_eq

def box11133_4_gram17 : Tree 12 := .close 27 0x537253626532324053ba72a9b39842a7a2b5b964b67374637263b6436543b2435362b742b34274323240743093647263a34240313240
private theorem box11133_4_gram17_checked : box11133_4_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram17_run (by decide +kernel)

def box11133_4_gram15 : Tree 12 := .split 0 0x0 3 4 (38598987895781) box11133_4_gram16 box11133_4_gram17
private theorem box11133_4_gram15_checked : box11133_4_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box11133_4_gram15_run box11133_4_gram15_left_eq box11133_4_gram15_right_eq box11133_4_gram16_checked box11133_4_gram17_checked

def box11133_4_gram11 : Tree 12 := .split 1 0x4031 3 6 (88303735957384) box11133_4_gram12 box11133_4_gram15
private theorem box11133_4_gram11_checked : box11133_4_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram11_run box11133_4_gram11_left_eq box11133_4_gram11_right_eq box11133_4_gram12_checked box11133_4_gram15_checked

private def box11133_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram10_right.bind (run row11133Orientation.signs 32 0x40b8b098b9a784968694b983804393629062b742b3426042743284b08490b2403240743093b8b9a74296b2a59243b043904393629062b742b342b0427042743093b8b9a7a2b5b2a59264b07372634263b742b342743270326032726132407430a2b572634263b24392432143b043b34270327261324093644031))).map Grid.toRows)
private def box11133_4_gram18_run0 : Option (Grid 12) := box11133_4_gram18_run0Rows.map Grid.ofRows
private theorem box11133_4_gram18_run0_eq : (box11133_4_gram10_right.bind (run row11133Orientation.signs 32 0x40b8b098b9a784968694b983804393629062b742b3426042743284b08490b2403240743093b8b9a74296b2a59243b043904393629062b742b342b0427042743093b8b9a7a2b5b2a59264b07372634263b742b342743270326032726132407430a2b572634263b24392432143b043b34270327261324093644031)) = box11133_4_gram18_run0 := by decide +kernel

private def box11133_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram18_run0.bind (run row11133Orientation.signs 29 0x40b8b098b9a784968694b983804393629062b742b3426042743284b08490b2403240743093b8b9a74296b2a59243b043904393629062b742b342))).map Grid.toRows)
private def box11133_4_gram18_run32 : Option (Grid 12) := box11133_4_gram18_run32Rows.map Grid.ofRows
private theorem box11133_4_gram18_run32_eq : (box11133_4_gram18_run0.bind (run row11133Orientation.signs 29 0x40b8b098b9a784968694b983804393629062b742b3426042743284b08490b2403240743093b8b9a74296b2a59243b043904393629062b742b342)) = box11133_4_gram18_run32 := by decide +kernel

private theorem box11133_4_gram18_run : box11133_4_gram10_right.bind (run row11133Orientation.signs 61 0x40b8b098b9a784968694b983804393629062b742b3426042743284b08490b2403240743093b8b9a74296b2a59243b043904393629062b742b342b0427042743093b8b9a7a2b5b2a59264b07372634263b742b342743270326032726132407430a2b572634263b24392432143b043b34270327261324093644031) = box11133_4_gram18_run32 :=
  run_from_eq row11133Orientation.signs 32 29 0x40b8b098b9a784968694b983804393629062b742b3426042743284b08490b2403240743093b8b9a74296b2a59243b043904393629062b742b342b0427042743093b8b9a7a2b5b2a59264b07372634263b742b342743270326032726132407430a2b572634263b24392432143b043b34270327261324093644031 box11133_4_gram18_run0_eq (box11133_4_gram18_run32_eq)

def box11133_4_gram18 : Tree 12 := .close 61 0x40b8b098b9a784968694b983804393629062b742b3426042743284b08490b2403240743093b8b9a74296b2a59243b043904393629062b742b342b0427042743093b8b9a7a2b5b2a59264b07372634263b742b342743270326032726132407430a2b572634263b24392432143b043b34270327261324093644031
private theorem box11133_4_gram18_checked : box11133_4_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram18_run (by decide +kernel)

def box11133_4_gram10 : Tree 12 := .split 0 0x0 3 4 (59293035863653) box11133_4_gram11 box11133_4_gram18
private theorem box11133_4_gram10_checked : box11133_4_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_4_gram10_run box11133_4_gram10_left_eq box11133_4_gram10_right_eq box11133_4_gram11_checked box11133_4_gram18_checked

def box11133_4_gram2 : Tree 12 := .split 0 0x0 3 6 (64837470614226) box11133_4_gram3 box11133_4_gram10
private theorem box11133_4_gram2_checked : box11133_4_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram2_run box11133_4_gram2_left_eq box11133_4_gram2_right_eq box11133_4_gram3_checked box11133_4_gram10_checked

private def box11133_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_4_gram19_run0 : Option (Grid 12) := box11133_4_gram19_run0Rows.map Grid.ofRows
private theorem box11133_4_gram19_run0_eq : (box11133_4_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_4_gram19_run0 := by decide +kernel

private theorem box11133_4_gram19_run : box11133_4_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_4_gram19_run0 :=
  box11133_4_gram19_run0_eq

def box11133_4_gram19 : Tree 12 := .close 1 0x3041
private theorem box11133_4_gram19_checked : box11133_4_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram19_run (by decide +kernel)

def box11133_4_gram1 : Tree 12 := .split 0 0x0 3 4 (100681131799397) box11133_4_gram2 box11133_4_gram19
private theorem box11133_4_gram1_checked : box11133_4_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram1_run box11133_4_gram1_left_eq box11133_4_gram1_right_eq box11133_4_gram2_checked box11133_4_gram19_checked

private def box11133_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram0_right.bind (run row11133Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11133_4_gram20_run0 : Option (Grid 12) := box11133_4_gram20_run0Rows.map Grid.ofRows
private theorem box11133_4_gram20_run0_eq : (box11133_4_gram0_right.bind (run row11133Orientation.signs 1 0x4362)) = box11133_4_gram20_run0 := by decide +kernel

private theorem box11133_4_gram20_run : box11133_4_gram0_right.bind (run row11133Orientation.signs 1 0x4362) = box11133_4_gram20_run0 :=
  box11133_4_gram20_run0_eq

private def box11133_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram20_run0 0 0 3 4 (73597145592400) false).map Grid.toRows)
private def box11133_4_gram20_left : Option (Grid 12) := box11133_4_gram20_leftRows.map Grid.ofRows
private theorem box11133_4_gram20_left_eq : splitChild? row11133Orientation.signs box11133_4_gram20_run0 0 0 3 4 (73597145592400) false = box11133_4_gram20_left := by decide +kernel

private def box11133_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram20_run0 0 0 3 4 (73597145592400) true).map Grid.toRows)
private def box11133_4_gram20_right : Option (Grid 12) := box11133_4_gram20_rightRows.map Grid.ofRows
private theorem box11133_4_gram20_right_eq : splitChild? row11133Orientation.signs box11133_4_gram20_run0 0 0 3 4 (73597145592400) true = box11133_4_gram20_right := by decide +kernel

private def box11133_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram20_left.bind (run row11133Orientation.signs 1 0xa342))).map Grid.toRows)
private def box11133_4_gram21_run0 : Option (Grid 12) := box11133_4_gram21_run0Rows.map Grid.ofRows
private theorem box11133_4_gram21_run0_eq : (box11133_4_gram20_left.bind (run row11133Orientation.signs 1 0xa342)) = box11133_4_gram21_run0 := by decide +kernel

private theorem box11133_4_gram21_run : box11133_4_gram20_left.bind (run row11133Orientation.signs 1 0xa342) = box11133_4_gram21_run0 :=
  box11133_4_gram21_run0_eq

private def box11133_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram21_run0 0 0 3 6 (144680911785258) false).map Grid.toRows)
private def box11133_4_gram21_left : Option (Grid 12) := box11133_4_gram21_leftRows.map Grid.ofRows
private theorem box11133_4_gram21_left_eq : splitChild? row11133Orientation.signs box11133_4_gram21_run0 0 0 3 6 (144680911785258) false = box11133_4_gram21_left := by decide +kernel

private def box11133_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram21_run0 0 0 3 6 (144680911785258) true).map Grid.toRows)
private def box11133_4_gram21_right : Option (Grid 12) := box11133_4_gram21_rightRows.map Grid.ofRows
private theorem box11133_4_gram21_right_eq : splitChild? row11133Orientation.signs box11133_4_gram21_run0 0 0 3 6 (144680911785258) true = box11133_4_gram21_right := by decide +kernel

private theorem box11133_4_gram22_run : box11133_4_gram21_left.bind (run row11133Orientation.signs 0 0x0) = box11133_4_gram21_left :=
  run_from_zero row11133Orientation.signs 0 box11133_4_gram21_left

private def box11133_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram21_left 0 0 3 4 (45751042760155) false).map Grid.toRows)
private def box11133_4_gram22_left : Option (Grid 12) := box11133_4_gram22_leftRows.map Grid.ofRows
private theorem box11133_4_gram22_left_eq : splitChild? row11133Orientation.signs box11133_4_gram21_left 0 0 3 4 (45751042760155) false = box11133_4_gram22_left := by decide +kernel

private def box11133_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram21_left 0 0 3 4 (45751042760155) true).map Grid.toRows)
private def box11133_4_gram22_right : Option (Grid 12) := box11133_4_gram22_rightRows.map Grid.ofRows
private theorem box11133_4_gram22_right_eq : splitChild? row11133Orientation.signs box11133_4_gram21_left 0 0 3 4 (45751042760155) true = box11133_4_gram22_right := by decide +kernel

private def box11133_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram22_left.bind (run row11133Orientation.signs 11 0xb342b142b2a52130a2b5b243b143b342324032644031))).map Grid.toRows)
private def box11133_4_gram23_run0 : Option (Grid 12) := box11133_4_gram23_run0Rows.map Grid.ofRows
private theorem box11133_4_gram23_run0_eq : (box11133_4_gram22_left.bind (run row11133Orientation.signs 11 0xb342b142b2a52130a2b5b243b143b342324032644031)) = box11133_4_gram23_run0 := by decide +kernel

private theorem box11133_4_gram23_run : box11133_4_gram22_left.bind (run row11133Orientation.signs 11 0xb342b142b2a52130a2b5b243b143b342324032644031) = box11133_4_gram23_run0 :=
  box11133_4_gram23_run0_eq

private def box11133_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram23_run0 0 0 3 6 (128225456542900) false).map Grid.toRows)
private def box11133_4_gram23_left : Option (Grid 12) := box11133_4_gram23_leftRows.map Grid.ofRows
private theorem box11133_4_gram23_left_eq : splitChild? row11133Orientation.signs box11133_4_gram23_run0 0 0 3 6 (128225456542900) false = box11133_4_gram23_left := by decide +kernel

private def box11133_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram23_run0 0 0 3 6 (128225456542900) true).map Grid.toRows)
private def box11133_4_gram23_right : Option (Grid 12) := box11133_4_gram23_rightRows.map Grid.ofRows
private theorem box11133_4_gram23_right_eq : splitChild? row11133Orientation.signs box11133_4_gram23_run0 0 0 3 6 (128225456542900) true = box11133_4_gram23_right := by decide +kernel

private def box11133_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram23_left.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_4_gram24_run0 : Option (Grid 12) := box11133_4_gram24_run0Rows.map Grid.ofRows
private theorem box11133_4_gram24_run0_eq : (box11133_4_gram23_left.bind (run row11133Orientation.signs 1 0x9364)) = box11133_4_gram24_run0 := by decide +kernel

private theorem box11133_4_gram24_run : box11133_4_gram23_left.bind (run row11133Orientation.signs 1 0x9364) = box11133_4_gram24_run0 :=
  box11133_4_gram24_run0_eq

private def box11133_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram24_run0 0 0 3 4 (31827991344032) false).map Grid.toRows)
private def box11133_4_gram24_left : Option (Grid 12) := box11133_4_gram24_leftRows.map Grid.ofRows
private theorem box11133_4_gram24_left_eq : splitChild? row11133Orientation.signs box11133_4_gram24_run0 0 0 3 4 (31827991344032) false = box11133_4_gram24_left := by decide +kernel

private def box11133_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_4_gram24_run0 0 0 3 4 (31827991344032) true).map Grid.toRows)
private def box11133_4_gram24_right : Option (Grid 12) := box11133_4_gram24_rightRows.map Grid.ofRows
private theorem box11133_4_gram24_right_eq : splitChild? row11133Orientation.signs box11133_4_gram24_run0 0 0 3 4 (31827991344032) true = box11133_4_gram24_right := by decide +kernel

private def box11133_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram24_left.bind (run row11133Orientation.signs 11 0xb2a5b243a2433240b398a397a2b59364b943b2434031))).map Grid.toRows)
private def box11133_4_gram25_run0 : Option (Grid 12) := box11133_4_gram25_run0Rows.map Grid.ofRows
private theorem box11133_4_gram25_run0_eq : (box11133_4_gram24_left.bind (run row11133Orientation.signs 11 0xb2a5b243a2433240b398a397a2b59364b943b2434031)) = box11133_4_gram25_run0 := by decide +kernel

private theorem box11133_4_gram25_run : box11133_4_gram24_left.bind (run row11133Orientation.signs 11 0xb2a5b243a2433240b398a397a2b59364b943b2434031) = box11133_4_gram25_run0 :=
  box11133_4_gram25_run0_eq

def box11133_4_gram25 : Tree 12 := .close 11 0xb2a5b243a2433240b398a397a2b59364b943b2434031
private theorem box11133_4_gram25_checked : box11133_4_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box11133_4_gram25_run (by decide +kernel)

private def box11133_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram24_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_4_gram26_run0 : Option (Grid 12) := box11133_4_gram26_run0Rows.map Grid.ofRows
private theorem box11133_4_gram26_run0_eq : (box11133_4_gram24_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_4_gram26_run0 := by decide +kernel

private theorem box11133_4_gram26_run : box11133_4_gram24_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_4_gram26_run0 :=
  box11133_4_gram26_run0_eq

def box11133_4_gram26 : Tree 12 := .close 3 0x432032644031
private theorem box11133_4_gram26_checked : box11133_4_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram26_run (by decide +kernel)

def box11133_4_gram24 : Tree 12 := .split 1 0x9364 3 4 (31827991344032) box11133_4_gram25 box11133_4_gram26
private theorem box11133_4_gram24_checked : box11133_4_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram24_run box11133_4_gram24_left_eq box11133_4_gram24_right_eq box11133_4_gram25_checked box11133_4_gram26_checked

private def box11133_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram23_right.bind (run row11133Orientation.signs 27 0x21a6a2b5b2a5a673a643a243a172a342a142b27121303210a2b5b2a57263a243b142b271b7212130a39793643264b183726381633261))).map Grid.toRows)
private def box11133_4_gram27_run0 : Option (Grid 12) := box11133_4_gram27_run0Rows.map Grid.ofRows
private theorem box11133_4_gram27_run0_eq : (box11133_4_gram23_right.bind (run row11133Orientation.signs 27 0x21a6a2b5b2a5a673a643a243a172a342a142b27121303210a2b5b2a57263a243b142b271b7212130a39793643264b183726381633261)) = box11133_4_gram27_run0 := by decide +kernel

private theorem box11133_4_gram27_run : box11133_4_gram23_right.bind (run row11133Orientation.signs 27 0x21a6a2b5b2a5a673a643a243a172a342a142b27121303210a2b5b2a57263a243b142b271b7212130a39793643264b183726381633261) = box11133_4_gram27_run0 :=
  box11133_4_gram27_run0_eq

def box11133_4_gram27 : Tree 12 := .close 27 0x21a6a2b5b2a5a673a643a243a172a342a142b27121303210a2b5b2a57263a243b142b271b7212130a39793643264b183726381633261
private theorem box11133_4_gram27_checked : box11133_4_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram27_run (by decide +kernel)

def box11133_4_gram23 : Tree 12 := .split 11 0xb342b142b2a52130a2b5b243b143b342324032644031 3 6 (128225456542900) box11133_4_gram24 box11133_4_gram27
private theorem box11133_4_gram23_checked : box11133_4_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram23_run box11133_4_gram23_left_eq box11133_4_gram23_right_eq box11133_4_gram24_checked box11133_4_gram27_checked

private def box11133_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram22_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_4_gram28_run0 : Option (Grid 12) := box11133_4_gram28_run0Rows.map Grid.ofRows
private theorem box11133_4_gram28_run0_eq : (box11133_4_gram22_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_4_gram28_run0 := by decide +kernel

private theorem box11133_4_gram28_run : box11133_4_gram22_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_4_gram28_run0 :=
  box11133_4_gram28_run0_eq

def box11133_4_gram28 : Tree 12 := .close 3 0x432032644031
private theorem box11133_4_gram28_checked : box11133_4_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram28_run (by decide +kernel)

def box11133_4_gram22 : Tree 12 := .split 0 0x0 3 4 (45751042760155) box11133_4_gram23 box11133_4_gram28
private theorem box11133_4_gram22_checked : box11133_4_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram22_run box11133_4_gram22_left_eq box11133_4_gram22_right_eq box11133_4_gram23_checked box11133_4_gram28_checked

private def box11133_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram21_right.bind (run row11133Orientation.signs 26 0x21535372517272612130532032105097326470639043906250625142603240329241324140314321213063949364326460839163))).map Grid.toRows)
private def box11133_4_gram29_run0 : Option (Grid 12) := box11133_4_gram29_run0Rows.map Grid.ofRows
private theorem box11133_4_gram29_run0_eq : (box11133_4_gram21_right.bind (run row11133Orientation.signs 26 0x21535372517272612130532032105097326470639043906250625142603240329241324140314321213063949364326460839163)) = box11133_4_gram29_run0 := by decide +kernel

private theorem box11133_4_gram29_run : box11133_4_gram21_right.bind (run row11133Orientation.signs 26 0x21535372517272612130532032105097326470639043906250625142603240329241324140314321213063949364326460839163) = box11133_4_gram29_run0 :=
  box11133_4_gram29_run0_eq

def box11133_4_gram29 : Tree 12 := .close 26 0x21535372517272612130532032105097326470639043906250625142603240329241324140314321213063949364326460839163
private theorem box11133_4_gram29_checked : box11133_4_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram29_run (by decide +kernel)

def box11133_4_gram21 : Tree 12 := .split 1 0xa342 3 6 (144680911785258) box11133_4_gram22 box11133_4_gram29
private theorem box11133_4_gram21_checked : box11133_4_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box11133_4_gram21_run box11133_4_gram21_left_eq box11133_4_gram21_right_eq box11133_4_gram22_checked box11133_4_gram29_checked

private def box11133_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_4_gram20_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_4_gram30_run0 : Option (Grid 12) := box11133_4_gram30_run0Rows.map Grid.ofRows
private theorem box11133_4_gram30_run0_eq : (box11133_4_gram20_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_4_gram30_run0 := by decide +kernel

private theorem box11133_4_gram30_run : box11133_4_gram20_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_4_gram30_run0 :=
  box11133_4_gram30_run0_eq

def box11133_4_gram30 : Tree 12 := .close 2 0x31203264
private theorem box11133_4_gram30_checked : box11133_4_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box11133_4_gram30_run (by decide +kernel)

def box11133_4_gram20 : Tree 12 := .split 1 0x4362 3 4 (73597145592400) box11133_4_gram21 box11133_4_gram30
private theorem box11133_4_gram20_checked : box11133_4_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_4_gram20_run box11133_4_gram20_left_eq box11133_4_gram20_right_eq box11133_4_gram21_checked box11133_4_gram30_checked

def box11133_4_gram0 : Tree 12 := .split 8 0xb2a5a2b5b2a53210a2b5b2a5214095a7 3 6 (111770001300543) box11133_4_gram1 box11133_4_gram20
private theorem box11133_4_gram0_checked : box11133_4_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_4_start = true :=
  Tree.checkToFrom_split_eq box11133_4_gram0_run box11133_4_gram0_left_eq box11133_4_gram0_right_eq box11133_4_gram1_checked box11133_4_gram20_checked

def box11133_4 : CoherenceTree 12 := .box box11133_4_gram0

theorem box11133_4_checked : box11133_4.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11133_4_gram0)
    box11133_4_start_eq box11133_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
