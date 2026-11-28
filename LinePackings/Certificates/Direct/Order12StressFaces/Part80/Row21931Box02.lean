module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21931 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21931_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21931Pattern row21931Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box21931_2_start : Option (Grid 12) := box21931_2_startRows.map Grid.ofRows
private theorem box21931_2_start_eq : (some (angleStart row21931Pattern row21931Cuts (206743370393976, 207482242207841))) = box21931_2_start := by decide +kernel

private def box21931_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_start.bind (run row21931Orientation.signs 4 0x42a6b273b7537351))).map Grid.toRows)
private def box21931_2_gram0_run0 : Option (Grid 12) := box21931_2_gram0_run0Rows.map Grid.ofRows
private theorem box21931_2_gram0_run0_eq : (box21931_2_start.bind (run row21931Orientation.signs 4 0x42a6b273b7537351)) = box21931_2_gram0_run0 := by decide +kernel

private theorem box21931_2_gram0_run : box21931_2_start.bind (run row21931Orientation.signs 4 0x42a6b273b7537351) = box21931_2_gram0_run0 :=
  box21931_2_gram0_run0_eq

private def box21931_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_2_gram0_run0 0 0 2 4 (-119279337944139) false).map Grid.toRows)
private def box21931_2_gram0_left : Option (Grid 12) := box21931_2_gram0_leftRows.map Grid.ofRows
private theorem box21931_2_gram0_left_eq : splitChild? row21931Orientation.signs box21931_2_gram0_run0 0 0 2 4 (-119279337944139) false = box21931_2_gram0_left := by decide +kernel

private def box21931_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_2_gram0_run0 0 0 2 4 (-119279337944139) true).map Grid.toRows)
private def box21931_2_gram0_right : Option (Grid 12) := box21931_2_gram0_rightRows.map Grid.ofRows
private theorem box21931_2_gram0_right_eq : splitChild? row21931Orientation.signs box21931_2_gram0_run0 0 0 2 4 (-119279337944139) true = box21931_2_gram0_right := by decide +kernel

private def box21931_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram0_left.bind (run row21931Orientation.signs 23 0xb4a7b7a4b2533210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7215321303210))).map Grid.toRows)
private def box21931_2_gram1_run0 : Option (Grid 12) := box21931_2_gram1_run0Rows.map Grid.ofRows
private theorem box21931_2_gram1_run0_eq : (box21931_2_gram0_left.bind (run row21931Orientation.signs 23 0xb4a7b7a4b2533210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7215321303210)) = box21931_2_gram1_run0 := by decide +kernel

private theorem box21931_2_gram1_run : box21931_2_gram0_left.bind (run row21931Orientation.signs 23 0xb4a7b7a4b2533210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7215321303210) = box21931_2_gram1_run0 :=
  box21931_2_gram1_run0_eq

private def box21931_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_2_gram1_run0 0 0 1 2 (83610637907138) false).map Grid.toRows)
private def box21931_2_gram1_left : Option (Grid 12) := box21931_2_gram1_leftRows.map Grid.ofRows
private theorem box21931_2_gram1_left_eq : splitChild? row21931Orientation.signs box21931_2_gram1_run0 0 0 1 2 (83610637907138) false = box21931_2_gram1_left := by decide +kernel

private def box21931_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_2_gram1_run0 0 0 1 2 (83610637907138) true).map Grid.toRows)
private def box21931_2_gram1_right : Option (Grid 12) := box21931_2_gram1_rightRows.map Grid.ofRows
private theorem box21931_2_gram1_right_eq : splitChild? row21931Orientation.signs box21931_2_gram1_run0 0 0 1 2 (83610637907138) true = box21931_2_gram1_right := by decide +kernel

private def box21931_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram1_left.bind (run row21931Orientation.signs 32 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a471a4b05454b360a2b732a13243717351a051a3413210b4a7b7a471a4a274a5b3b253215354b2a3b2b3a2b732a532a13242314031a321532150213210b4a743b5b7a4a274b2532153a3b24372b732a341423153213210b4a743b5a1b4b7a4a274b2532153b732b13242315321b4a743b5b7a4b25321534372b732325154215321))).map Grid.toRows)
private def box21931_2_gram2_run0 : Option (Grid 12) := box21931_2_gram2_run0Rows.map Grid.ofRows
private theorem box21931_2_gram2_run0_eq : (box21931_2_gram1_left.bind (run row21931Orientation.signs 32 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a471a4b05454b360a2b732a13243717351a051a3413210b4a7b7a471a4a274a5b3b253215354b2a3b2b3a2b732a532a13242314031a321532150213210b4a743b5b7a4a274b2532153a3b24372b732a341423153213210b4a743b5a1b4b7a4a274b2532153b732b13242315321b4a743b5b7a4b25321534372b732325154215321)) = box21931_2_gram2_run0 := by decide +kernel

private def box21931_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram2_run0.bind (run row21931Orientation.signs 32 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a471a4b05454b360a2b732a13243717351a051a3413210b4a7b7a471a4a274a5b3b253215354b2a3b2b3a2b732a532a13242314031a321532150213210b4a743b5))).map Grid.toRows)
private def box21931_2_gram2_run32 : Option (Grid 12) := box21931_2_gram2_run32Rows.map Grid.ofRows
private theorem box21931_2_gram2_run32_eq : (box21931_2_gram2_run0.bind (run row21931Orientation.signs 32 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a471a4b05454b360a2b732a13243717351a051a3413210b4a7b7a471a4a274a5b3b253215354b2a3b2b3a2b732a532a13242314031a321532150213210b4a743b5)) = box21931_2_gram2_run32 := by decide +kernel

private def box21931_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram2_run32.bind (run row21931Orientation.signs 16 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a4))).map Grid.toRows)
private def box21931_2_gram2_run64 : Option (Grid 12) := box21931_2_gram2_run64Rows.map Grid.ofRows
private theorem box21931_2_gram2_run64_eq : (box21931_2_gram2_run32.bind (run row21931Orientation.signs 16 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a4)) = box21931_2_gram2_run64 := by decide +kernel

private theorem box21931_2_gram2_run : box21931_2_gram1_left.bind (run row21931Orientation.signs 80 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a471a4b05454b360a2b732a13243717351a051a3413210b4a7b7a471a4a274a5b3b253215354b2a3b2b3a2b732a532a13242314031a321532150213210b4a743b5b7a4a274b2532153a3b24372b732a341423153213210b4a743b5a1b4b7a4a274b2532153b732b13242315321b4a743b5b7a4b25321534372b732325154215321) = box21931_2_gram2_run64 :=
  run_from_eq row21931Orientation.signs 32 48 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a471a4b05454b360a2b732a13243717351a051a3413210b4a7b7a471a4a274a5b3b253215354b2a3b2b3a2b732a532a13242314031a321532150213210b4a743b5b7a4a274b2532153a3b24372b732a341423153213210b4a743b5a1b4b7a4a274b2532153b732b13242315321b4a743b5b7a4b25321534372b732325154215321 box21931_2_gram2_run0_eq (run_from_eq row21931Orientation.signs 32 16 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a471a4b05454b360a2b732a13243717351a051a3413210b4a7b7a471a4a274a5b3b253215354b2a3b2b3a2b732a532a13242314031a321532150213210b4a743b5 box21931_2_gram2_run32_eq (box21931_2_gram2_run64_eq))

def box21931_2_gram2 : Tree 12 := .close 80 0x32b7b7a4b264b354735454b3b453b7327532437173415321b690b4a743b5b7a471a4b05454b360a2b732a13243717351a051a3413210b4a7b7a471a4a274a5b3b253215354b2a3b2b3a2b732a532a13242314031a321532150213210b4a743b5b7a4a274b2532153a3b24372b732a341423153213210b4a743b5a1b4b7a4a274b2532153b732b13242315321b4a743b5b7a4b25321534372b732325154215321
private theorem box21931_2_gram2_checked : box21931_2_gram2.checkToFrom row21931Orientation.signs (fun _ => false) box21931_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box21931_2_gram2_run (by decide +kernel)

private def box21931_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram1_right.bind (run row21931Orientation.signs 9 0x74bab4534372b73254217321432121303210))).map Grid.toRows)
private def box21931_2_gram3_run0 : Option (Grid 12) := box21931_2_gram3_run0Rows.map Grid.ofRows
private theorem box21931_2_gram3_run0_eq : (box21931_2_gram1_right.bind (run row21931Orientation.signs 9 0x74bab4534372b73254217321432121303210)) = box21931_2_gram3_run0 := by decide +kernel

private theorem box21931_2_gram3_run : box21931_2_gram1_right.bind (run row21931Orientation.signs 9 0x74bab4534372b73254217321432121303210) = box21931_2_gram3_run0 :=
  box21931_2_gram3_run0_eq

def box21931_2_gram3 : Tree 12 := .close 9 0x74bab4534372b73254217321432121303210
private theorem box21931_2_gram3_checked : box21931_2_gram3.checkToFrom row21931Orientation.signs (fun _ => false) box21931_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box21931_2_gram3_run (by decide +kernel)

def box21931_2_gram1 : Tree 12 := .split 23 0xb4a7b7a4b2533210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7215321303210 1 2 (83610637907138) box21931_2_gram2 box21931_2_gram3
private theorem box21931_2_gram1_checked : box21931_2_gram1.checkToFrom row21931Orientation.signs (fun _ => false) box21931_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21931_2_gram1_run box21931_2_gram1_left_eq box21931_2_gram1_right_eq box21931_2_gram2_checked box21931_2_gram3_checked

private def box21931_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram0_right.bind (run row21931Orientation.signs 32 0xb4a7b7a443b2b4a7b7a4b4a7b7a421303210b4a7b7a4b253215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7a187b7a42153a84221303210b4a78264215321303210))).map Grid.toRows)
private def box21931_2_gram4_run0 : Option (Grid 12) := box21931_2_gram4_run0Rows.map Grid.ofRows
private theorem box21931_2_gram4_run0_eq : (box21931_2_gram0_right.bind (run row21931Orientation.signs 32 0xb4a7b7a443b2b4a7b7a4b4a7b7a421303210b4a7b7a4b253215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7a187b7a42153a84221303210b4a78264215321303210)) = box21931_2_gram4_run0 := by decide +kernel

private def box21931_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram4_run0.bind (run row21931Orientation.signs 5 0xb4a7b7a443b2b4a7b7a4))).map Grid.toRows)
private def box21931_2_gram4_run32 : Option (Grid 12) := box21931_2_gram4_run32Rows.map Grid.ofRows
private theorem box21931_2_gram4_run32_eq : (box21931_2_gram4_run0.bind (run row21931Orientation.signs 5 0xb4a7b7a443b2b4a7b7a4)) = box21931_2_gram4_run32 := by decide +kernel

private theorem box21931_2_gram4_run : box21931_2_gram0_right.bind (run row21931Orientation.signs 37 0xb4a7b7a443b2b4a7b7a4b4a7b7a421303210b4a7b7a4b253215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7a187b7a42153a84221303210b4a78264215321303210) = box21931_2_gram4_run32 :=
  run_from_eq row21931Orientation.signs 32 5 0xb4a7b7a443b2b4a7b7a4b4a7b7a421303210b4a7b7a4b253215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7a187b7a42153a84221303210b4a78264215321303210 box21931_2_gram4_run0_eq (box21931_2_gram4_run32_eq)

private def box21931_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_2_gram4_run32 0 0 1 2 (83610637907138) false).map Grid.toRows)
private def box21931_2_gram4_left : Option (Grid 12) := box21931_2_gram4_leftRows.map Grid.ofRows
private theorem box21931_2_gram4_left_eq : splitChild? row21931Orientation.signs box21931_2_gram4_run32 0 0 1 2 (83610637907138) false = box21931_2_gram4_left := by decide +kernel

private def box21931_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_2_gram4_run32 0 0 1 2 (83610637907138) true).map Grid.toRows)
private def box21931_2_gram4_right : Option (Grid 12) := box21931_2_gram4_rightRows.map Grid.ofRows
private theorem box21931_2_gram4_right_eq : splitChild? row21931Orientation.signs box21931_2_gram4_run32 0 0 1 2 (83610637907138) true = box21931_2_gram4_right := by decide +kernel

private def box21931_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram4_left.bind (run row21931Orientation.signs 32 0x21a4a274a2b321b3b2a3b253b3a2b1a2b132a1324231a321a274b253a3b243b2b4a2b3a24372a3424231a3215321a187a274b253215343b2b4a24372a84282713251a341423153213210))).map Grid.toRows)
private def box21931_2_gram5_run0 : Option (Grid 12) := box21931_2_gram5_run0Rows.map Grid.ofRows
private theorem box21931_2_gram5_run0_eq : (box21931_2_gram4_left.bind (run row21931Orientation.signs 32 0x21a4a274a2b321b3b2a3b253b3a2b1a2b132a1324231a321a274b253a3b243b2b4a2b3a24372a3424231a3215321a187a274b253215343b2b4a24372a84282713251a341423153213210)) = box21931_2_gram5_run0 := by decide +kernel

private def box21931_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram5_run0.bind (run row21931Orientation.signs 5 0x21a4a274a2b321b3b2a3))).map Grid.toRows)
private def box21931_2_gram5_run32 : Option (Grid 12) := box21931_2_gram5_run32Rows.map Grid.ofRows
private theorem box21931_2_gram5_run32_eq : (box21931_2_gram5_run0.bind (run row21931Orientation.signs 5 0x21a4a274a2b321b3b2a3)) = box21931_2_gram5_run32 := by decide +kernel

private theorem box21931_2_gram5_run : box21931_2_gram4_left.bind (run row21931Orientation.signs 37 0x21a4a274a2b321b3b2a3b253b3a2b1a2b132a1324231a321a274b253a3b243b2b4a2b3a24372a3424231a3215321a187a274b253215343b2b4a24372a84282713251a341423153213210) = box21931_2_gram5_run32 :=
  run_from_eq row21931Orientation.signs 32 5 0x21a4a274a2b321b3b2a3b253b3a2b1a2b132a1324231a321a274b253a3b243b2b4a2b3a24372a3424231a3215321a187a274b253215343b2b4a24372a84282713251a341423153213210 box21931_2_gram5_run0_eq (box21931_2_gram5_run32_eq)

def box21931_2_gram5 : Tree 12 := .close 37 0x21a4a274a2b321b3b2a3b253b3a2b1a2b132a1324231a321a274b253a3b243b2b4a2b3a24372a3424231a3215321a187a274b253215343b2b4a24372a84282713251a341423153213210
private theorem box21931_2_gram5_checked : box21931_2_gram5.checkToFrom row21931Orientation.signs (fun _ => false) box21931_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box21931_2_gram5_run (by decide +kernel)

private def box21931_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_2_gram4_right.bind (run row21931Orientation.signs 15 0x73b5b7a47532b432732121303210b4a7b7a4b2534372b732732121303210))).map Grid.toRows)
private def box21931_2_gram6_run0 : Option (Grid 12) := box21931_2_gram6_run0Rows.map Grid.ofRows
private theorem box21931_2_gram6_run0_eq : (box21931_2_gram4_right.bind (run row21931Orientation.signs 15 0x73b5b7a47532b432732121303210b4a7b7a4b2534372b732732121303210)) = box21931_2_gram6_run0 := by decide +kernel

private theorem box21931_2_gram6_run : box21931_2_gram4_right.bind (run row21931Orientation.signs 15 0x73b5b7a47532b432732121303210b4a7b7a4b2534372b732732121303210) = box21931_2_gram6_run0 :=
  box21931_2_gram6_run0_eq

def box21931_2_gram6 : Tree 12 := .close 15 0x73b5b7a47532b432732121303210b4a7b7a4b2534372b732732121303210
private theorem box21931_2_gram6_checked : box21931_2_gram6.checkToFrom row21931Orientation.signs (fun _ => false) box21931_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box21931_2_gram6_run (by decide +kernel)

def box21931_2_gram4 : Tree 12 := .split 37 0xb4a7b7a443b2b4a7b7a4b4a7b7a421303210b4a7b7a4b253215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7a187b7a42153a84221303210b4a78264215321303210 1 2 (83610637907138) box21931_2_gram5 box21931_2_gram6
private theorem box21931_2_gram4_checked : box21931_2_gram4.checkToFrom row21931Orientation.signs (fun _ => false) box21931_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21931_2_gram4_run box21931_2_gram4_left_eq box21931_2_gram4_right_eq box21931_2_gram5_checked box21931_2_gram6_checked

def box21931_2_gram0 : Tree 12 := .split 4 0x42a6b273b7537351 2 4 (-119279337944139) box21931_2_gram1 box21931_2_gram4
private theorem box21931_2_gram0_checked : box21931_2_gram0.checkToFrom row21931Orientation.signs (fun _ => false) box21931_2_start = true :=
  Tree.checkToFrom_split_eq box21931_2_gram0_run box21931_2_gram0_left_eq box21931_2_gram0_right_eq box21931_2_gram1_checked box21931_2_gram4_checked

def box21931_2 : CoherenceTree 12 := .box box21931_2_gram0

theorem box21931_2_checked : box21931_2.withAngles row21931Pattern row21931Orientation.signs row21931Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21931Pattern) (s := row21931Orientation.signs) (cuts := row21931Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box21931_2_gram0)
    box21931_2_start_eq box21931_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
